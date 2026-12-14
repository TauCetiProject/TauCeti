/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.WithDensity
public import TauCeti.RepresentationTheory.SU11.Euler
public import TauCeti.RepresentationTheory.SU11.HaarShell
import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import TauCeti.MeasureTheory.Group.Circle
import TauCeti.MeasureTheory.Measure.Prod

/-!
# The Haar measure of `SU(1,1)` in Euler angles

`SU11.eulerHaar` is the image under the Euler map `(α, t, γ) ↦ euler α t γ` of the measure
`(8π²)⁻¹ sinh t dα dt dγ` on `eulerDomain = [0, 2π) × (0, ∞) × [-2π, 2π)`. It is a left Haar
measure (`SU11.isHaarMeasure_eulerHaar`) and it is right invariant
(`SU11.isMulRightInvariant_eulerHaar`), so `SU(1,1)` is unimodular. This is the normalization of
Vilenkin and Klimyk, *Representation of Lie Groups and Special Functions*, Vol. 1, §6.1.4 (2),
p. 275, with the Euler angles of §6.1.1 (10)–(12), p. 271.

The proof compares `eulerHaar` with the two-sided Haar measure `SU11.ambientShellMeasure` of
`TauCeti/RepresentationTheory/SU11/HaarShell.lean`: in complex polar coordinates on both entries
of a column, the shell measure separates into the radial density `sinh t dt / 16` and the
product of the arclength measures of the two phases, and so does `eulerHaar`, through the
half-sum and half-difference phases `(α ± γ) / 2` of `Circle`
(`TauCeti.measurePreserving_circleExp_add_half_sub_half`). Hence
`ambientShellMeasure = (π² / 4) • eulerHaar`.

## Main results

* `TauCeti.SU11.eulerHaar`: the Haar measure `(8π²)⁻¹ sinh t dα dt dγ` in Euler angles.
* `TauCeti.SU11.ambientShellMeasure_eq_smul_eulerHaar`: the comparison with the shell measure.
* `TauCeti.SU11.isHaarMeasure_eulerHaar`: `eulerHaar` is a left Haar measure.
* `TauCeti.SU11.isMulRightInvariant_eulerHaar`: `eulerHaar` is right invariant.
* `TauCeti.SU11.eulerHaar_setOf_norm_entryB_le`: the normalization: for `T ≥ 0` the elements with
  boost parameter `t ≤ T` have measure `cosh T - 1`.

The proof is adapted from B. Braams, `lean-SFVK`, `SFVK/SU11/Coordinates.lean` and
`SFVKMathlib/Analysis/Complex/EulerPhases.lean` <https://github.com/bjbraams/lean-SFVK>.
-/

public section

noncomputable section

open Complex MeasureTheory Set
open scoped ComplexConjugate ENNReal Real

namespace TauCeti.SU11

/-- **The Haar measure of `SU(1,1)` in Euler angles**: the image of
`(8π²)⁻¹ sinh t dα dt dγ` on `eulerDomain` under the Euler map. -/
def eulerHaar : Measure SU11 :=
  (ENNReal.ofReal (8 * π ^ 2)⁻¹ •
    (volume.restrict eulerDomain).withDensity (fun p ↦ ENNReal.ofReal (Real.sinh p.2.1))).map
      (fun p ↦ euler p.1 p.2.1 p.2.2)

/-- `eulerHaar` is the image of `(8π²)⁻¹ sinh t dα dt dγ` on `eulerDomain`. -/
theorem eulerHaar_def : eulerHaar =
    (ENNReal.ofReal (8 * π ^ 2)⁻¹ •
      (volume.restrict eulerDomain).withDensity (fun p ↦ ENNReal.ofReal (Real.sinh p.2.1))).map
        (fun p ↦ euler p.1 p.2.1 p.2.2) := (rfl)

/-! ### The radial integrals -/

/-- The substitution `s = x² - y²` in the first radius. -/
private theorem lintegral_shell_first_radius (y : ℝ) (f : ℝ → ℝ≥0∞) :
    (∫⁻ x in Ioo y (Real.sqrt (1 + y ^ 2)),
      ENNReal.ofReal x * ENNReal.ofReal y * f (y / Real.sqrt (x ^ 2 - y ^ 2))) =
    ∫⁻ s in Ioo (0 : ℝ) 1, ENNReal.ofReal (y / 2) * f (y / Real.sqrt s) := by
  rcases le_or_gt y 0 with hy | hy
  · simp [ENNReal.ofReal_of_nonpos hy,
      ENNReal.ofReal_of_nonpos (div_nonpos_of_nonpos_of_nonneg hy zero_le_two)]
  have hu : Real.sqrt (1 + y ^ 2) ^ 2 = 1 + y ^ 2 := Real.sq_sqrt (by positivity)
  have huy : y ≤ Real.sqrt (1 + y ^ 2) := by nlinarith [Real.sqrt_nonneg (1 + y ^ 2)]
  have hmono : StrictMonoOn (fun x : ℝ ↦ x ^ 2 - y ^ 2) (Icc y (Real.sqrt (1 + y ^ 2))) :=
    fun x hx x' hx' hlt ↦
      sub_lt_sub_right ((sq_lt_sq₀ (hy.le.trans hx.1) (hy.le.trans hx'.1)).mpr hlt) _
  have himage : (fun x : ℝ ↦ x ^ 2 - y ^ 2) '' Ioo y (Real.sqrt (1 + y ^ 2)) = Ioo 0 1 := by
    rw [(by fun_prop : Continuous fun x : ℝ ↦ x ^ 2 - y ^ 2).continuousOn.image_Ioo_of_strictMonoOn
      huy hmono, sub_self, hu, add_sub_cancel_right]
  rw [← himage, lintegral_image_eq_lintegral_deriv_mul_of_monotoneOn measurableSet_Ioo
    (f' := fun x ↦ 2 * x) _ (hmono.monotoneOn.mono Ioo_subset_Icc_self)]
  · refine setLIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_
    have hprod : ENNReal.ofReal (2 * x) * ENNReal.ofReal (y / 2) =
        ENNReal.ofReal x * ENNReal.ofReal y := by
      rw [← ENNReal.ofReal_mul (by linarith [hx.1]), ← ENNReal.ofReal_mul (by linarith [hx.1])]
      ring_nf
    simp only [← mul_assoc, hprod]
  · intro x _
    simpa only [Nat.cast_ofNat, Nat.reduceSub, pow_one] using
      ((hasDerivAt_pow 2 x).sub_const (y ^ 2)).hasDerivWithinAt

/-- The substitution `y = √s q` in the second radius. -/
private theorem lintegral_shell_second_radius (s : ℝ) (hs : 0 < s) (f : ℝ → ℝ≥0∞) :
    (∫⁻ y in Ioi (0 : ℝ), ENNReal.ofReal (y / 2) * f (y / Real.sqrt s)) =
      ENNReal.ofReal (s / 2) * ∫⁻ q in Ioi (0 : ℝ), ENNReal.ofReal q * f q := by
  have hr : 0 < Real.sqrt s := Real.sqrt_pos.2 hs
  have himage : (Real.sqrt s * ·) '' Ioi (0 : ℝ) = Ioi 0 := by
    ext y
    refine ⟨fun ⟨q, hq, hy⟩ ↦ hy ▸ mul_pos hr hq, fun hy ↦ ⟨y / Real.sqrt s, div_pos hy hr, ?_⟩⟩
    field_simp
  conv_lhs => rw [← himage]
  rw [lintegral_image_eq_lintegral_deriv_mul_of_monotoneOn measurableSet_Ioi
    (f' := fun _ ↦ Real.sqrt s) _ (fun _ _ _ _ h ↦ mul_le_mul_of_nonneg_left h hr.le),
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  · refine setLIntegral_congr_fun measurableSet_Ioi fun q _ ↦ ?_
    have hcancel : Real.sqrt s * q / Real.sqrt s = q := by field_simp
    have hprod : ENNReal.ofReal (Real.sqrt s) * ENNReal.ofReal (Real.sqrt s * q / 2) =
        ENNReal.ofReal (s / 2) * ENNReal.ofReal q := by
      rw [← ENNReal.ofReal_mul hr.le, ← ENNReal.ofReal_mul (by positivity : 0 ≤ s / 2)]
      congr 1
      linear_combination q / 2 * Real.mul_self_sqrt hs.le
    simp only [hcancel, ← mul_assoc, hprod]
  · intro q _
    simpa only [mul_one, id_eq] using ((hasDerivAt_id q).const_mul (Real.sqrt s)).hasDerivWithinAt

/-- The substitution `q = sinh (t / 2)` from the normalized radius to the boost parameter. -/
private theorem lintegral_radius_eq_lintegral_boost (f : ℝ → ℝ≥0∞) :
    (∫⁻ q in Ioi (0 : ℝ), ENNReal.ofReal q * f q) =
      ENNReal.ofReal 4⁻¹ *
        ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (Real.sinh t) * f (Real.sinh (t / 2)) := by
  have himage : (fun t ↦ Real.sinh (t / 2)) '' Ioi 0 = Ioi 0 := by
    ext q
    refine ⟨fun ⟨t, ht, hq⟩ ↦ hq ▸ Real.sinh_pos_iff.mpr (half_pos ht), fun hq ↦
      ⟨2 * Real.arsinh q, mul_pos two_pos (Real.arsinh_pos_iff.mpr hq), ?_⟩⟩
    simp only [mul_div_cancel_left₀ _ (two_ne_zero : (2 : ℝ) ≠ 0), Real.sinh_arsinh]
  conv_lhs => rw [← himage]
  rw [lintegral_image_eq_lintegral_deriv_mul_of_monotoneOn measurableSet_Ioi
    (f' := fun t ↦ Real.cosh (t / 2) / 2) _
    (fun _ _ _ _ h ↦ Real.sinh_le_sinh.mpr (div_le_div_of_nonneg_right h two_pos.le)),
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  · refine setLIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    have hs : Real.sinh t = 2 * Real.sinh (t / 2) * Real.cosh (t / 2) := by
      rw [← Real.sinh_two_mul, mul_div_cancel₀ t two_ne_zero]
    have hprod : ENNReal.ofReal (Real.cosh (t / 2) / 2) * ENNReal.ofReal (Real.sinh (t / 2)) =
        ENNReal.ofReal 4⁻¹ * ENNReal.ofReal (Real.sinh t) := by
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by norm_num), hs]
      ring_nf
    simp only [← mul_assoc, hprod]
  · intro t _
    simpa only [div_eq_mul_inv, one_mul, mul_comm, id_eq] using
      ((hasDerivAt_id t).div_const 2).sinh.hasDerivWithinAt

/-- The radial part of the shell measure in polar coordinates is `16⁻¹ sinh t dt`. -/
private theorem lintegral_shell_radii (f : ℝ → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ y in Ioi (0 : ℝ), ∫⁻ x in Ioo y (Real.sqrt (1 + y ^ 2)),
      ENNReal.ofReal x * ENNReal.ofReal y * f (y / Real.sqrt (x ^ 2 - y ^ 2))) =
      ENNReal.ofReal 16⁻¹ *
        ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (Real.sinh t) * f (Real.sinh (t / 2)) := by
  have hmeas : Measurable (fun p : ℝ × ℝ ↦
      ENNReal.ofReal (p.1 / 2) * f (p.1 / Real.sqrt p.2)) := by fun_prop
  have hscale : (∫⁻ s in Ioo (0 : ℝ) 1, ENNReal.ofReal (s / 2)) = ENNReal.ofReal 4⁻¹ := by
    rw [restrict_Ioo_eq_restrict_Ioc, ← ofReal_integral_eq_lintegral_ofReal
      ((by fun_prop : Continuous fun s : ℝ ↦ s / 2).intervalIntegrable 0 1).1,
      ← intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_div, integral_id]
    · norm_num
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      exact div_nonneg hs.1.le two_pos.le
  calc
    _ = ∫⁻ y in Ioi (0 : ℝ), ∫⁻ s in Ioo (0 : ℝ) 1,
        ENNReal.ofReal (y / 2) * f (y / Real.sqrt s) :=
      setLIntegral_congr_fun measurableSet_Ioi fun y _ ↦ lintegral_shell_first_radius y f
    _ = ∫⁻ s in Ioo (0 : ℝ) 1, ∫⁻ y in Ioi (0 : ℝ),
        ENNReal.ofReal (y / 2) * f (y / Real.sqrt s) :=
      lintegral_lintegral_swap hmeas.aemeasurable
    _ = ∫⁻ s in Ioo (0 : ℝ) 1,
        ENNReal.ofReal (s / 2) * ∫⁻ q in Ioi (0 : ℝ), ENNReal.ofReal q * f q :=
      setLIntegral_congr_fun measurableSet_Ioo fun s hs ↦
        lintegral_shell_second_radius s hs.1 f
    _ = _ := by
      rw [lintegral_mul_const'' _ (by fun_prop), hscale, lintegral_radius_eq_lintegral_boost f,
        ← mul_assoc, ← ENNReal.ofReal_mul (by norm_num)]
      norm_num

/-! ### Polar coordinates on `SU(1,1)` -/

/-- The element with top row `(√(1 + q²) z, q w)`, for a radius `q` and phases `z`, `w`. -/
private def normalizedPolar (q : ℝ) (z w : Circle) : SU11 :=
  ofPair ((Real.sqrt (1 + q ^ 2) : ℂ) * (z : ℂ)) ((q : ℂ) * (w : ℂ)) (by
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, Circle.norm_coe, mul_one, sq_abs,
      Real.sq_sqrt (by positivity : 0 ≤ 1 + q ^ 2), add_sub_cancel_right])

/-- The polar element with radius `sinh (t / 2)`. -/
private def boostPolar (p : ℝ × Circle × Circle) : SU11 :=
  normalizedPolar (Real.sinh (p.1 / 2)) p.2.1 p.2.2

private theorem continuous_normalizedPolar :
    Continuous (fun p : ℝ × Circle × Circle ↦ normalizedPolar p.1 p.2.1 p.2.2) := by
  rw [continuous_iff_entryA_entryB]
  simp only [normalizedPolar, entryA_ofPair, entryB_ofPair]
  constructor <;> fun_prop

private theorem measurable_boostPolar : Measurable boostPolar :=
  (continuous_normalizedPolar.comp (by fun_prop :
    Continuous fun p : ℝ × Circle × Circle ↦ (Real.sinh (p.1 / 2), p.2))).measurable

/-- Euler coordinates are polar coordinates with radius `sinh (t / 2)` and the half-sum and
half-difference phases. -/
private theorem euler_eq_boostPolar (α t γ : ℝ) :
    euler α t γ = boostPolar (t, Circle.exp ((α + γ) / 2), Circle.exp ((α - γ) / 2)) := by
  have hcosh : Real.sqrt (1 + Real.sinh (t / 2) ^ 2) = Real.cosh (t / 2) := by
    rw [← Real.cosh_sq', Real.sqrt_sq (Real.cosh_pos _).le]
  ext
  · simp only [boostPolar, normalizedPolar, entryA_ofPair, hcosh, entryA_euler]
  · simp only [boostPolar, normalizedPolar, entryB_ofPair, entryB_euler]

/-- The polar column with radii `x > y > 0` lies in the shell exactly when `x² < 1 + y²`. -/
private theorem polar_mem_ambientShell_iff {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (φ ψ : ℝ) :
    ![Complex.polarCoord.symm (x, φ), Complex.polarCoord.symm (y, ψ)] ∈ ambientShell ↔
      x ∈ Ioo y (Real.sqrt (1 + y ^ 2)) := by
  rw [mem_ambientShell, ambientDeterminant_def]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Complex.norm_polarCoord_symm,
    abs_of_pos hx, abs_of_pos hy, mem_Ioo, sub_pos]
  have hs := Real.sq_sqrt (by positivity : 0 ≤ 1 + y ^ 2)
  constructor
  · rintro ⟨h₁, h₂⟩
    exact ⟨(sq_lt_sq₀ hy.le hx.le).1 h₁, (sq_lt_sq₀ hx.le (Real.sqrt_nonneg _)).1 (by linarith)⟩
  · rintro ⟨h₁, h₂⟩
    have h₂' := (sq_lt_sq₀ hx.le (Real.sqrt_nonneg _)).2 h₂
    exact ⟨(sq_lt_sq₀ hy.le hx.le).2 h₁, by linarith⟩

/-- The normalization of a polar column in the shell. -/
private theorem ambientProject_polar {x y : ℝ} (hy : 0 < y) (φ ψ : ℝ)
    (hxy : x ∈ Ioo y (Real.sqrt (1 + y ^ 2))) :
    ambientProject ![Complex.polarCoord.symm (x, φ), Complex.polarCoord.symm (y, ψ)] =
      normalizedPolar (y / Real.sqrt (x ^ 2 - y ^ 2)) (Circle.exp φ) (Circle.exp ψ)⁻¹ := by
  have hx : 0 < x := hy.trans hxy.1
  set column : Fin 2 → ℂ := ![Complex.polarCoord.symm (x, φ), Complex.polarCoord.symm (y, ψ)]
  have hd : ambientDeterminant column = x ^ 2 - y ^ 2 := by
    simp [column, ambientDeterminant_def, abs_of_pos hx, abs_of_pos hy]
  have hpos : 0 < ambientDeterminant column :=
    (mem_ambientShell.mp ((polar_mem_ambientShell_iff hx hy φ ψ).2 hxy)).1
  have hr : 0 < Real.sqrt (x ^ 2 - y ^ 2) := Real.sqrt_pos.mpr (hd ▸ hpos)
  have hroot : Real.sqrt (1 + (y / Real.sqrt (x ^ 2 - y ^ 2)) ^ 2) =
      x / Real.sqrt (x ^ 2 - y ^ 2) := by
    have hs : Real.sqrt (x ^ 2 - y ^ 2) ^ 2 = x ^ 2 - y ^ 2 := Real.sq_sqrt (hd ▸ hpos).le
    have he : 1 + (y / Real.sqrt (x ^ 2 - y ^ 2)) ^ 2 = (x / Real.sqrt (x ^ 2 - y ^ 2)) ^ 2 := by
      rw [div_pow, div_pow, hs]
      field_simp [(hd ▸ hpos).ne']
      ring
    rw [he, Real.sqrt_sq (div_nonneg hx.le hr.le)]
  ext
  · rw [entryA_ambientProject column hpos, hd, normalizedPolar, entryA_ofPair, hroot,
      Complex.ofReal_div]
    simp only [column, Matrix.cons_val_zero, Complex.polarCoord_symm_apply, Circle.coe_exp,
      Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
    ring
  · rw [entryB_ambientProject column, hd, normalizedPolar, entryB_ofPair,
      Circle.coe_inv_eq_conj, Complex.ofReal_div]
    simp only [column, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Complex.polarCoord_symm_apply, Circle.coe_exp, Complex.exp_mul_I, Complex.ofReal_cos,
      Complex.ofReal_sin, map_mul, Complex.conj_ofReal]
    ring

/-- The integral of `f` over the polar elements of radius `q` against the product of the
arclength measures of the two phases. -/
private def phaseIntegral (f : SU11 → ℝ≥0∞) (q : ℝ) : ℝ≥0∞ :=
  ∫⁻ w, f (normalizedPolar q w.1 w.2) ∂circleArcLength.prod circleArcLength

private theorem measurable_phaseIntegral {f : SU11 → ℝ≥0∞} (hf : Measurable f) :
    Measurable (phaseIntegral f) :=
  (hf.comp continuous_normalizedPolar.measurable).lintegral_prod_right'

/-- The two polar angles on `(-π, π)`, with the second phase inverted, carry Lebesgue measure to
the product of the arclength measures. -/
private theorem lintegral_polar_angles (F : Circle × Circle → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ θ in Ioo (-π) π ×ˢ Ioo (-π) π, F (Circle.exp θ.1, (Circle.exp θ.2)⁻¹)) =
      ∫⁻ w, F w ∂circleArcLength.prod circleArcLength := by
  have h₁ : MeasurePreserving Circle.exp (volume.restrict (Ioo (-π) π)) circleArcLength := by
    simpa only [show -π + 2 * π = π by ring] using measurePreserving_circleExp_restrict_Ioo (-π)
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
  exact (h₁.prod ((Measure.measurePreserving_inv circleArcLength).comp h₁)).lintegral_comp hF

/-- The column with entries in polar coordinates `p.1` and `p.2`. -/
private def polarColumn (p : (ℝ × ℝ) × (ℝ × ℝ)) : Fin 2 → ℂ :=
  ![Complex.polarCoord.symm p.1, Complex.polarCoord.symm p.2]

private theorem measurable_polarColumn : Measurable polarColumn := by
  have h : Continuous fun p : ℝ × ℝ ↦ Complex.polarCoord.symm p := by
    simp only [Complex.polarCoord_symm_apply]
    fun_prop
  refine measurable_pi_iff.mpr (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)
  · simp only [polarColumn, Matrix.cons_val_zero]
    exact h.measurable.comp measurable_fst
  · simp only [polarColumn, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    exact h.measurable.comp measurable_snd

/-- The shell integrand in the polar coordinates `((x, φ), (y, ψ))` of the two entries. -/
private def polarIntegrand (f : SU11 → ℝ≥0∞) (p : (ℝ × ℝ) × (ℝ × ℝ)) : ℝ≥0∞ :=
  ENNReal.ofReal p.1.1 * ENNReal.ofReal p.2.1 *
    ambientShell.indicator (fun z ↦ f (ambientProject z)) (polarColumn p)

private theorem measurable_polarIntegrand {f : SU11 → ℝ≥0∞} (hf : Measurable f) :
    Measurable (polarIntegrand f) :=
  (measurable_fst.fst.ennreal_ofReal.mul measurable_snd.fst.ennreal_ofReal).mul
    (((hf.comp measurable_ambientProject).indicator
      isOpen_ambientShell.measurableSet).comp measurable_polarColumn)

/-- The shell integral in polar coordinates on both entries. -/
private theorem lintegral_ambientShellMeasure_eq_polar (f : SU11 → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ g, f g ∂ambientShellMeasure =
      ∫⁻ p in Complex.polarCoord.target ×ˢ Complex.polarCoord.target, polarIntegrand f p := by
  let e := MeasurableEquiv.finTwoArrow (α := ℝ × ℝ)
  have hset : e ⁻¹' (Complex.polarCoord.target ×ˢ Complex.polarCoord.target) =
      univ.pi fun _ : Fin 2 ↦ Complex.polarCoord.target := by
    ext p
    simp only [mem_preimage, mem_prod, mem_univ_pi, Fin.forall_fin_two]
    -- `e p` is the pair `(p 0, p 1)` by definition.
    exact Iff.rfl
  have he := (volume_preserving_finTwoArrow (ℝ × ℝ)).setLIntegral_comp_preimage_emb
    e.measurableEmbedding (polarIntegrand f)
  rw [ambientShellMeasure_def, lintegral_map hf measurable_ambientProject,
    ← lintegral_indicator isOpen_ambientShell.measurableSet,
    ← Complex.lintegral_comp_pi_polarCoord_symm, ← he, hset]
  refine lintegral_congr fun p ↦ ?_
  have hp : (fun i ↦ Complex.polarCoord.symm (p i)) = polarColumn (e p) := by
    funext i
    -- Both sides are the polar point of `p i`, by definition of `polarColumn` and `e`.
    fin_cases i <;> rfl
  rw [Fin.prod_univ_two, hp, polarIntegrand]
  -- `e p` is the pair `(p 0, p 1)` by definition.
  rfl

/-- For fixed radii, the angular integral of the polar integrand is the phase integral. -/
private theorem lintegral_polarIntegrand_angles {f : SU11 → ℝ≥0∞} (hf : Measurable f) (x y : ℝ) :
    (∫⁻ θ in Ioo (-π) π ×ˢ Ioo (-π) π, polarIntegrand f ((x, θ.1), (y, θ.2))) =
      (Ioo y (Real.sqrt (1 + y ^ 2))).indicator (fun x ↦ ENNReal.ofReal x * ENNReal.ofReal y *
        phaseIntegral f (y / Real.sqrt (x ^ 2 - y ^ 2))) x := by
  rcases le_or_gt y 0 with hy | hy
  · simp [polarIntegrand, ENNReal.ofReal_of_nonpos hy]
  rcases le_or_gt x 0 with hx | hx
  · rw [indicator_of_notMem fun (h : x ∈ Ioo _ _) ↦ hx.not_gt (hy.trans h.1)]
    simp [polarIntegrand, ENNReal.ofReal_of_nonpos hx]
  by_cases h : x ∈ Ioo y (Real.sqrt (1 + y ^ 2))
  · rw [indicator_of_mem h, phaseIntegral, ← lintegral_polar_angles
      (fun w ↦ f (normalizedPolar (y / Real.sqrt (x ^ 2 - y ^ 2)) w.1 w.2)) (hf.comp
      (continuous_normalizedPolar.comp (by fun_prop : Continuous fun w : Circle × Circle ↦
        (y / Real.sqrt (x ^ 2 - y ^ 2), w))).measurable), ← lintegral_const_mul' _ _
      (by finiteness)]
    refine lintegral_congr fun θ ↦ ?_
    rw [polarIntegrand, polarColumn, indicator_of_mem ((polar_mem_ambientShell_iff hx hy _ _).2 h),
      ambientProject_polar hy _ _ h]
  · rw [indicator_of_notMem h]
    have hz (θ : ℝ × ℝ) : polarColumn ((x, θ.1), (y, θ.2)) ∉ ambientShell :=
      fun hmem ↦ h ((polar_mem_ambientShell_iff hx hy θ.1 θ.2).1 hmem)
    simp only [polarIntegrand, indicator_of_notMem (hz _), mul_zero, lintegral_zero]

/-- **The shell measure in polar coordinates**: radial density `16⁻¹ sinh t dt` and the product
of the arclength measures of the phases. -/
private theorem lintegral_ambientShellMeasure (f : SU11 → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ g, f g ∂ambientShellMeasure = ENNReal.ofReal 16⁻¹ *
      ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (Real.sinh t) * phaseIntegral f (Real.sinh (t / 2)) := by
  let c := Equiv.prodProdProdComm ℝ ℝ ℝ ℝ
  have hc : MeasurePreserving c := by
    simpa only [← Measure.volume_eq_prod] using
      measurePreserving_prodProdProdComm (volume : Measure ℝ) volume volume volume
  have hpre : c ⁻¹' (Complex.polarCoord.target ×ˢ Complex.polarCoord.target) =
      (Ioi 0 ×ˢ Ioi 0) ×ˢ (Ioo (-π) π ×ˢ Ioo (-π) π) := by
    ext p
    simp only [c, mem_preimage, Equiv.prodProdProdComm_apply, Complex.polarCoord_target,
      mem_prod]
    tauto
  have hmeas := (measurable_polarIntegrand hf).comp hc.measurable
  have hind : Measurable fun r : ℝ × ℝ ↦ (Ioo r.2 (Real.sqrt (1 + r.2 ^ 2))).indicator
      (fun x ↦ ENNReal.ofReal x * ENNReal.ofReal r.2 *
        phaseIntegral f (r.2 / Real.sqrt (x ^ 2 - r.2 ^ 2))) r.1 :=
    ((by fun_prop : Measurable fun r : ℝ × ℝ ↦ ENNReal.ofReal r.1 * ENNReal.ofReal r.2).mul
      ((measurable_phaseIntegral hf).comp (by fun_prop))).indicator
      ((measurableSet_lt measurable_snd measurable_fst).inter
        (measurableSet_lt measurable_fst (by fun_prop)))
  have hs : MeasurableSet (Complex.polarCoord.target ×ˢ Complex.polarCoord.target) := by
    rw [Complex.polarCoord_target]
    exact (measurableSet_Ioi.prod measurableSet_Ioo).prod (measurableSet_Ioi.prod measurableSet_Ioo)
  rw [lintegral_ambientShellMeasure_eq_polar f hf,
    ← hc.setLIntegral_comp_preimage hs (measurable_polarIntegrand hf), hpre,
    Measure.volume_eq_prod, setLIntegral_prod (fun a ↦ polarIntegrand f (c a)) hmeas.aemeasurable]
  calc
    _ = ∫⁻ r in Ioi 0 ×ˢ Ioi 0, (Ioo r.2 (Real.sqrt (1 + r.2 ^ 2))).indicator
          (fun x ↦ ENNReal.ofReal x * ENNReal.ofReal r.2 *
            phaseIntegral f (r.2 / Real.sqrt (x ^ 2 - r.2 ^ 2))) r.1 :=
      -- `c (r, θ)` is `((r.1, θ.1), (r.2, θ.2))` by definition of `Equiv.prodProdProdComm`.
      setLIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioi) fun r _ ↦
        lintegral_polarIntegrand_angles hf r.1 r.2
    _ = ∫⁻ y in Ioi (0 : ℝ), ∫⁻ x in Ioo y (Real.sqrt (1 + y ^ 2)), ENNReal.ofReal x *
          ENNReal.ofReal y * phaseIntegral f (y / Real.sqrt (x ^ 2 - y ^ 2)) := by
      rw [Measure.volume_eq_prod, setLIntegral_prod_symm _ hind.aemeasurable]
      refine setLIntegral_congr_fun measurableSet_Ioi fun y hy ↦ ?_
      dsimp only
      rw [lintegral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
        inter_eq_left.mpr fun _ (hx : _ ∈ Ioo _ _) ↦ hy.trans hx.1]
    _ = _ := lintegral_shell_radii _ (measurable_phaseIntegral hf)

/-! ### The Euler measure in polar coordinates -/

/-- **`eulerHaar` in polar coordinates**: radial density `(4π²)⁻¹ sinh t dt` and the product of
the arclength measures of the phases. -/
private theorem lintegral_eulerHaar (f : SU11 → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ g, f g ∂eulerHaar = ENNReal.ofReal (4 * π ^ 2)⁻¹ *
      ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (Real.sinh t) * phaseIntegral f (Real.sinh (t / 2)) := by
  set μα := (volume : Measure ℝ).restrict (Ico 0 (2 * π))
  set μt := (volume : Measure ℝ).restrict (Ioi 0)
  set μγ := (volume : Measure ℝ).restrict (Ico (-(2 * π)) (2 * π))
  have hD : volume.restrict eulerDomain = μα.prod (μt.prod μγ) := by
    have hdom : eulerDomain = Ico 0 (2 * π) ×ˢ Ioi 0 ×ˢ Ico (-(2 * π)) (2 * π) := by
      ext ⟨α, t, γ⟩
      simp only [mem_eulerDomain, mem_prod, mem_Ioi]
    rw [hdom, Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.volume_eq_prod,
      ← Measure.prod_restrict]
  -- Move the boost parameter to the front: `(α, t, γ) ↦ (t, α, γ)`.
  have hswap : MeasurePreserving (fun p : ℝ × ℝ × ℝ ↦ (p.2.1, p.1, p.2.2))
      (μα.prod (μt.prod μγ)) (μt.prod (μα.prod μγ)) :=
    (measurePreserving_prodAssoc μt μα μγ).comp
      ((Measure.measurePreserving_swap (μ := μα) (ν := μt)).prod (MeasurePreserving.id μγ) |>.comp
        ((measurePreserving_prodAssoc μα μt μγ).symm MeasurableEquiv.prodAssoc))
  have hphase := measurePreserving_circleExp_add_half_sub_half
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict] at hphase
  have hphaseInt (t : ℝ) : Measurable fun w : Circle × Circle ↦ f (boostPolar (t, w)) :=
    hf.comp (measurable_boostPolar.comp measurable_prodMk_left)
  let H : ℝ × ℝ × ℝ → ℝ≥0∞ := fun q ↦ ENNReal.ofReal (Real.sinh q.1) *
    f (boostPolar (q.1, Circle.exp ((q.2.1 + q.2.2) / 2), Circle.exp ((q.2.1 - q.2.2) / 2)))
  have hH : Measurable H := by
    refine (by fun_prop : Measurable fun q : ℝ × ℝ × ℝ ↦ ENNReal.ofReal (Real.sinh q.1)).mul
      (hf.comp (measurable_boostPolar.comp ?_))
    exact (Continuous.measurable (by fun_prop))
  have hinner (t : ℝ) : ∫⁻ q, H (t, q) ∂μα.prod μγ =
      2 * (ENNReal.ofReal (Real.sinh t) * phaseIntegral f (Real.sinh (t / 2))) := by
    have h := hphase.lintegral_comp (hphaseInt t)
    simp only [H]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, h, lintegral_smul_measure, smul_eq_mul,
      phaseIntegral]
    simp only [boostPolar]
    ring
  rw [eulerHaar_def, lintegral_map hf continuous_euler.measurable, lintegral_smul_measure,
    lintegral_withDensity_eq_lintegral_mul _
      (f := fun p : ℝ × ℝ × ℝ ↦ ENNReal.ofReal (Real.sinh p.2.1)) (by fun_prop)
      (g := fun p ↦ f (euler p.1 p.2.1 p.2.2)) (hf.comp continuous_euler.measurable),
    hD, lintegral_congr fun p ↦ show _ = H (p.2.1, p.1, p.2.2) by
      simp only [Pi.mul_apply, H, euler_eq_boostPolar],
    hswap.lintegral_comp hH, lintegral_prod _ hH.aemeasurable, lintegral_congr hinner,
    lintegral_const_mul' _ _ (by finiteness), smul_eq_mul, ← mul_assoc,
    ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by positivity)]
  congr 2
  field_simp
  ring

/-- **Normalization of `eulerHaar`.** For `T ≥ 0`, the elements `g(α, t, γ)` with `t ≤ T`, which
are those with `‖b‖ ≤ sinh (T / 2)`, have measure `cosh T - 1`. -/
theorem eulerHaar_setOf_norm_entryB_le {T : ℝ} (hT : 0 ≤ T) :
    eulerHaar {g | ‖g.entryB‖ ≤ Real.sinh (T / 2)} = ENNReal.ofReal (Real.cosh T - 1) := by
  set S := {g : SU11 | ‖g.entryB‖ ≤ Real.sinh (T / 2)}
  have hS : MeasurableSet S := (isClosed_le (by fun_prop) continuous_const).measurableSet
  have hphase (t : ℝ) (ht : 0 < t) : phaseIntegral (S.indicator 1) (Real.sinh (t / 2)) =
      (Iic T).indicator 1 t * ENNReal.ofReal (2 * π) ^ 2 := by
    have hmem (w : Circle × Circle) :
        normalizedPolar (Real.sinh (t / 2)) w.1 w.2 ∈ S ↔ t ∈ Iic T := by
      simp only [S, mem_ofPred_eq, normalizedPolar, entryB_ofPair, norm_mul, Complex.norm_real,
        Real.norm_eq_abs, Circle.norm_coe, mul_one, abs_of_pos (Real.sinh_pos_iff.mpr
        (half_pos ht)), Real.sinh_le_sinh, mem_Iic]
      constructor <;> intro h <;> linarith
    simp only [phaseIntegral, indicator_apply, hmem, Pi.one_apply]
    split_ifs
    · rw [lintegral_const, one_mul, ← univ_prod_univ, Measure.prod_prod, circleArcLength_univ,
        sq, one_mul]
    · simp only [lintegral_const, zero_mul]
  have hsinh :
      ∫⁻ t in Ioc 0 T, ENNReal.ofReal (Real.sinh t) = ENNReal.ofReal (Real.cosh T - 1) := by
    rw [← ofReal_integral_eq_lintegral_ofReal (Real.continuous_sinh.integrableOn_Icc.mono_set
      Ioc_subset_Icc_self) (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht ↦
        (Real.sinh_nonneg_iff.mpr ht.1.le)), ← intervalIntegral.integral_of_le hT,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ Real.hasDerivAt_cosh t)
        (Real.continuous_sinh.intervalIntegrable 0 T), Real.cosh_zero]
  have hK : ENNReal.ofReal (4 * π ^ 2)⁻¹ * ENNReal.ofReal (2 * π) ^ 2 = 1 := by
    rw [← ENNReal.ofReal_pow Real.two_pi_pos.le, ← ENNReal.ofReal_mul (by positivity),
      show (4 * π ^ 2)⁻¹ * (2 * π) ^ 2 = 1 by field_simp; ring, ENNReal.ofReal_one]
  calc
    _ = ENNReal.ofReal (4 * π ^ 2)⁻¹ * ∫⁻ t in Ioi 0, (Iic T).indicator
          (fun t ↦ ENNReal.ofReal (2 * π) ^ 2 * ENNReal.ofReal (Real.sinh t)) t := by
      rw [← lintegral_indicator_one hS, lintegral_eulerHaar _ (measurable_one.indicator hS)]
      congr 1
      refine setLIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
      rw [hphase t ht]
      simp only [indicator_apply, Pi.one_apply]
      split_ifs <;> ring
    _ = _ := by
      rw [lintegral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic,
        inter_comm, Ioi_inter_Iic, lintegral_const_mul' _ _ (by finiteness), ← mul_assoc, hK,
        one_mul, hsinh]

/-! ### Comparison with the shell measure -/

/-- **The shell measure is a multiple of `eulerHaar`**: `ambientShellMeasure = (π²/4) eulerHaar`. -/
theorem ambientShellMeasure_eq_smul_eulerHaar :
    ambientShellMeasure = ENNReal.ofReal (π ^ 2 / 4) • eulerHaar := by
  refine Measure.ext_of_lintegral _ fun f hf ↦ ?_
  rw [lintegral_ambientShellMeasure f hf, lintegral_smul_measure, lintegral_eulerHaar f hf,
    smul_eq_mul, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
  congr 2
  field_simp
  norm_num

/-- `eulerHaar` is the multiple `(4/π²)` of the shell measure. -/
private theorem eulerHaar_eq_smul_ambientShellMeasure :
    eulerHaar = (ENNReal.ofReal (π ^ 2 / 4))⁻¹ • ambientShellMeasure := by
  rw [ambientShellMeasure_eq_smul_eulerHaar, smul_smul, ENNReal.inv_mul_cancel
    (ENNReal.ofReal_pos.mpr (by positivity)).ne' ENNReal.ofReal_ne_top, one_smul]

/-- **Haar measure of `SU(1,1)`.** `eulerHaar` is a left Haar measure. -/
theorem isHaarMeasure_eulerHaar : eulerHaar.IsHaarMeasure := by
  have := isHaarMeasure_ambientShellMeasure
  rw [eulerHaar_eq_smul_ambientShellMeasure]
  exact Measure.IsHaarMeasure.smul _ (ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top)
    (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr (by positivity)).ne')

/-- **`SU(1,1)` is unimodular**: `eulerHaar` is right invariant. -/
theorem isMulRightInvariant_eulerHaar : eulerHaar.IsMulRightInvariant := by
  have := isMulRightInvariant_ambientShellMeasure
  rw [eulerHaar_eq_smul_ambientShellMeasure]
  infer_instance

end TauCeti.SU11
