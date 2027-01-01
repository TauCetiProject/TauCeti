/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.OrthogonalGroup.FinTwo.GeneralLinear
public import TauCeti.MeasureTheory.Group.AveragedConstantTerm
public import TauCeti.MeasureTheory.Measure.Haar.Matrix.Iwasawa
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
import TauCeti.LinearAlgebra.Matrix.Charpoly.Discriminant
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Borel
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Centralizer
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.GLPos.Complex
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.NormalForm
import TauCeti.MeasureTheory.Group.OrbitCutoff.Discrete
import TauCeti.MeasureTheory.Integral.Dilation
import TauCeti.MeasureTheory.Integral.InvAddMul
import TauCeti.MeasureTheory.Integral.OddSymmetric
import TauCeti.MeasureTheory.Measure.Haar.ArchimedeanMultHaar
import TauCeti.MeasureTheory.Measure.Smul
import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.Diagonal
import TauCeti.Topology.Instances.Matrix

/-!
# Orbital measures of regular semisimple elements of `GL₂(ℝ)`

A function on `GL₂(ℝ)` that is invariant under conjugation by rotations depends on a matrix `g` only
through its trace, its determinant and its skew coordinate `X(g) = g₁₀ - g₀₁` (`Matrix.skewCoord`).
The trace and the determinant are constant on a conjugacy class, so the orbital integrals of such
functions are determined by the image under `X` of the orbital measure. This file computes that
image for the regular semisimple classes:

* if `g` is elliptic, with `disc g = (tr g)² - 4 det g < 0`, the image of the measure on
  `Z \ GL₂(ℝ)` is `C |disc g|^{-1/2} dX` on `X² > |disc g|`, where the constant `C` only depends on
  the Haar measures of `GL₂(ℝ)` and of its centre `Z`;
* if `g` is hyperbolic, the image of the measure on `G_g \ GL₂(ℝ)` is a positive finite multiple of
  `dX` on `ℝ`.

Both follow from integration in Iwasawa coordinates. If `g` is the matrix of multiplication by
`w ∈ ℂˣ`, then `X((diag(a, 1) n(x) k)⁻¹ g diag(a, 1) n(x) k) = Im w (a⁻¹ + a (1 + x²))`, and the
image of `|a|⁻¹ da dx` under this function is found with polar coordinates. If `g = diag(t₀, t₁)`,
then `X(k⁻¹ g n(x) k) = - t₀ x`.

## Main results

* `TauCeti.GL2.exists_map_skewCoord_orbitalMeasure_center`: the image of the orbital measures of
  elliptic elements.
* `TauCeti.GL2.exists_map_skewCoord_orbitalMeasure_centralizer`: the image of the orbital measures
  of hyperbolic elements.

## References

* H. Jacquet and R. P. Langlands, *Automorphic Forms on GL(2)*, Lecture Notes in Mathematics 114,
  Springer (1970), §16.
-/

public section

open MeasureTheory Measure Set Matrix Real TauCeti.UpperUnitriangularGroup
open Matrix.GeneralLinearGroup (upperRightHom)
open scoped ENNReal

local notation "G" => GL (Fin 2) ℝ

namespace Matrix

/-- The skew coordinate is measurable on `GL₂(ℝ)`. -/
theorem measurable_skewCoord_coe : Measurable fun g : G ↦ skewCoord g :=
  (continuous_skewCoord.comp Units.continuous_val).measurable

end Matrix

namespace TauCeti.GL2

/-- The matrix of multiplication by `w ∈ ℂˣ` in the basis `1, i`, as an element of `GL₂(ℝ)`. -/
local notation "ofC " w:max => (GLPos.ofComplexUnits w : G)

/-- The skew coordinate on the conjugacy class of `w ∈ ℂˣ`, in Iwasawa coordinates. -/
private theorem skewCoord_inv_mul_ofComplexUnits_mul (w : ℂˣ) (a : ℝˣ) (x : ℝ) :
    skewCoord ((GeneralLinearGroup.diagonal ![a, 1] * upperRightHom x)⁻¹ * ofC w *
      (GeneralLinearGroup.diagonal ![a, 1] * upperRightHom x) : G) =
      (w : ℂ).im * ((a : ℝ)⁻¹ + a * (1 + x ^ 2)) := by
  have hu (x : ℝ) : (upperRightHom x : G).val = !![1, x; 0, 1] := by simp [upperRightHom]
  have hd : (GeneralLinearGroup.diagonal ![a, 1]).val = !![(a : ℝ), 0; 0, 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  have hd' : (GeneralLinearGroup.diagonal ![a, 1])⁻¹.val = !![(a : ℝ)⁻¹, 0; 0, 1] := by
    rw [← map_inv, GeneralLinearGroup.coe_diagonal_apply]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  rw [_root_.mul_inv_rev, ← AddChar.map_neg_eq_inv]
  simp only [Units.val_mul, GLPos.coe_ofComplexUnits_eq_of, hu, hd, hd', mul_fin_two, skewCoord_of]
  field_simp
  ring

/-! ### The radial integral -/

/-- The image of `a⁻¹ da dx` on `a > 0` under `(a⁻¹ + a (1 + x²)) / 2` is `2π du` on `u > 1`. -/
private theorem lintegral_radius {h : ℝ → ℝ≥0∞} (hh : Measurable h) :
    ∫⁻ x : ℝ, ∫⁻ a in Ioi (0 : ℝ), ENNReal.ofReal a⁻¹ * h ((a⁻¹ + a * (1 + x ^ 2)) / 2) =
      ENNReal.ofReal (2 * π) * ∫⁻ u in Ioi (1 : ℝ), h u := by
  have hsub : ∫⁻ u in Ioi (1 : ℝ), h u =
      ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r / √(1 + r ^ 2)) * h √(1 + r ^ 2) := by
    have himage : (fun r : ℝ ↦ √(1 + r ^ 2)) '' Ioi 0 = Ioi 1 := by
      ext u
      constructor
      · rintro ⟨r, hr : 0 < r, rfl⟩
        exact (lt_sqrt zero_le_one).2 (by linarith [pow_pos hr 2])
      · intro (hu : 1 < u)
        refine ⟨√(u ^ 2 - 1), sqrt_pos.2 (by nlinarith), ?_⟩
        simp only
        rw [sq_sqrt (by nlinarith), add_sub_cancel, sqrt_sq (by linarith)]
    have hinj : InjOn (fun r : ℝ ↦ √(1 + r ^ 2)) (Ioi 0) := fun r hr s hs hrs ↦
      (pow_left_inj₀ (le_of_lt hr) (le_of_lt hs) two_ne_zero).1
        (by linarith [(sqrt_inj (by positivity) (by positivity)).1 hrs])
    rw [← himage, lintegral_image_eq_lintegral_abs_deriv_mul (f' := fun r ↦ r / √(1 + r ^ 2))
      measurableSet_Ioi (fun r _ ↦ ?_) hinj]
    · refine setLIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) ↦ ?_
      rw [abs_of_pos (by positivity)]
    · have := ((hasDerivAt_pow 2 r).const_add 1).sqrt (by positivity)
      exact (this.congr_deriv (by field_simp; norm_num)).hasDerivWithinAt
  rw [lintegral_congr fun x : ℝ ↦
      lintegral_Ioi_inv_mul_comp_inv_add_mul (h := h) (by positivity : 0 < 1 + x ^ 2),
    lintegral_lintegral (f := fun x w : ℝ ↦
      ENNReal.ofReal (√(1 + x ^ 2 + w ^ 2))⁻¹ * h √(1 + x ^ 2 + w ^ 2)) (by fun_prop),
    ← Measure.volume_eq_prod, ← lintegral_comp_polarCoord_symm, polarCoord_target,
    Measure.volume_eq_prod, setLIntegral_prod _ (by fun_prop), hsub,
    ← lintegral_const_mul _ (by fun_prop)]
  refine setLIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) ↦ ?_
  have hsq (θ : ℝ) : 1 + (r * cos θ) ^ 2 + (r * sin θ) ^ 2 = 1 + r ^ 2 := by
    linear_combination r ^ 2 * sin_sq_add_cos_sq θ
  simp only [polarCoord_symm_apply, hsq, smul_eq_mul, lintegral_const, Measure.restrict_apply_univ,
    Real.volume_Ioo]
  rw [div_eq_mul_inv, ENNReal.ofReal_mul hr.le, show π - -π = 2 * π by ring]
  ring

open scoped Pointwise in
/-- The image of `|a|⁻¹ da dx` under `c (a⁻¹ + a (1 + x²))` is `π |c|⁻¹ dt` on `|t| > 2 |c|`. -/
private theorem lintegral_torus_radius {c : ℝ} (hc : c ≠ 0) {h : ℝ → ℝ≥0∞} (hh : Measurable h) :
    ∫⁻ a : ℝˣ, (∫⁻ x : ℝ, h (c * ((a : ℝ)⁻¹ + a * (1 + x ^ 2)))) ∂realUnitsMultHaar =
      ENNReal.ofReal (2 * π) * (ENNReal.ofReal (2 * |c|)⁻¹ * ∫⁻ t in {t | 2 * |c| < |t|}, h t) := by
  let H (u : ℝ) : ℝ≥0∞ := h (2 * c * u) + h (2 * c * -u)
  have hH : Measurable H := by fun_prop
  have hs : Ioi (1 : ℝ) ∪ -Ioi 1 = (fun u ↦ 2 * c * u) ⁻¹' {t | 2 * |c| < |t|} := by
    ext u
    have h2 : 2 * |c| < |2 * c * u| ↔ 1 < |u| := by
      rw [abs_mul, abs_mul, abs_two, lt_mul_iff_one_lt_right (by positivity)]
    rw [mem_union, mem_Ioi, Set.mem_neg, mem_Ioi, ← lt_abs, mem_preimage, mem_ofPred_eq, h2]
  have hd : Disjoint (Ioi (1 : ℝ)) (-Ioi 1) :=
    Set.disjoint_left.2 fun u (hu : 1 < u) (hu' : 1 < -u) ↦ by linarith
  rw [lintegral_realUnitsMultHaar_eq_setLIntegral_Ioi
    (f := fun a ↦ ∫⁻ x : ℝ, h (c * (a⁻¹ + a * (1 + x ^ 2)))) (by fun_prop)]
  calc _ = ∫⁻ a in Ioi (0 : ℝ), ∫⁻ x : ℝ, ENNReal.ofReal a⁻¹ * H ((a⁻¹ + a * (1 + x ^ 2)) / 2) := by
        refine lintegral_congr fun a ↦ ?_
        rw [← lintegral_add_left (by fun_prop), ← lintegral_const_mul _ (by fun_prop)]
        refine lintegral_congr fun x ↦ ?_
        simp only [H]
        congr 3 <;> ring_nf
    _ = ∫⁻ x : ℝ, ∫⁻ a in Ioi (0 : ℝ), ENNReal.ofReal a⁻¹ * H ((a⁻¹ + a * (1 + x ^ 2)) / 2) :=
        lintegral_lintegral_swap (by fun_prop)
    _ = ENNReal.ofReal (2 * π) * ∫⁻ u in Ioi 1, H u := lintegral_radius hH
    _ = _ := by
        have h1 := setLIntegral_comp_add_smul volume h 0 (mul_ne_zero two_ne_zero hc)
          {t | 2 * |c| < |t|}
        simp only [zero_add, smul_eq_mul, Module.finrank_self, pow_one, abs_inv, abs_mul,
          abs_two] at h1
        rw [← h1, ← hs, setLIntegral_union_neg_eq_setLIntegral_add_comp_neg measurableSet_Ioi hd
          (by fun_prop)]

/-! ### Integration in Iwasawa coordinates -/

/-- The homomorphism `(a, z) ↦ diag(a, 1) z` from `ℝˣ × Z` onto the diagonal torus. -/
private noncomputable def torusHom : ℝˣ × Subgroup.center G →* G :=
  MonoidHom.noncommCoprod
    ((GL2Borel ℝ).subtype.comp (GL2Borel.torusHom.comp (MonoidHom.inl ℝˣ ℝˣ)))
    (Subgroup.center G).subtype fun _ z ↦ by
      rw [Subgroup.subtype_apply, commute_iff_eq]
      exact Subgroup.mem_center_iff.1 z.property _

private theorem torusHom_apply (p : ℝˣ × Subgroup.center G) :
    torusHom p = GeneralLinearGroup.diagonal ![p.1, 1] * p.2 := by
  simp only [torusHom, MonoidHom.noncommCoprod_apply, MonoidHom.comp_apply, MonoidHom.inl_apply,
    Subgroup.subtype_apply, GL2Borel.coe_torusHom_eq_diagonal]

private theorem continuous_torusHom : Continuous torusHom := by
  simp only [funext torusHom_apply]
  refine (continuous_diagGL.comp ?_).mul (by fun_prop)
  fun_prop

private theorem range_torusHom : torusHom.range = diagonalTorus ℝ 2 := by
  ext g
  rw [MonoidHom.mem_range, mem_diagonalTorus_iff_exists_diagGL]
  constructor
  · rintro ⟨⟨a, z, hz⟩, rfl⟩
    obtain ⟨r, rfl⟩ := GeneralLinearGroup.center_eq_range_scalar.le hz
    exact ⟨![a * r, r], by rw [torusHom_apply]; ext i j; fin_cases i <;> fin_cases j <;> simp⟩
  · rintro ⟨t, rfl⟩
    refine ⟨(t 0 / t 1, ⟨_, GeneralLinearGroup.center_eq_range_scalar.ge ⟨t 1, rfl⟩⟩), ?_⟩
    rw [torusHom_apply]
    ext i j
    fin_cases i <;> fin_cases j <;> simp

private theorem torusHom_mul (a : ℝˣ) (z : Subgroup.center G) (y : G) :
    torusHom (a, z) * y = z * (GeneralLinearGroup.diagonal ![a, 1] * y) := by
  rw [torusHom_apply, Subgroup.mem_center_iff.1 z.property, mul_assoc]

private theorem skewCoord_orbit (w : ℂˣ) (k : rotationSubgroup) (a : ℝˣ) (z : Subgroup.center G)
    (x : ℝ) :
    skewCoord ((torusHom (a, z) * upperRightHom x * k : G)⁻¹ * ofC w *
      (torusHom (a, z) * upperRightHom x * k) : G) =
      (w : ℂ).im * ((a : ℝ)⁻¹ + a * (1 + x ^ 2)) := by
  let y : G := GeneralLinearGroup.diagonal ![a, 1] * upperRightHom x
  have h : torusHom (a, z) * upperRightHom x * k = z • (y * k) := by
    rw [mul_assoc, torusHom_mul, mul_assoc, Subgroup.smul_def, smul_eq_mul]
  have h' : (y * k : G)⁻¹ * ofC w * (y * k) = (k : G)⁻¹ * (y⁻¹ * ofC w * y) * k := by
    group
  rw [h, Subgroup.conj_smul_eq_of_le_centralizer (Subgroup.center_le_centralizer _), h',
    Units.val_mul, Units.val_mul, coe_units_inv, skewCoord_rotation_conj,
    skewCoord_inv_mul_ofComplexUnits_mul]

private theorem hasOrbitCutoff_of_isMulCommutative {H : Subgroup G} [IsMulCommutative H]
    (hH : IsClosed (H : Set G)) (ν : Measure H) [ν.IsHaarMeasure] : HasOrbitCutoff ν G := by
  have : LocallyCompactSpace H := hH.locallyCompactSpace
  have : ν.IsMulRightInvariant := by open scoped IsMulCommutative in infer_instance
  exact MeasureTheory.Subgroup.hasOrbitCutoff_of_isClosed ν

private theorem isInvInvariant_of_isMulCommutative {H : Subgroup G} [IsMulCommutative H]
    (hH : IsClosed (H : Set G)) (ν : Measure H) [ν.IsHaarMeasure] : ν.IsInvInvariant := by
  have : LocallyCompactSpace H := hH.locallyCompactSpace
  open scoped IsMulCommutative in exact IsHaarMeasure.isInvInvariant_of_regular ν

variable (μ : Measure G) [μ.IsHaarMeasure]

/-! ### Elliptic elements -/

/-- The integral of an orbit cutoff for the centre times a function of the skew coordinate, over
`diag(a, 1) z n(x) k` for a fixed rotation `k`: the cutoff integrates to one over `z`. -/
private theorem lintegral_cutoff_orbit {ν : Measure (Subgroup.center G)} [SFinite ν]
    {β : G → ℝ≥0∞} (hβ : IsOrbitCutoff ν β) (w : ℂˣ)
    {h : ℝ → ℝ≥0∞} (hh : Measurable h) (k : rotationSubgroup) :
    ∫⁻ m : ℝˣ × Subgroup.center G, ∫⁻ n : upperUnitriangularGroup (Fin 2) ℝ,
      (β (torusHom m * n * k) * h (skewCoord ((torusHom m * n * k : G)⁻¹ * ofC w *
        (torusHom m * n * k) : G))) ∂finTwoMeasure volume ∂realUnitsMultHaar.prod ν =
      ∫⁻ a : ℝˣ, (∫⁻ x : ℝ, h ((w : ℂ).im * ((a : ℝ)⁻¹ + a * (1 + x ^ 2))))
        ∂realUnitsMultHaar := by
  have hβm := hβ.measurable
  have hu : Measurable fun x : ℝ ↦ (upperRightHom x : G) :=
    GeneralLinearGroup.continuous_upperRightHom.measurable
  have ht : Measurable torusHom := continuous_torusHom.measurable
  have hn (m : ℝˣ × Subgroup.center G) := lintegral_finTwoMeasure_coe volume fun n : G ↦
    β (torusHom m * n * k) * h (skewCoord ((torusHom m * n * k : G)⁻¹ * ofC w *
        (torusHom m * n * k) : G))
  simp only [hn]
  rw [lintegral_prod _ (by
    refine Measurable.aemeasurable (Measurable.lintegral_prod_right
      (f := fun (p : ℝˣ × Subgroup.center G) (x : ℝ) ↦ β (torusHom p * upperRightHom x * k) *
        h (skewCoord ((torusHom p * upperRightHom x * k : G)⁻¹ * ofC w *
          (torusHom p * upperRightHom x * k) : G))) ?_)
    have h1 : Measurable fun p : (ℝˣ × Subgroup.center G) × ℝ ↦
      torusHom p.1 * upperRightHom p.2 * (k : G) := by fun_prop
    have h2 := measurable_skewCoord_coe.comp ((h1.inv.mul_const (ofC w)).mul h1)
    exact (hβm.comp h1).mul (hh.comp h2))]
  refine lintegral_congr fun a ↦ ?_
  simp only [skewCoord_orbit]
  rw [lintegral_lintegral_swap (by
    refine Measurable.aemeasurable ?_
    have h1 : Measurable fun p : Subgroup.center G × ℝ ↦
      torusHom (a, p.1) * upperRightHom p.2 * (k : G) := by fun_prop
    exact (hβm.comp h1).mul (by fun_prop))]
  refine lintegral_congr fun x ↦ ?_
  have h1 := hβ.lintegral_smul (GeneralLinearGroup.diagonal ![a, 1] * (upperRightHom x * k))
  have h2 (z : Subgroup.center G) : torusHom (a, z) * upperRightHom x * (k : G) =
      z • (GeneralLinearGroup.diagonal ![a, 1] * (upperRightHom x * (k : G))) := by
    rw [mul_assoc, torusHom_mul, Subgroup.smul_def, smul_eq_mul]
  simp only [h2]
  rw [lintegral_mul_const _ (by exact hβm.comp (measurable_smul_const _)), h1, one_mul]

omit [μ.IsHaarMeasure] in
/-- The image under the skew coordinate of the orbital measure of `w ∈ ℂˣ`. -/
private theorem smul_map_skewCoord_ofComplexUnits
    (ν : Measure (Subgroup.center G)) [ν.IsHaarMeasure] {d : ℝ≥0∞}
    (hd : ∀ f : G → ℝ≥0∞, Measurable f →
      ∫⁻ k : rotationSubgroup, ∫⁻ m, ∫⁻ n : upperUnitriangularGroup (Fin 2) ℝ,
        f (torusHom m * n * k) ∂finTwoMeasure volume ∂realUnitsMultHaar.prod ν ∂haar =
          d * ∫⁻ g, f g ∂μ) {w : ℂˣ} (hw : (w : ℂ).im ≠ 0) :
    d • (μ.orbitalMeasure ν (Subgroup.center_le_centralizer {ofC w})).map
        (fun g : G ↦ skewCoord g) =
      ((haar : Measure rotationSubgroup) univ * ENNReal.ofReal (2 * π) *
        ENNReal.ofReal (2 * |(w : ℂ).im|)⁻¹) •
        volume.restrict {t : ℝ | 2 * |(w : ℂ).im| < |t|} := by
  refine ext_of_lintegral _ fun h hh ↦ ?_
  have : LocallyCompactSpace (Subgroup.center G) :=
    Subgroup.isClosed_center.locallyCompactSpace
  have := hasOrbitCutoff_of_isMulCommutative Subgroup.isClosed_center ν
  have hβ := ν.isOrbitCutoff_orbitCutoff (X := G)
  have hf : Measurable fun g : G ↦ h (skewCoord g) := hh.comp measurable_skewCoord_coe
  have hm : Measurable fun x : G ↦
      ν.orbitCutoff x * h (skewCoord (x⁻¹ * ofC w * x : G)) :=
    hβ.measurable.mul (hf.comp (f := fun x : G ↦ x⁻¹ * ofC w * x) (by fun_prop))
  have h2 := hd _ hm
  rw [lintegral_congr (lintegral_cutoff_orbit hβ w hh), lintegral_const,
    lintegral_torus_radius hw hh] at h2
  rw [lintegral_smul_measure, lintegral_smul_measure, lintegral_map hh measurable_skewCoord_coe,
    lintegral_orbitalMeasure_eq_lintegral_mul μ ν _ hf, smul_eq_mul, smul_eq_mul, ← h2]
  generalize (haar : Measure rotationSubgroup) univ = c
  rw [mul_comm _ c]
  simp only [mul_assoc]

/-- **The orbital measures of elliptic elements.** For Haar measures `μ` on `GL₂(ℝ)` and `ν` on its
centre there is a constant `C ∈ (0, ∞)` such that the image under the skew coordinate of the
orbital measure of an elliptic element `g` is `C |disc g|^{-1/2}` times the Lebesgue measure on
`|t| > |disc g|^{1/2}`. -/
theorem exists_map_skewCoord_orbitalMeasure_center (ν : Measure (Subgroup.center G))
    [ν.IsHaarMeasure] : ∃ C : ℝ≥0∞, C ≠ 0 ∧ C ≠ ∞ ∧ ∀ g : G, g.IsElliptic →
      (μ.orbitalMeasure ν (Subgroup.center_le_centralizer {g})).map (fun h : G ↦ skewCoord h) =
        (C * ENNReal.ofReal (√(-g.val.discr))⁻¹) •
          volume.restrict {t : ℝ | √(-g.val.discr) < |t|} := by
  have : LocallyCompactSpace (Subgroup.center G) :=
    Subgroup.isClosed_center.locallyCompactSpace
  have : ν.IsMulRightInvariant := by open scoped IsMulCommutative in infer_instance
  obtain ⟨d, hd⟩ := exists_lintegral_iwasawa_real μ (realUnitsMultHaar.prod ν) continuous_torusHom
    range_torusHom
  let κ : ℝ≥0∞ := (haar : Measure rotationSubgroup) univ * ENNReal.ofReal (2 * π)
  have hκ : κ ≠ 0 := mul_ne_zero (NeZero.ne _) (by simp [pi_pos])
  have hκ' : κ ≠ ∞ := ENNReal.mul_ne_top (measure_ne_top _ _) ENNReal.ofReal_ne_top
  have key {w : ℂˣ} (hw : (w : ℂ).im ≠ 0) := smul_map_skewCoord_ofComplexUnits μ ν hd hw
  have hd' : d ≠ 0 ∧ d ≠ ∞ := by
    have hI : ((Units.mk0 Complex.I Complex.I_ne_zero : ℂˣ) : ℂ).im = 1 := by simp
    have hs : Icc (3 : ℝ) 4 ⊆ {t | 2 * |(1 : ℝ)| < |t|} := fun t ht ↦ by
      have := le_abs_self t
      have := ht.1
      simp only [abs_one, mem_ofPred_eq]
      linarith
    have h := key (w := Units.mk0 Complex.I Complex.I_ne_zero) (by rw [hI]; exact one_ne_zero)
    rw [hI] at h
    refine ne_zero_and_ne_top_of_smul_eq h (s := Icc 3 4) ?_ ?_ <;>
    rw [_root_.smul_apply, Measure.restrict_eq_self _ hs, Real.volume_Icc, smul_eq_mul]
    · exact mul_ne_zero (mul_ne_zero hκ (by norm_num)) (by norm_num)
    · finiteness
  refine ⟨κ / d, ENNReal.div_ne_zero.2 ⟨hκ, hd'.2⟩, ENNReal.div_ne_top hκ' hd'.1, fun g hg ↦ ?_⟩
  obtain ⟨w, hw, hwg⟩ := GLPos.exists_isConj_ofComplexUnits hg
  obtain ⟨y, rfl⟩ := isConj_iff.1 hwg.symm
  have := hasOrbitCutoff_of_isMulCommutative Subgroup.isClosed_center ν
  have := isInvInvariant_of_isMulCommutative Subgroup.isClosed_center ν
  rw [orbitalMeasure_conj_of_le_centralizer μ ν (Subgroup.center_le_centralizer {ofC w})
    (Subgroup.center_le_centralizer {y})]
  have hp : 0 < √(-(y * ofC w * y⁻¹ : G).val.discr) := sqrt_pos.2 (neg_pos.2 hg)
  generalize √(-(y * ofC w * y⁻¹ : G).val.discr) = s at hw hp ⊢
  have him : (w : ℂ).im = s / 2 := by rw [hw]
  have h2 : 2 * |(w : ℂ).im| = s := by rw [him, abs_of_pos (by positivity)]; ring
  have h := key (w := w) (by rw [him]; positivity)
  rw [h2] at h
  rw [ENNReal.div_eq_inv_mul, mul_assoc]
  exact eq_smul_of_smul_eq_smul hd'.1 hd'.2 h

/-! ### Hyperbolic elements -/

/-- The image of the measure on `N × K` under `(n, k) ↦ X(k⁻¹ diag(t₀, t₁) n k) = X(diag(t₀, t₁) n)`
is a multiple of the Lebesgue measure. -/
private theorem map_skewCoord_diagonal (t : Fin 2 → ℝˣ) :
    ((finTwoMeasure (volume : Measure ℝ)).prod (haar : Measure rotationSubgroup)).map
        (fun p ↦ skewCoord ((p.2 : G)⁻¹ * (GeneralLinearGroup.diagonal t * p.1) * p.2 : G)) =
      ((haar : Measure rotationSubgroup) univ * ENNReal.ofReal |(-(t 0 : ℝ))⁻¹|) • volume := by
  have hm : Measurable fun n : upperUnitriangularGroup (Fin 2) ℝ ↦
      skewCoord (GeneralLinearGroup.diagonal t * n : G) :=
    measurable_skewCoord_coe.comp (by fun_prop)
  simp only [Units.val_mul, coe_units_inv, skewCoord_rotation_conj]
  simp only [← Units.val_mul]
  rw [← Function.comp_def (fun n : upperUnitriangularGroup (Fin 2) ℝ ↦
      skewCoord (GeneralLinearGroup.diagonal t * n : G)) Prod.fst,
    ← Measure.map_map hm measurable_fst, Measure.map_fst_prod,
    Measure.map_smul _ hm.aemeasurable, ← smul_smul,
    ← Real.map_volume_mul_left (neg_ne_zero.2 (t 0).ne_zero)]
  congr 1
  refine ext_of_lintegral _ fun f hf ↦ ?_
  rw [lintegral_map hf hm, lintegral_map hf (by fun_prop),
    lintegral_finTwoMeasure_coe volume fun g : G ↦
      f (skewCoord (GeneralLinearGroup.diagonal t * g : G))]
  simp [upperRightHom]

/-- The orbital measure of a regular diagonal element, for the quotient by the diagonal torus. -/
private theorem exists_map_skewCoord_orbitalMeasure_diagonal {H : Subgroup G} (ν : Measure H)
    [ν.IsHaarMeasure] (hH : H = diagonalTorus ℝ 2) {t : Fin 2 → ℝˣ} (ht : t 0 ≠ t 1)
    {γ : G} (hγ : γ = GeneralLinearGroup.diagonal t) (hHt : H ≤ Subgroup.centralizer {γ}) :
    ∃ C : ℝ≥0∞, C ≠ 0 ∧ C ≠ ∞ ∧
      (μ.orbitalMeasure ν hHt).map (fun h : G ↦ skewCoord h) = C • volume := by
  subst hH hγ
  have hcl := isClosed_diagonalTorus (k := ℝ) (n := 2)
  have : LocallyCompactSpace (diagonalTorus ℝ 2) := hcl.locallyCompactSpace
  have : SigmaCompactSpace (diagonalTorus ℝ 2) := hcl.isClosedEmbedding_subtypeVal.sigmaCompactSpace
  have : ν.IsMulRightInvariant := by open scoped IsMulCommutative in infer_instance
  have := hasOrbitCutoff_of_isMulCommutative hcl ν
  obtain ⟨d, hd⟩ := exists_lintegral_iwasawa_real μ ν (i := (diagonalTorus ℝ 2).subtype)
    continuous_subtypeVal (Subgroup.range_subtype _)
  have hu : 1 - ((t 1 / t 0 : ℝˣ) : ℝ) ≠ 0 :=
    sub_ne_zero.2 fun h ↦ ht (div_eq_one.1 (Units.ext h.symm)).symm
  have h := congrArg (Measure.map fun g : G ↦ skewCoord g) (smul_orbitalMeasure_eq_smul_map hHt hd
    fun f _ ↦ lintegral_finTwoMeasure_inv_mul_diagonal_mul volume (Units.val_mk0 hu) f)
  rw [Measure.map_smul _ measurable_skewCoord_coe.aemeasurable,
    Measure.map_smul _ measurable_skewCoord_coe.aemeasurable,
    Measure.map_map measurable_skewCoord_coe (by fun_prop), Function.comp_def,
    map_skewCoord_diagonal, smul_smul] at h
  generalize hc : (distribHaarChar ℝ (Units.mk0 _ hu) : ℝ≥0∞)⁻¹ *
    ((haar : Measure rotationSubgroup) univ * ENNReal.ofReal |(-(t 0 : ℝ))⁻¹|) = c at h
  have hc0 : c ≠ 0 := by
    simpa [← hc] using NeZero.ne ((haar : Measure rotationSubgroup) univ)
  have hc1 : c ≠ ∞ := by
    rw [← hc]
    have := distribHaarChar_pos (A := ℝ) (g := Units.mk0 _ hu) |>.ne'
    finiteness
  have hd' := ne_zero_and_ne_top_of_smul_eq h
    (s := Icc 0 1) (by simpa using hc0) (by simpa using hc1)
  exact ⟨d⁻¹ * c, mul_ne_zero (ENNReal.inv_ne_zero.2 hd'.2) hc0,
    ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 hd'.1) hc1, eq_smul_of_smul_eq_smul hd'.1 hd'.2 h⟩

/-- **The orbital measures of hyperbolic elements.** The image under the skew coordinate of the
orbital measure of a hyperbolic element, for the quotient by its centralizer, is `C` times the
Lebesgue measure for some `C ∈ (0, ∞)`. -/
theorem exists_map_skewCoord_orbitalMeasure_centralizer {g : G} (hg : g.IsHyperbolic)
    (ν : Measure (Subgroup.centralizer {g})) [ν.IsHaarMeasure] :
    ∃ C : ℝ≥0∞, C ≠ 0 ∧ C ≠ ∞ ∧
      (μ.orbitalMeasure ν le_rfl).map (fun h : G ↦ skewCoord h) = C • volume := by
  obtain ⟨a, b, hab, hconj⟩ :=
    exists_isConj_diagGL_of_isSquare_discr (Real.isSquare_iff.2 hg.le) hg.ne'
  obtain ⟨y, hy⟩ := isConj_iff.1 hconj
  have hne : (![a, b] : Fin 2 → ℝˣ) 0 ≠ ![a, b] 1 := by simpa using hab
  have hH : (Subgroup.centralizer {g}).map (MulAut.conj y).toMonoidHom = diagonalTorus ℝ 2 := by
    rw [← centralizer_diagGL hne, ← hy]
    simp [MulEquiv.map_centralizer]
  have hcl : IsClosed (Subgroup.centralizer {g} : Set G) := Set.isClosed_centralizer _
  have : SigmaCompactSpace (Subgroup.centralizer {g}) :=
    hcl.isClosedEmbedding_subtypeVal.sigmaCompactSpace
  let e := (MulAut.conj y).subgroupMap (Subgroup.centralizer {g})
  have : (ν.map e).IsHaarMeasure :=
    e.isHaarMeasure_map ν
      (((by fun_prop : Continuous fun h : G ↦ y * h * y⁻¹).comp continuous_subtypeVal).subtype_mk _)
      (((by fun_prop : Continuous fun h : G ↦ y⁻¹ * h * y).comp continuous_subtypeVal).subtype_mk _)
  have : IsMulCommutative (Subgroup.centralizer {g}) :=
    isMulCommutative_centralizer_of_notMem_range_scalar
      (notMem_range_scalar_of_discr_ne_zero hg.ne')
  have := isInvInvariant_of_isMulCommutative hcl ν
  have := hasOrbitCutoff_of_isMulCommutative hcl ν
  rw [← orbitalMeasure_conj μ ν le_rfl y]
  exact exists_map_skewCoord_orbitalMeasure_diagonal μ (ν.map e) hH hne hy _

end TauCeti.GL2
