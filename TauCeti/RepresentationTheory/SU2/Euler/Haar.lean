/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Matrix.MeasurableSpace
public import TauCeti.RepresentationTheory.SU2.Borel
public import TauCeti.RepresentationTheory.SU2.Euler.Basic
public import TauCeti.RepresentationTheory.Compact.Haar
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.MeasureTheory.Constructions.HaarToSphere

/-!
# Haar measure of `SU(2)` and `SO(3)` in Euler angles

In Edmonds's Euler coordinates `(α, β, γ)` on `eulerBox = [0, 2π) × (0, π) × [-2π, 2π)`, the
normalized Haar probability measure of `SU(2)` is the pushforward of the Euler-angle measure

`(16π²)⁻¹ sin β dα dβ dγ`.

To identify this pushforward with `TauCeti.haarProb SU2`
(`TauCeti/RepresentationTheory/Compact/Haar.lean`), we transfer Lebesgue surface measure on the
unit sphere `S³ ⊂ EuclideanSpace ℂ (Fin 2)` to `SU(2)` along the first-column homeomorphism
`g ↦ (g 0 0, g 1 0)`. Under this identification, left multiplication by `h ∈ SU(2)` corresponds to
the unitary linear isometry of `h` on `EuclideanSpace ℂ (Fin 2)`, so the transferred sphere measure
is left-invariant via `LinearIsometryEquiv.map_toSphere`
(`TauCeti/MeasureTheory/Constructions/HaarToSphere.lean`). A two-step polar-coordinate
reduction—using Mathlib's `Complex.polarCoord` on `ℂ × ℂ` and `polarCoord` on `(0, ∞) × (0, ∞)`
together with `2π`-periodicity on `AddCircle (2 * π)`—shows that this left-invariant measure equals
`(2π²)` times the pushforward of `eulerMeasure`, and an explicit Fubini calculation shows
`eulerMeasure Set.univ = 1`.

Pushing `TauCeti.haarProb SU2` forward along the double cover `TauCeti.SU2.toSO3`
(`TauCeti/RepresentationTheory/SU2/Adjoint.lean`) gives the normalized Haar probability measure of
`SO(3)`.

## Main declarations

* `TauCeti.SU2.eulerMeasure`: the normalized Euler-angle measure
  `(16π²)⁻¹ sin β dα dβ dγ` supported on `eulerBox`.
* `TauCeti.SU2.haarProb_eq_map_eulerMeasure`: `TauCeti.haarProb SU2` is the image of
  `TauCeti.SU2.eulerMeasure` under `(α, β, γ) ↦ euler α β γ`.
* `TauCeti.SU2.lintegral_haarProb_eq_setLIntegral_eulerBox`: Lebesgue integration against
  `TauCeti.haarProb SU2` in Euler coordinates.
* `TauCeti.SU2.integral_haarProb_eq_setIntegral_eulerBox`: Bochner integration against
  `TauCeti.haarProb SU2` in Euler coordinates.
* `TauCeti.SU2.map_toSO3_haarProb`, `TauCeti.SU2.map_coe_toSO3_haarProb`: pushing
  `TauCeti.haarProb SU2` forward along `TauCeti.SU2.toSO3` gives `TauCeti.haarProb SO(3)`.

## References

* A. R. Edmonds, *Angular Momentum in Quantum Mechanics*, Princeton University Press (1957),
  (4.6.1).
* N. Ja. Vilenkin, A. U. Klimyk, *Representation of Lie Groups and Special Functions*, Vol. 1,
  Kluwer (1991), §6.1.4, (1).
* A. Wawrzyńczyk, *Group Representations and Special Functions*, D. Reidel (1984), (8.3.4).
-/

public section

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal Real ComplexConjugate Pointwise

namespace TauCeti.SU2

/-! ### The Euler-angle measure -/

/-- The Euler parameter box `eulerBox` is measurable. -/
@[measurability]
theorem measurableSet_eulerBox : MeasurableSet eulerBox := by
  rw [eulerBox_def]
  exact measurableSet_Ico.prod (measurableSet_Ioo.prod measurableSet_Ico)

/-- The normalized Euler-angle probability measure `(16π²)⁻¹ sin β dα dβ dγ` on `eulerBox`. -/
def eulerMeasure : Measure (ℝ × ℝ × ℝ) :=
  ENNReal.ofReal (16 * Real.pi ^ 2)⁻¹ •
    (volume.restrict eulerBox).withDensity fun p ↦ ENNReal.ofReal (Real.sin p.2.1)

/-- Unfolding lemma for `TauCeti.SU2.eulerMeasure`. -/
theorem eulerMeasure_def :
    eulerMeasure =
      ENNReal.ofReal (16 * Real.pi ^ 2)⁻¹ •
        (volume.restrict eulerBox).withDensity fun p ↦ ENNReal.ofReal (Real.sin p.2.1) :=
  (rfl)

/-- The integral of `sin β` over `eulerBox` equals `16π²`. -/
private theorem setLIntegral_sin_eulerBox :
    ∫⁻ p in eulerBox, ENNReal.ofReal (Real.sin p.2.1) = ENNReal.ofReal (16 * Real.pi ^ 2) := by
  rw [eulerBox_def, Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.volume_eq_prod,
    ← Measure.prod_restrict,
    lintegral_prod_symm' (fun p : ℝ × ℝ × ℝ ↦ ENNReal.ofReal (Real.sin p.2.1))
      (Measurable.ennreal_ofReal (Real.continuous_sin.measurable.comp measurable_snd.fst))]
  simp_rw [setLIntegral_const, Real.volume_Ico, sub_zero]
  have hsin_fst : Measurable (fun q : ℝ × ℝ ↦ ENNReal.ofReal (Real.sin q.1)) :=
    Measurable.ennreal_ofReal (Real.continuous_sin.measurable.comp measurable_fst)
  rw [lintegral_mul_const (ENNReal.ofReal (2 * Real.pi)) hsin_fst,
    lintegral_prod _ hsin_fst.aemeasurable]
  have hgamma (β : ℝ) :
      ∫⁻ _ in Ico (-(2 * Real.pi)) (2 * Real.pi), ENNReal.ofReal (Real.sin β) =
        ENNReal.ofReal (Real.sin β) * ENNReal.ofReal (4 * Real.pi) := by
    rw [setLIntegral_const, Real.volume_Ico]
    congr 2
    ring
  simp_rw [hgamma]
  rw [lintegral_mul_const _ (Measurable.ennreal_ofReal Real.continuous_sin.measurable)]
  have hsin : ∫⁻ β in Ioo 0 Real.pi, ENNReal.ofReal (Real.sin β) = ENNReal.ofReal 2 := by
    rw [← ofReal_integral_eq_lintegral_ofReal]
    · rw [setIntegral_congr_set Ioo_ae_eq_Ioc,
        ← intervalIntegral.integral_of_le Real.pi_pos.le, integral_sin]
      norm_num
    · exact (intervalIntegrable_iff_integrableOn_Ioo_of_le Real.pi_pos.le).mp
        (Real.continuous_sin.intervalIntegrable 0 Real.pi)
    · exact ae_restrict_of_forall_mem measurableSet_Ioo fun β hβ ↦
        (Real.sin_pos_of_pos_of_lt_pi hβ.1 hβ.2).le
  rw [hsin, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring

/-- The total mass of `eulerMeasure` is `1`. -/
theorem eulerMeasure_univ : eulerMeasure univ = 1 := by
  rw [eulerMeasure_def, smul_apply, smul_eq_mul, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ, setLIntegral_sin_eulerBox, ← ENNReal.ofReal_mul (by positivity),
    inv_mul_cancel₀ (by positivity), ENNReal.ofReal_one]

instance isProbabilityMeasure_eulerMeasure : IsProbabilityMeasure eulerMeasure :=
  ⟨eulerMeasure_univ⟩

/-! ### Identification with the Haar probability measure via `S³` -/

/-- The first-column homeomorphism `SU(2) ≃ₜ S³ ⊂ EuclideanSpace ℂ (Fin 2)`. -/
private def firstColHomeomorph : SU2 ≃ₜ Metric.sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 where
  toFun g := ⟨WithLp.toLp 2 ![((g : Matrix (Fin 2) (Fin 2) ℂ) 0 0),
      ((g : Matrix (Fin 2) (Fin 2) ℂ) 1 0)], by
    rw [Metric.mem_sphere, dist_zero_right]
    have hsq : ‖WithLp.toLp 2 ![((g : Matrix (Fin 2) (Fin 2) ℂ) 0 0),
        ((g : Matrix (Fin 2) (Fin 2) ℂ) 1 0)]‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      simpa [Fin.sum_univ_two, Complex.sq_norm] using normSq_apply_zero_zero_add_one_zero g
    nlinarith [norm_nonneg (WithLp.toLp 2 ![((g : Matrix (Fin 2) (Fin 2) ℂ) 0 0),
        ((g : Matrix (Fin 2) (Fin 2) ℂ) 1 0)])]⟩
  invFun u := ofPair ((u : EuclideanSpace ℂ (Fin 2)) 0) (-conj ((u : EuclideanSpace ℂ (Fin 2)) 1))
    (by
      have hu : ‖(u : EuclideanSpace ℂ (Fin 2))‖ ^ 2 = 1 := by
        have h := u.property
        simp only [Metric.mem_sphere, dist_zero_right] at h
        rw [h, one_pow]
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at hu
      simpa [Complex.normSq_neg, Complex.normSq_conj, Complex.sq_norm] using hu)
  left_inv g := by
    apply eq_of_zero_zero_eq_of_one_zero_eq <;> simp [coe_ofPair]
  right_inv u := by
    ext i
    fin_cases i <;> simp [coe_ofPair]
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    refine (PiLp.continuous_toLp 2 _).comp ?_
    refine continuous_pi fun i ↦ ?_
    fin_cases i
    · exact (continuous_apply_apply 0 0).comp continuous_subtypeVal
    · exact (continuous_apply_apply 1 0).comp continuous_subtypeVal
  continuous_invFun :=
    continuous_ofPair
      (h := fun u ↦ by
        have hu : ‖(u : EuclideanSpace ℂ (Fin 2))‖ ^ 2 = 1 := by
          have h := u.property
          simp only [Metric.mem_sphere, dist_zero_right] at h
          rw [h, one_pow]
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at hu
        simpa [Complex.normSq_neg, Complex.normSq_conj, Complex.sq_norm] using hu)
      ((continuous_apply 0).comp ((PiLp.continuous_ofLp 2 _).comp continuous_subtypeVal))
      (continuous_neg.comp (Complex.continuous_conj.comp
        ((continuous_apply 1).comp ((PiLp.continuous_ofLp 2 _).comp continuous_subtypeVal))))

private theorem firstColHomeomorph_mul (h g : SU2) :
    firstColHomeomorph (h * g) =
      (Submonoid.inclusion Matrix.specialUnitaryGroup_le_unitaryGroup h) •
        firstColHomeomorph g := by
  ext i
  rw [Matrix.UnitaryGroup.coe_smul_unitSphere]
  fin_cases i <;>
    simp [firstColHomeomorph, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private theorem isMulLeftInvariant_map_toSphere_firstColHomeomorph :
    (((volume : Measure (EuclideanSpace ℂ (Fin 2))).toSphere).map
      firstColHomeomorph.symm).IsMulLeftInvariant := by
  constructor
  intro h
  let u : Matrix.unitaryGroup (Fin 2) ℂ :=
    Submonoid.inclusion Matrix.specialUnitaryGroup_le_unitaryGroup h
  let fℂ := Matrix.UnitaryGroup.toLinearIsometryEquiv u
  let fℝ : EuclideanSpace ℂ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℂ (Fin 2) :=
    { toLinearEquiv := fℂ.toLinearEquiv.restrictScalars ℝ
      norm_map' := fℂ.norm_map }
  have hcomp :
      (fun g : SU2 ↦ h * g) ∘ firstColHomeomorph.symm =
        firstColHomeomorph.symm ∘ Subtype.map fℝ (fun x hx ↦ by simpa using hx) := by
    funext v
    apply firstColHomeomorph.injective
    simp only [Function.comp_apply, firstColHomeomorph.apply_symm_apply]
    have hmul := firstColHomeomorph_mul h (firstColHomeomorph.symm v)
    rw [firstColHomeomorph.apply_symm_apply] at hmul
    rw [hmul]
    ext k
    rw [Matrix.UnitaryGroup.coe_smul_unitSphere,
      ← Matrix.UnitaryGroup.toLinearIsometryEquiv_apply u (v : EuclideanSpace ℂ (Fin 2))]
    rfl
  have hmap_sphere :
      (volume : Measure (EuclideanSpace ℂ (Fin 2))).toSphere.map
        (Subtype.map fℝ fun x hx ↦ by simpa using hx) =
        (volume : Measure (EuclideanSpace ℂ (Fin 2))).toSphere := by
    rw [fℝ.map_toSphere, fℝ.measurePreserving.map_eq]
  rw [Measure.map_map (continuous_const_mul h).measurable
      firstColHomeomorph.symm.continuous.measurable,
    hcomp, ← Measure.map_map firstColHomeomorph.symm.continuous.measurable
      (fℝ.continuous.measurable.subtype_map _), hmap_sphere]

/-! ### Polar-coordinate helpers on `S³` -/

private def eulerSpherePt (β : ℝ) (a b : AddCircle (2 * Real.pi)) :
    Metric.sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 :=
  ⟨WithLp.toLp 2
    ![(Real.cos (β / 2) : ℂ) * ((AddCircle.toCircle a : Circle) : ℂ),
      (Real.sin (β / 2) : ℂ) * ((AddCircle.toCircle b : Circle) : ℂ)], by
    rw [Metric.mem_sphere, dist_zero_right]
    have hsq : ‖WithLp.toLp 2
        ![(Real.cos (β / 2) : ℂ) * ((AddCircle.toCircle a : Circle) : ℂ),
          (Real.sin (β / 2) : ℂ) * ((AddCircle.toCircle b : Circle) : ℂ)]‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [Real.cos_sq_add_sin_sq, -Complex.ofReal_cos, -Complex.ofReal_sin]
    nlinarith [norm_nonneg (WithLp.toLp 2
      ![(Real.cos (β / 2) : ℂ) * ((AddCircle.toCircle a : Circle) : ℂ),
        (Real.sin (β / 2) : ℂ) * ((AddCircle.toCircle b : Circle) : ℂ)])]⟩

private theorem continuous_eulerSpherePt :
    Continuous fun p : ℝ × AddCircle (2 * Real.pi) × AddCircle (2 * Real.pi) ↦
      eulerSpherePt p.1 p.2.1 p.2.2 := by
  refine Continuous.subtype_mk ?_ _
  refine (PiLp.continuous_toLp 2 _).comp ?_
  refine continuous_pi fun i ↦ ?_
  fin_cases i
  · exact (Complex.continuous_ofReal.comp
        (Real.continuous_cos.comp (continuous_fst.div_const 2))).mul
      (continuous_subtypeVal.comp (AddCircle.continuous_toCircle.comp
        (continuous_fst.comp continuous_snd)))
  · exact (Complex.continuous_ofReal.comp
        (Real.continuous_sin.comp (continuous_fst.div_const 2))).mul
      (continuous_subtypeVal.comp (AddCircle.continuous_toCircle.comp
        (continuous_snd.comp continuous_snd)))

private theorem eulerSpherePt_euler (α β γ : ℝ) :
    eulerSpherePt β (((α + γ) / 2 : ℝ) : AddCircle (2 * Real.pi))
        (((γ - α) / 2 + Real.pi : ℝ) : AddCircle (2 * Real.pi)) =
      firstColHomeomorph (euler α β γ) := by
  have hp : 2 * Real.pi ≠ 0 := by positivity
  have h1 : (eulerSpherePt β (((α + γ) / 2 : ℝ) : AddCircle (2 * Real.pi))
      (((γ - α) / 2 + Real.pi : ℝ) : AddCircle (2 * Real.pi)) :
        EuclideanSpace ℂ (Fin 2)) =
      WithLp.toLp 2
        ![(Real.cos (β / 2) : ℂ) *
            ((AddCircle.toCircle (((α + γ) / 2 : ℝ) : AddCircle (2 * Real.pi)) : Circle) : ℂ),
          (Real.sin (β / 2) : ℂ) *
            ((AddCircle.toCircle
              (((γ - α) / 2 + Real.pi : ℝ) : AddCircle (2 * Real.pi)) : Circle) : ℂ)] :=
    rfl
  have h2 : (firstColHomeomorph (euler α β γ) : EuclideanSpace ℂ (Fin 2)) =
      WithLp.toLp 2 ![((euler α β γ : Matrix (Fin 2) (Fin 2) ℂ) 0 0),
        ((euler α β γ : Matrix (Fin 2) (Fin 2) ℂ) 1 0)] :=
    rfl
  refine Subtype.ext (PiLp.ext fun i ↦ ?_)
  rw [h1, h2, coe_euler]
  match i with
  | 0 =>
    simp only [Fin.isValue, AddCircle.toCircle_apply_mk, div_self hp, one_mul, Circle.coe_exp,
      Matrix.cons_val_zero, Matrix.of_apply]
    congr 2
    push_cast
    ring
  | 1 =>
    simp only [Fin.isValue, AddCircle.toCircle_apply_mk, div_self hp, one_mul, Circle.coe_exp,
      Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.cons_val_fin_one, Matrix.of_apply]
    rw [Complex.ofReal_add, add_mul, Complex.exp_add, Complex.exp_pi_mul_I, mul_neg_one, mul_neg]
    congr 3
    push_cast
    ring

private theorem addCircle_euler_reduction
    {s : Set (Metric.sphere (0 : EuclideanSpace ℂ (Fin 2)) 1)} (hs : MeasurableSet s)
    (β : ℝ) :
    (∫⁻ θ₀ in Ioo (-Real.pi) Real.pi, ∫⁻ θ₁ in Ioo (-Real.pi) Real.pi,
      s.indicator 1 (eulerSpherePt β θ₀ θ₁)) =
      (2 : ℝ≥0∞)⁻¹ * ∫⁻ α in Ico 0 (2 * Real.pi),
        ∫⁻ γ in Ico (-(2 * Real.pi)) (2 * Real.pi),
          s.indicator 1 (firstColHomeomorph (euler α β γ)) := by
  have h_abs
      (G : AddCircle (2 * Real.pi) → AddCircle (2 * Real.pi) → ℝ≥0∞)
      (hG : Measurable (Function.uncurry G)) :
      (∫⁻ θ₀ in Ioo (-Real.pi) Real.pi, ∫⁻ θ₁ in Ioo (-Real.pi) Real.pi, G θ₀ θ₁) =
        (2 : ℝ≥0∞)⁻¹ * ∫⁻ α in Ico 0 (2 * Real.pi),
          ∫⁻ γ in Ico (-(2 * Real.pi)) (2 * Real.pi),
            G (((α + γ) / 2 : ℝ) : AddCircle (2 * Real.pi))
              (((γ - α) / 2 + Real.pi : ℝ) : AddCircle (2 * Real.pi)) := by
    have hp : (0 : ℝ) < 2 * Real.pi := by positivity
    have : Fact (0 < 2 * Real.pi) := ⟨hp⟩
    have hIoc_pi : Ioc (-Real.pi) Real.pi = Ioc (-Real.pi) (-Real.pi + 2 * Real.pi) := by
      congr 1; ring
    -- Step 1: fold integrals over `(-π, π)` into integrals over `AddCircle (2 * π)`.
    have hθ₁ (θ₀ : AddCircle (2 * Real.pi)) :
        (∫⁻ θ₁ in Ioo (-Real.pi) Real.pi, G θ₀ θ₁) = ∫⁻ b : AddCircle (2 * Real.pi), G θ₀ b := by
      rw [setLIntegral_congr Ioo_ae_eq_Ioc, hIoc_pi, AddCircle.lintegral_preimage]
    have hθ₀ :
        (∫⁻ θ₀ in Ioo (-Real.pi) Real.pi, ∫⁻ b : AddCircle (2 * Real.pi), G θ₀ b) =
          ∫⁻ a : AddCircle (2 * Real.pi), ∫⁻ b : AddCircle (2 * Real.pi), G a b := by
      rw [setLIntegral_congr Ioo_ae_eq_Ioc, hIoc_pi]
      exact AddCircle.lintegral_preimage (2 * Real.pi) (-Real.pi)
        (fun a ↦ ∫⁻ b : AddCircle (2 * Real.pi), G a b)
    have hL :
        (∫⁻ θ₀ in Ioo (-Real.pi) Real.pi, ∫⁻ θ₁ in Ioo (-Real.pi) Real.pi, G θ₀ θ₁) =
          ∫⁻ a : AddCircle (2 * Real.pi), ∫⁻ b : AddCircle (2 * Real.pi), G a b := by
      simp_rw [hθ₁]
      exact hθ₀
    -- Step 2: evaluate the `γ`-integral over `[-2π, 2π)` via `u = (α + γ) / 2`.
    have hH_meas : Measurable (fun p : ℝ × AddCircle (2 * Real.pi) ↦
        G p.2 (p.2 + ((-p.1 + Real.pi : ℝ) : AddCircle (2 * Real.pi)))) :=
      hG.comp (measurable_snd.prodMk
        (measurable_snd.add
          (AddCircle.measurable_mk'.comp (measurable_fst.neg.add_const Real.pi))))
    have hstep (α : ℝ) :
        (∫⁻ γ in Ico (-(2 * Real.pi)) (2 * Real.pi),
          G (((α + γ) / 2 : ℝ) : AddCircle (2 * Real.pi))
            (((γ - α) / 2 + Real.pi : ℝ) : AddCircle (2 * Real.pi))) =
          2 * ∫⁻ u : AddCircle (2 * Real.pi),
            G u (u + ((-α + Real.pi : ℝ) : AddCircle (2 * Real.pi))) := by
      let T : ℝ → ℝ := fun u ↦ (2 : ℝ) * u - α
      have hT_mp : Measure.map T volume = (2 : ℝ≥0∞)⁻¹ • volume := by
        have hsub : MeasurePreserving (fun y : ℝ ↦ y - α) volume volume :=
          measurePreserving_sub_right volume α
        have hsmul := Measure.map_addHaar_smul (E := ℝ) volume (r := (2 : ℝ)) two_ne_zero
        have hcoe : ENNReal.ofReal |((2 : ℝ) ^ Module.finrank ℝ ℝ)⁻¹| = (2 : ℝ≥0∞)⁻¹ := by
          rw [Module.finrank_self, pow_one, abs_inv, abs_of_pos zero_lt_two,
            ENNReal.ofReal_inv_of_pos zero_lt_two, ENNReal.ofReal_ofNat]
        rw [hcoe] at hsmul
        have hcomp : T = (fun y : ℝ ↦ y - α) ∘ (fun x : ℝ ↦ (2 : ℝ) • x) := by
          ext u; simp [T, smul_eq_mul]
        rw [hcomp, ← Measure.map_map hsub.measurable (measurable_const_smul (2 : ℝ)), hsmul,
          Measure.map_smul _ hsub.measurable.aemeasurable, hsub.map_eq]
      have hT_pre : T ⁻¹' Ico (-(2 * Real.pi)) (2 * Real.pi) =
          Ico (α / 2 - Real.pi) (α / 2 + Real.pi) := by
        ext u
        simp only [T, mem_preimage, mem_Ico]
        constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
      have h_meas : Measurable (fun γ : ℝ ↦
          G (((α + γ) / 2 : ℝ) : AddCircle (2 * Real.pi))
            (((γ - α) / 2 + Real.pi : ℝ) : AddCircle (2 * Real.pi))) :=
        hG.comp ((AddCircle.measurable_mk'.comp (by fun_prop)).prodMk
          (AddCircle.measurable_mk'.comp (by fun_prop)))
      have h_eq :
          ∫⁻ u in Ico (α / 2 - Real.pi) (α / 2 + Real.pi),
            G (u : AddCircle (2 * Real.pi))
              ((u : AddCircle (2 * Real.pi)) + ((-α + Real.pi : ℝ) : AddCircle (2 * Real.pi))) =
            (2 : ℝ≥0∞)⁻¹ * ∫⁻ γ in Ico (-(2 * Real.pi)) (2 * Real.pi),
              G (((α + γ) / 2 : ℝ) : AddCircle (2 * Real.pi))
                (((γ - α) / 2 + Real.pi : ℝ) : AddCircle (2 * Real.pi)) := by
        have hset :
            ∫⁻ u in Ico (α / 2 - Real.pi) (α / 2 + Real.pi),
              G (((α + T u) / 2 : ℝ) : AddCircle (2 * Real.pi))
                (((T u - α) / 2 + Real.pi : ℝ) : AddCircle (2 * Real.pi)) =
              ∫⁻ u, (Ico (-(2 * Real.pi)) (2 * Real.pi)).indicator
                (fun γ ↦ G (((α + γ) / 2 : ℝ) : AddCircle (2 * Real.pi))
                  (((γ - α) / 2 + Real.pi : ℝ) : AddCircle (2 * Real.pi))) (T u) := by
          rw [← lintegral_indicator measurableSet_Ico]
          congr 1; ext u
          rw [← hT_pre]
          simp only [Set.indicator, mem_preimage]
        have harg (u : ℝ) :
            G (u : AddCircle (2 * Real.pi))
              ((u : AddCircle (2 * Real.pi)) + ((-α + Real.pi : ℝ) : AddCircle (2 * Real.pi))) =
              G (((α + T u) / 2 : ℝ) : AddCircle (2 * Real.pi))
                (((T u - α) / 2 + Real.pi : ℝ) : AddCircle (2 * Real.pi)) := by
          congr 1
          · congr 1; simp [T]
          · rw [← AddCircle.coe_add]; congr 1; simp [T]; ring
        simp_rw [harg]
        rw [hset, ← lintegral_map' ((h_meas.indicator measurableSet_Ico).aemeasurable)
          (measurable_const_mul 2 |>.sub_const α).aemeasurable, hT_mp, lintegral_smul_measure,
          lintegral_indicator measurableSet_Ico, smul_eq_mul]
      have hIoc_u : Ioc (α / 2 - Real.pi) (α / 2 + Real.pi) =
          Ioc (α / 2 - Real.pi) (α / 2 - Real.pi + 2 * Real.pi) := by
        congr 1; ring
      have hcirc :
          ∫⁻ u in Ico (α / 2 - Real.pi) (α / 2 + Real.pi),
            G (u : AddCircle (2 * Real.pi))
              ((u : AddCircle (2 * Real.pi)) + ((-α + Real.pi : ℝ) : AddCircle (2 * Real.pi))) =
            ∫⁻ u : AddCircle (2 * Real.pi),
              G u (u + ((-α + Real.pi : ℝ) : AddCircle (2 * Real.pi))) := by
        rw [setLIntegral_congr Ico_ae_eq_Ioc, hIoc_u]
        exact AddCircle.lintegral_preimage (2 * Real.pi) (α / 2 - Real.pi)
          (fun u : AddCircle (2 * Real.pi) ↦
            G u (u + ((-α + Real.pi : ℝ) : AddCircle (2 * Real.pi))))
      rw [hcirc] at h_eq
      calc
        ∫⁻ γ in Ico (-(2 * Real.pi)) (2 * Real.pi),
            G (((α + γ) / 2 : ℝ) : AddCircle (2 * Real.pi))
              (((γ - α) / 2 + Real.pi : ℝ) : AddCircle (2 * Real.pi)) =
          2 * ((2 : ℝ≥0∞)⁻¹ * ∫⁻ γ in Ico (-(2 * Real.pi)) (2 * Real.pi),
            G (((α + γ) / 2 : ℝ) : AddCircle (2 * Real.pi))
              (((γ - α) / 2 + Real.pi : ℝ) : AddCircle (2 * Real.pi))) := by
          rw [← mul_assoc, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]
        _ = 2 * ∫⁻ u : AddCircle (2 * Real.pi),
            G u (u + ((-α + Real.pi : ℝ) : AddCircle (2 * Real.pi))) := by
          rw [h_eq]
    have hrhs :
        ∫⁻ α in Ico 0 (2 * Real.pi),
          ∫⁻ γ in Ico (-(2 * Real.pi)) (2 * Real.pi),
            G (((α + γ) / 2 : ℝ) : AddCircle (2 * Real.pi))
              (((γ - α) / 2 + Real.pi : ℝ) : AddCircle (2 * Real.pi)) =
          2 * ∫⁻ α in Ico 0 (2 * Real.pi), ∫⁻ u : AddCircle (2 * Real.pi),
            G u (u + ((-α + Real.pi : ℝ) : AddCircle (2 * Real.pi))) := by
      simp_rw [hstep]
      exact lintegral_const_mul 2 (Measurable.lintegral_prod_right' hH_meas)
    -- Step 3: shift the outer `α`-integral onto `AddCircle` and swap integrals by Tonelli.
    rw [hrhs, ← mul_assoc, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]
    calc
      (∫⁻ θ₀ in Ioo (-Real.pi) Real.pi, ∫⁻ θ₁ in Ioo (-Real.pi) Real.pi, G θ₀ θ₁) =
          ∫⁻ a : AddCircle (2 * Real.pi), ∫⁻ b : AddCircle (2 * Real.pi), G a b := hL
      _ = ∫⁻ u : AddCircle (2 * Real.pi), ∫⁻ α in Ico 0 (2 * Real.pi),
          G u (u + ((-α + Real.pi : ℝ) : AddCircle (2 * Real.pi))) := by
          refine lintegral_congr_ae (ae_of_all _ fun u ↦ ?_)
          rcases QuotientAddGroup.mk_surjective u with ⟨u₀, rfl⟩
          let S : ℝ → ℝ := fun α ↦ u₀ + Real.pi - α
          have hS_emb : MeasurableEmbedding S :=
            (Homeomorph.subLeft (u₀ + Real.pi)).measurableEmbedding
          have hS_mp : MeasurePreserving S volume volume :=
            volume.measurePreserving_sub_left (u₀ + Real.pi)
          have hS_pre : S ⁻¹' Ioc (u₀ - Real.pi) (u₀ - Real.pi + 2 * Real.pi) =
              Ico 0 (2 * Real.pi) := by
            ext α
            simp only [S, mem_preimage, mem_Ioc, mem_Ico]
            constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
          have hset :
              ∫⁻ α in Ico 0 (2 * Real.pi),
                G (u₀ : AddCircle (2 * Real.pi))
                  ((u₀ : AddCircle (2 * Real.pi)) +
                    ((-α + Real.pi : ℝ) : AddCircle (2 * Real.pi))) =
                ∫⁻ v in Ioc (u₀ - Real.pi) (u₀ - Real.pi + 2 * Real.pi),
                  G (u₀ : AddCircle (2 * Real.pi)) (v : AddCircle (2 * Real.pi)) := by
            have harg (α : ℝ) :
                G (u₀ : AddCircle (2 * Real.pi))
                  ((u₀ : AddCircle (2 * Real.pi)) +
                    ((-α + Real.pi : ℝ) : AddCircle (2 * Real.pi))) =
                  G (u₀ : AddCircle (2 * Real.pi)) (S α : AddCircle (2 * Real.pi)) := by
              congr 1
              rw [← AddCircle.coe_add]
              congr 1; simp [S]; ring
            simp_rw [harg]
            rw [← lintegral_indicator measurableSet_Ico, ← hS_pre]
            have h_ind (α : ℝ) :
                (S ⁻¹' Ioc (u₀ - Real.pi) (u₀ - Real.pi + 2 * Real.pi)).indicator
                  (fun x ↦ G (u₀ : AddCircle (2 * Real.pi)) (S x : AddCircle (2 * Real.pi))) α =
                  (Ioc (u₀ - Real.pi) (u₀ - Real.pi + 2 * Real.pi)).indicator
                    (fun v ↦ G (u₀ : AddCircle (2 * Real.pi)) (v : AddCircle (2 * Real.pi)))
                    (S α) :=
              rfl
            simp_rw [h_ind]
            rw [hS_mp.lintegral_comp_emb hS_emb, lintegral_indicator measurableSet_Ioc]
          dsimp only
          exact (hset.trans (AddCircle.lintegral_preimage (2 * Real.pi) (u₀ - Real.pi)
            (fun v ↦ G (u₀ : AddCircle (2 * Real.pi)) v))).symm
      _ = ∫⁻ α in Ico 0 (2 * Real.pi), ∫⁻ u : AddCircle (2 * Real.pi),
          G u (u + ((-α + Real.pi : ℝ) : AddCircle (2 * Real.pi))) :=
          (lintegral_lintegral_swap (f := fun α u ↦
            G u (u + ((-α + Real.pi : ℝ) : AddCircle (2 * Real.pi)))) hH_meas.aemeasurable).symm
  have h_cont : Continuous (fun p : AddCircle (2 * Real.pi) × AddCircle (2 * Real.pi) ↦
      eulerSpherePt β p.1 p.2) :=
    continuous_eulerSpherePt.comp (continuous_const.prodMk continuous_id)
  have hG : Measurable (Function.uncurry
      fun a b : AddCircle (2 * Real.pi) ↦ s.indicator 1 (eulerSpherePt β a b)) :=
    ((measurable_const (a := (1 : ℝ≥0∞))).indicator hs).comp h_cont.measurable
  simp_rw [← eulerSpherePt_euler]
  exact h_abs (fun a b ↦ s.indicator 1 (eulerSpherePt β a b)) hG

private def unitCone (s : Set (Metric.sphere (0 : EuclideanSpace ℂ (Fin 2)) 1)) :
    Set (EuclideanSpace ℂ (Fin 2)) :=
  Ioo (0 : ℝ) 1 • ((↑) '' s)

private theorem measurableSet_unitCone
    {s : Set (Metric.sphere (0 : EuclideanSpace ℂ (Fin 2)) 1)} (hs : MeasurableSet s) :
    MeasurableSet (unitCone s) := by
  let E := EuclideanSpace ℂ (Fin 2)
  have hcone_eq :
      unitCone s = (↑) '' ((homeomorphUnitSphereProd E).symm ''
        (s ×ˢ Iio (⟨1, one_pos⟩ : Ioi (0 : ℝ)))) := by
    ext x
    constructor
    · rintro ⟨r, hr, v, ⟨u, hu, rfl⟩, rfl⟩
      refine ⟨(homeomorphUnitSphereProd E).symm (u, ⟨r, hr.1⟩),
        ⟨(u, ⟨r, hr.1⟩), ⟨hu, hr.2⟩, rfl⟩, ?_⟩
      simp [homeomorphUnitSphereProd_symm_apply_coe]
    · rintro ⟨_, ⟨⟨u, ⟨r, hr0⟩⟩, ⟨hu, hr1⟩, rfl⟩, rfl⟩
      exact ⟨r, ⟨hr0, hr1⟩, (u : E), ⟨u, hu, rfl⟩,
        (homeomorphUnitSphereProd_symm_apply_coe E (u, ⟨r, hr0⟩)).symm⟩
  rw [hcone_eq, Set.image_image]
  have hemb : MeasurableEmbedding (fun p : Metric.sphere (0 : E) 1 × Ioi (0 : ℝ) ↦
      ((homeomorphUnitSphereProd E).symm p : E)) :=
    (MeasurableEmbedding.subtypeVal (measurableSet_singleton (0 : E)).compl).comp
      (homeomorphUnitSphereProd E).symm.measurableEmbedding
  exact hemb.measurableSet_image.mpr (hs.prod measurableSet_Iio)

private theorem lintegral_unitCone_eq_prod
    (s : Set (Metric.sphere (0 : EuclideanSpace ℂ (Fin 2)) 1)) :
    (∫⁻ x : EuclideanSpace ℂ (Fin 2), (unitCone s).indicator 1 x) =
      ∫⁻ z : ℂ × ℂ, (unitCone s).indicator 1 (WithLp.toLp 2 ![z.1, z.2]) := by
  let e : EuclideanSpace ℂ (Fin 2) ≃ₗᵢ[ℝ] WithLp 2 (ℂ × ℂ) :=
    { toFun := fun x ↦ WithLp.toLp 2 (x 0, x 1)
      invFun := fun w ↦ WithLp.toLp 2 ![w.ofLp.1, w.ofLp.2]
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun x ↦ by ext i; fin_cases i <;> rfl
      right_inv := fun _ ↦ rfl
      norm_map' := fun x ↦ by
        rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
          Fin.sum_univ_two, WithLp.prod_norm_sq_eq_of_L2]
        rfl }
  rw [← e.symm.measurePreserving.lintegral_comp_emb e.symm.toHomeomorph.measurableEmbedding,
    ← (WithLp.volume_preserving_toLp ℂ ℂ).lintegral_comp_emb
      (MeasurableEquiv.toLp 2 (ℂ × ℂ)).measurableEmbedding]
  rfl

private def coneKernel (s : Set (Metric.sphere (0 : EuclideanSpace ℂ (Fin 2)) 1))
    (r₀ : ℝ) (a : AddCircle (2 * Real.pi)) (r₁ : ℝ) (b : AddCircle (2 * Real.pi)) : ℝ≥0∞ :=
  ENNReal.ofReal r₀ * ENNReal.ofReal r₁ *
    (unitCone s).indicator 1 (WithLp.toLp 2
      ![(r₀ : ℂ) * ((AddCircle.toCircle a : Circle) : ℂ),
        (r₁ : ℂ) * ((AddCircle.toCircle b : Circle) : ℂ)])

private theorem measurable_coneKernel
    {s : Set (Metric.sphere (0 : EuclideanSpace ℂ (Fin 2)) 1)} (hs : MeasurableSet s) :
    Measurable fun p : (ℝ × AddCircle (2 * Real.pi)) × (ℝ × AddCircle (2 * Real.pi)) ↦
      coneKernel s p.1.1 p.1.2 p.2.1 p.2.2 := by
  have hcone := measurableSet_unitCone hs
  have hcirc : Measurable fun a : AddCircle (2 * Real.pi) ↦
      ((AddCircle.toCircle a : Circle) : ℂ) :=
    (continuous_subtypeVal.comp AddCircle.continuous_toCircle).measurable
  refine ((Measurable.ennreal_ofReal (measurable_fst.comp measurable_fst)).mul
    (Measurable.ennreal_ofReal (measurable_fst.comp measurable_snd))).mul ?_
  refine (measurable_one.indicator hcone).comp ((PiLp.continuous_toLp 2 _).measurable.comp ?_)
  refine Measurable.of_eval fun i ↦ ?_
  fin_cases i
  · exact (Complex.continuous_ofReal.measurable.comp (measurable_fst.comp measurable_fst)).mul
      (hcirc.comp (measurable_snd.comp measurable_fst))
  · exact (Complex.continuous_ofReal.measurable.comp (measurable_fst.comp measurable_snd)).mul
      (hcirc.comp (measurable_snd.comp measurable_snd))

private theorem measurable_coneKernel_real
    {s : Set (Metric.sphere (0 : EuclideanSpace ℂ (Fin 2)) 1)} (hs : MeasurableSet s) :
    Measurable fun q : (ℝ × ℝ) × (ℝ × ℝ) ↦
      coneKernel s q.1.1 q.1.2 q.2.1 q.2.2 :=
  (measurable_coneKernel hs).comp
    (((measurable_fst.comp measurable_fst).prodMk
        (AddCircle.measurable_mk'.comp (measurable_snd.comp measurable_fst))).prodMk
      ((measurable_fst.comp measurable_snd).prodMk
        (AddCircle.measurable_mk'.comp (measurable_snd.comp measurable_snd))))

private theorem lintegral_unitCone_polar
    {s : Set (Metric.sphere (0 : EuclideanSpace ℂ (Fin 2)) 1)} (hs : MeasurableSet s) :
    (∫⁻ x : EuclideanSpace ℂ (Fin 2), (unitCone s).indicator 1 x) =
      ∫⁻ θ₀ in Ioo (-Real.pi) Real.pi, ∫⁻ θ₁ in Ioo (-Real.pi) Real.pi,
        ∫⁻ r₀ in Ioi (0 : ℝ), ∫⁻ r₁ in Ioi (0 : ℝ), coneKernel s r₀ θ₀ r₁ θ₁ := by
  have hp : (0 : ℝ) < 2 * Real.pi := by positivity
  have hcone := measurableSet_unitCone hs
  have hK_real := measurable_coneKernel_real hs
  have hcirc : Measurable fun a : AddCircle (2 * Real.pi) ↦
      ((AddCircle.toCircle a : Circle) : ℂ) :=
    (continuous_subtypeVal.comp AddCircle.continuous_toCircle).measurable
  have hpol (p : ℝ × ℝ) : Complex.polarCoord.symm p =
      (p.1 : ℂ) * ((AddCircle.toCircle (p.2 : AddCircle (2 * Real.pi)) : Circle) : ℂ) := by
    rw [Complex.polarCoord_symm_apply, AddCircle.toCircle_apply_mk,
      div_self hp.ne', one_mul, Circle.coe_exp, Complex.exp_mul_I]
    simp
  -- Step 1: apply `Complex.polarCoord` to the second, then first complex coordinate.
  rw [lintegral_unitCone_eq_prod, Measure.volume_eq_prod, lintegral_prod]
  swap
  · exact ((measurable_one.indicator hcone).comp ((PiLp.continuous_toLp 2 _).measurable.comp
      (Measurable.of_eval fun i ↦
        by fin_cases i <;> [exact measurable_fst; exact measurable_snd]))).aemeasurable
  have hz₁ (z₀ : ℂ) :
      (∫⁻ z₁ : ℂ, (unitCone s).indicator 1 (WithLp.toLp 2 ![z₀, z₁])) =
        ∫⁻ p₁ in Complex.polarCoord.target,
          ENNReal.ofReal p₁.1 *
            (unitCone s).indicator 1 (WithLp.toLp 2
              ![z₀, (p₁.1 : ℂ) *
                ((AddCircle.toCircle (p₁.2 : AddCircle (2 * Real.pi)) : Circle) : ℂ)]) := by
    rw [← Complex.lintegral_comp_polarCoord_symm]
    refine setLIntegral_congr_fun Complex.polarCoord.open_target.measurableSet fun p₁ _ ↦ ?_
    simp [smul_eq_mul, hpol]
  simp_rw [hz₁]
  have hz₀ :
      (∫⁻ z₀ : ℂ, ∫⁻ p₁ in Complex.polarCoord.target,
        ENNReal.ofReal p₁.1 *
          (unitCone s).indicator 1 (WithLp.toLp 2
            ![z₀, (p₁.1 : ℂ) *
              ((AddCircle.toCircle (p₁.2 : AddCircle (2 * Real.pi)) : Circle) : ℂ)])) =
        ∫⁻ p₀ in Complex.polarCoord.target, ∫⁻ p₁ in Complex.polarCoord.target,
          coneKernel s p₀.1 p₀.2 p₁.1 p₁.2 := by
    rw [← Complex.lintegral_comp_polarCoord_symm]
    refine setLIntegral_congr_fun Complex.polarCoord.open_target.measurableSet fun p₀ _ ↦ ?_
    simp only [smul_eq_mul, hpol]
    rw [← lintegral_const_mul]
    · refine setLIntegral_congr_fun Complex.polarCoord.open_target.measurableSet fun p₁ _ ↦ ?_
      simp only [coneKernel]
      ring
    · refine (Measurable.ennreal_ofReal measurable_fst).mul ?_
      refine (measurable_one.indicator hcone).comp ((PiLp.continuous_toLp 2 _).measurable.comp ?_)
      refine Measurable.of_eval fun i ↦ ?_
      fin_cases i
      · exact measurable_const
      · exact (Complex.continuous_ofReal.measurable.comp measurable_fst).mul
          (hcirc.comp (AddCircle.measurable_mk'.comp measurable_snd))
  rw [hz₀]
  -- Step 2: swap radial and angular variables by Tonelli to place `(θ₀, θ₁)` outermost.
  have hstep1 (p₀ : ℝ × ℝ) :
      (∫⁻ p₁ in Complex.polarCoord.target, coneKernel s p₀.1 p₀.2 p₁.1 p₁.2) =
        ∫⁻ r₁ in Ioi (0 : ℝ), ∫⁻ θ₁ in Ioo (-Real.pi) Real.pi,
          coneKernel s p₀.1 p₀.2 r₁ θ₁ := by
    rw [Complex.polarCoord_target, Measure.volume_eq_prod, ← Measure.prod_restrict, lintegral_prod]
    exact (hK_real.comp (measurable_const.prodMk measurable_id)).aemeasurable
  simp_rw [hstep1]
  have hinner_meas : Measurable fun x : (ℝ × ℝ) × ℝ ↦
      ∫⁻ θ₁ in Ioo (-Real.pi) Real.pi, coneKernel s x.1.1 x.1.2 x.2 θ₁ :=
    Measurable.lintegral_prod_right'
      (hK_real.comp ((measurable_fst.fst.fst.prodMk measurable_fst.fst.snd).prodMk
        (measurable_fst.snd.prodMk measurable_snd)))
  have houter_meas : Measurable fun q : ℝ × ℝ ↦
      ∫⁻ r₁ in Ioi (0 : ℝ), ∫⁻ θ₁ in Ioo (-Real.pi) Real.pi, coneKernel s q.1 q.2 r₁ θ₁ :=
    Measurable.lintegral_prod_right' hinner_meas
  rw [Complex.polarCoord_target, Measure.volume_eq_prod, ← Measure.prod_restrict,
    lintegral_prod _ houter_meas.aemeasurable, lintegral_lintegral_swap houter_meas.aemeasurable]
  refine setLIntegral_congr_fun measurableSet_Ioo fun θ₀ _ ↦ ?_
  have hswap1 (r₀ : ℝ) :
      (∫⁻ r₁ in Ioi (0 : ℝ), ∫⁻ θ₁ in Ioo (-Real.pi) Real.pi, coneKernel s r₀ θ₀ r₁ θ₁) =
        ∫⁻ θ₁ in Ioo (-Real.pi) Real.pi, ∫⁻ r₁ in Ioi (0 : ℝ), coneKernel s r₀ θ₀ r₁ θ₁ :=
    lintegral_lintegral_swap
      ((hK_real.comp
        ((measurable_const.prodMk measurable_const).prodMk measurable_id)).aemeasurable)
  simp_rw [hswap1]
  refine lintegral_lintegral_swap ?_
  have hm : Measurable fun p : ℝ × ℝ ↦ ∫⁻ r₁ in Ioi (0 : ℝ), coneKernel s p.1 θ₀ r₁ p.2 :=
    Measurable.lintegral_prod_right' (hK_real.comp
      ((measurable_fst.fst.prodMk measurable_const).prodMk
        (measurable_snd.prodMk measurable_fst.snd)))
  exact hm.aemeasurable

private lemma mem_unitCone_polar_iff
    {s : Set (Metric.sphere (0 : EuclideanSpace ℂ (Fin 2)) 1)}
    (a b : AddCircle (2 * Real.pi)) {r ψ : ℝ} (hr : 0 < r) :
    WithLp.toLp 2
        ![(r * Real.cos ψ : ℂ) * ((AddCircle.toCircle a : Circle) : ℂ),
          (r * Real.sin ψ : ℂ) * ((AddCircle.toCircle b : Circle) : ℂ)] ∈ unitCone s ↔
      r ∈ Ioo (0 : ℝ) 1 ∧ eulerSpherePt (2 * ψ) a b ∈ s := by
  have hsmul :
      WithLp.toLp 2
        ![(r * Real.cos ψ : ℂ) * ((AddCircle.toCircle a : Circle) : ℂ),
          (r * Real.sin ψ : ℂ) * ((AddCircle.toCircle b : Circle) : ℂ)] =
        r • (eulerSpherePt (2 * ψ) a b : EuclideanSpace ℂ (Fin 2)) := by
    refine PiLp.ext fun i ↦ ?_
    rw [PiLp.smul_apply]
    have hψ2 : (2 * ψ) / 2 = ψ := by ring
    fin_cases i <;>
      simp [eulerSpherePt, Complex.real_smul, mul_assoc, hψ2]
  rw [hsmul]
  constructor
  · rintro ⟨r', hr', w, ⟨u, hu, rfl⟩, heq⟩
    have hnorm : r = r' := by
      have h := congrArg norm heq
      simpa [norm_smul, Real.norm_of_nonneg hr.le, Real.norm_of_nonneg hr'.1.le,
        mem_sphere_zero_iff_norm.mp (eulerSpherePt (2 * ψ) a b).property,
        mem_sphere_zero_iff_norm.mp u.property] using h.symm
    subst hnorm
    refine ⟨hr', ?_⟩
    have hsub : (eulerSpherePt (2 * ψ) a b : EuclideanSpace ℂ (Fin 2)) =
        (u : EuclideanSpace ℂ (Fin 2)) :=
      smul_right_injective (EuclideanSpace ℂ (Fin 2)) hr.ne' heq.symm
    exact Subtype.ext hsub ▸ hu
  · rintro ⟨hr1, hs_mem⟩
    exact ⟨r, hr1, (eulerSpherePt (2 * ψ) a b : EuclideanSpace ℂ (Fin 2)),
      ⟨eulerSpherePt (2 * ψ) a b, hs_mem, rfl⟩, rfl⟩

private theorem radial_unitCone_polar_rew
    {s : Set (Metric.sphere (0 : EuclideanSpace ℂ (Fin 2)) 1)}
    (a b : AddCircle (2 * Real.pi)) :
    ∫⁻ u in polarCoord.target,
      ENNReal.ofReal u.1 *
        (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)).indicator (fun q ↦ coneKernel s q.1 a q.2 b)
          (polarCoord.symm u) =
      ∫⁻ u in Ioi (0 : ℝ) ×ˢ Ioo 0 (Real.pi / 2),
        ENNReal.ofReal (u.1 ^ 3) * ENNReal.ofReal (Real.cos u.2 * Real.sin u.2) *
          (Ioo (0 : ℝ) 1).indicator 1 u.1 * s.indicator 1 (eulerSpherePt (2 * u.2) a b) := by
  -- A point `polarCoord.symm (r, ψ)` with `r > 0` lies in the first quadrant iff `ψ ∈ (0, π / 2)`.
  have hq_iff {r ψ : ℝ} (hr : 0 < r) (hψ : ψ ∈ Ioo (-Real.pi) Real.pi) :
      polarCoord.symm (r, ψ) ∈ Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ) ↔ ψ ∈ Ioo 0 (Real.pi / 2) := by
    simp only [polarCoord_symm_apply, mem_prod, mem_Ioi, mem_Ioo, mul_pos_iff_of_pos_left hr]
    constructor
    · rintro ⟨hcos, hsin⟩
      have hψ_pos : 0 < ψ := by
        by_contra hle
        push Not at hle
        rcases eq_or_lt_of_le hle with rfl | hlt
        · simp at hsin
        · exact absurd (Real.sin_neg_of_neg_of_neg_pi_lt hlt hψ.1) (not_lt.mpr hsin.le)
      refine ⟨hψ_pos, ?_⟩
      by_contra hge
      push Not at hge
      have hle0 : Real.cos ψ ≤ 0 :=
        Real.cos_nonpos_of_pi_div_two_le_of_le hge (by linarith [Real.pi_pos, hψ.2])
      exact absurd hcos (not_lt.mpr hle0)
    · rintro ⟨h1, h2⟩
      exact ⟨Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, h1], h2⟩,
        Real.sin_pos_of_pos_of_lt_pi h1 (by linarith [Real.pi_pos, h2])⟩
  have h_tgt : polarCoord.target = Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi := rfl
  rw [h_tgt, ← lintegral_indicator (measurableSet_Ioi.prod measurableSet_Ioo),
    ← lintegral_indicator (measurableSet_Ioi.prod measurableSet_Ioo)]
  congr 1; ext ⟨r, ψ⟩
  by_cases hmem : (r, ψ) ∈ Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi
  · have hr : 0 < r := hmem.1
    rw [indicator_of_mem hmem]
    by_cases hq : ψ ∈ Ioo 0 (Real.pi / 2)
    · have hmem2 : (r, ψ) ∈ Ioi (0 : ℝ) ×ˢ Ioo 0 (Real.pi / 2) := ⟨hr, hq⟩
      rw [indicator_of_mem hmem2, indicator_of_mem ((hq_iff hr hmem.2).mpr hq)]
      simp only [coneKernel, polarCoord_symm_apply]
      have hcast : WithLp.toLp 2
          ![((r * Real.cos ψ : ℝ) : ℂ) * ((AddCircle.toCircle a : Circle) : ℂ),
            ((r * Real.sin ψ : ℝ) : ℂ) * ((AddCircle.toCircle b : Circle) : ℂ)] =
          WithLp.toLp 2
            ![(r * Real.cos ψ : ℂ) * ((AddCircle.toCircle a : Circle) : ℂ),
              (r * Real.sin ψ : ℂ) * ((AddCircle.toCircle b : Circle) : ℂ)] := by
        push_cast; rfl
      by_cases hcone : WithLp.toLp 2
          ![(r * Real.cos ψ : ℂ) * ((AddCircle.toCircle a : Circle) : ℂ),
            (r * Real.sin ψ : ℂ) * ((AddCircle.toCircle b : Circle) : ℂ)] ∈ unitCone s
      · have hpair := (mem_unitCone_polar_iff a b hr).mp hcone
        rw [hcast, indicator_of_mem hcone, indicator_of_mem hpair.1, indicator_of_mem hpair.2]
        have hcos : 0 < Real.cos ψ :=
          Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hq.1], hq.2⟩
        simp only [Pi.one_apply, mul_one]
        rw [← mul_assoc, ← ENNReal.ofReal_mul hr.le,
          ← ENNReal.ofReal_mul (mul_nonneg hr.le (mul_nonneg hr.le hcos.le)),
          ← ENNReal.ofReal_mul (pow_nonneg hr.le 3)]
        congr 1; ring
      · have hnot : ¬(r ∈ Ioo (0 : ℝ) 1 ∧ eulerSpherePt (2 * ψ) a b ∈ s) :=
          fun h ↦ hcone ((mem_unitCone_polar_iff a b hr).mpr h)
        rw [hcast, indicator_of_notMem hcone, mul_zero]
        rcases not_and_or.mp hnot with hr1 | hs1
        · simp [indicator_of_notMem hr1]
        · simp [indicator_of_notMem hs1]
    · have hmem2 : (r, ψ) ∉ Ioi (0 : ℝ) ×ˢ Ioo 0 (Real.pi / 2) := fun h ↦ hq h.2
      rw [indicator_of_notMem hmem2,
        indicator_of_notMem (mt (hq_iff hr hmem.2).mp hq), mul_zero]
  · have hmem2 : (r, ψ) ∉ Ioi (0 : ℝ) ×ˢ Ioo 0 (Real.pi / 2) := fun h ↦
      hmem ⟨h.1, by linarith [Real.pi_pos, h.2.1], by linarith [Real.pi_pos, h.2.2]⟩
    rw [indicator_of_notMem hmem, indicator_of_notMem hmem2]

private theorem radial_unitCone_quadrant_split
    {s : Set (Metric.sphere (0 : EuclideanSpace ℂ (Fin 2)) 1)} (hs : MeasurableSet s)
    (a b : AddCircle (2 * Real.pi)) :
    (4 : ℝ≥0∞) * ∫⁻ u in Ioi (0 : ℝ) ×ˢ Ioo 0 (Real.pi / 2),
        ENNReal.ofReal (u.1 ^ 3) * ENNReal.ofReal (Real.cos u.2 * Real.sin u.2) *
          (Ioo (0 : ℝ) 1).indicator 1 u.1 * s.indicator 1 (eulerSpherePt (2 * u.2) a b) =
      ∫⁻ ψ in Ioo 0 (Real.pi / 2),
        ENNReal.ofReal (Real.cos ψ * Real.sin ψ) * s.indicator 1 (eulerSpherePt (2 * ψ) a b) := by
  -- Abstract `f ψ = s.indicator 1 (eulerSpherePt (2 * ψ) a b)` and separate `(r, ψ)` by Tonelli.
  have h_abs (f : ℝ → ℝ≥0∞) (hf : Measurable f) :
      (4 : ℝ≥0∞) * ∫⁻ u in Ioi (0 : ℝ) ×ˢ Ioo 0 (Real.pi / 2),
          ENNReal.ofReal (u.1 ^ 3) * ENNReal.ofReal (Real.cos u.2 * Real.sin u.2) *
            (Ioo (0 : ℝ) 1).indicator 1 u.1 * f u.2 =
        ∫⁻ ψ in Ioo 0 (Real.pi / 2),
          ENNReal.ofReal (Real.cos ψ * Real.sin ψ) * f ψ := by
    have hprod_meas : Measurable (fun u : ℝ × ℝ ↦
        ENNReal.ofReal (u.1 ^ 3) * ENNReal.ofReal (Real.cos u.2 * Real.sin u.2) *
          (Ioo (0 : ℝ) 1).indicator 1 u.1 * f u.2) :=
      (((Measurable.ennreal_ofReal (measurable_fst.pow_const 3)).mul
        (Measurable.ennreal_ofReal ((Real.continuous_cos.measurable.comp measurable_snd).mul
          (Real.continuous_sin.measurable.comp measurable_snd)))).mul
        ((measurable_one.indicator measurableSet_Ioo).comp measurable_fst)).mul
        (hf.comp measurable_snd)
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict, lintegral_prod _ hprod_meas.aemeasurable]
    have hsplit_inner (r : ℝ) :
        (∫⁻ ψ in Ioo 0 (Real.pi / 2),
          ENNReal.ofReal (r ^ 3) * ENNReal.ofReal (Real.cos ψ * Real.sin ψ) *
            (Ioo (0 : ℝ) 1).indicator 1 r * f ψ) =
          (ENNReal.ofReal (r ^ 3) * (Ioo (0 : ℝ) 1).indicator 1 r) *
            ∫⁻ ψ in Ioo 0 (Real.pi / 2), ENNReal.ofReal (Real.cos ψ * Real.sin ψ) * f ψ := by
      have h_mul (ψ : ℝ) :
          ENNReal.ofReal (r ^ 3) * ENNReal.ofReal (Real.cos ψ * Real.sin ψ) *
            (Ioo (0 : ℝ) 1).indicator 1 r * f ψ =
            (ENNReal.ofReal (r ^ 3) * (Ioo (0 : ℝ) 1).indicator 1 r) *
              (ENNReal.ofReal (Real.cos ψ * Real.sin ψ) * f ψ) := by
        ring
      simp_rw [h_mul]
      have hψ_meas : Measurable (fun ψ : ℝ ↦ ENNReal.ofReal (Real.cos ψ * Real.sin ψ) * f ψ) :=
        (Measurable.ennreal_ofReal
          (Real.continuous_cos.measurable.mul Real.continuous_sin.measurable)).mul hf
      exact lintegral_const_mul _ hψ_meas
    simp_rw [hsplit_inner]
    have hr_meas :
        Measurable (fun r : ℝ ↦ ENNReal.ofReal (r ^ 3) * (Ioo (0 : ℝ) 1).indicator 1 r) :=
      (Measurable.ennreal_ofReal (measurable_id.pow_const 3)).mul
        (measurable_one.indicator measurableSet_Ioo)
    rw [lintegral_mul_const _ hr_meas]
    have hr3 :
        (∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ 3) * (Ioo (0 : ℝ) 1).indicator 1 r) =
          ENNReal.ofReal (1 / 4) := by
      have h_ind (r : ℝ) :
          ENNReal.ofReal (r ^ 3) * (Ioo (0 : ℝ) 1).indicator 1 r =
            (Ioo (0 : ℝ) 1).indicator (fun r ↦ ENNReal.ofReal (r ^ 3)) r := by
        by_cases hr : r ∈ Ioo (0 : ℝ) 1 <;> simp [hr]
      simp_rw [h_ind]
      have hinter : Ioo (0 : ℝ) 1 ∩ Ioi (0 : ℝ) = Ioo 0 1 := inter_eq_left.mpr fun _ h ↦ h.1
      rw [setLIntegral_indicator measurableSet_Ioo, hinter, ← ofReal_integral_eq_lintegral_ofReal]
      · rw [setIntegral_congr_set Ioo_ae_eq_Ioc,
          ← intervalIntegral.integral_of_le zero_le_one, integral_pow]
        norm_num
      · exact (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp
          ((continuous_pow 3).intervalIntegrable 0 1)
      · exact ae_restrict_of_forall_mem measurableSet_Ioo fun r hr ↦ pow_nonneg hr.1.le 3
    have h4_eq : (4 : ℝ≥0∞) = ENNReal.ofReal 4 := by norm_num
    have h4r : (4 : ℝ≥0∞) * ENNReal.ofReal (1 / 4) = 1 := by
      rw [h4_eq, ← ENNReal.ofReal_mul (by norm_num)]
      norm_num
    rw [hr3, ← mul_assoc, h4r, one_mul]
  have hcont : Continuous (fun ψ : ℝ ↦ eulerSpherePt (2 * ψ) a b) :=
    continuous_eulerSpherePt.comp
      ((continuous_const_mul 2).prodMk (continuous_const : Continuous fun _ : ℝ ↦ (a, b)))
  have hf : Measurable (fun ψ : ℝ ↦ s.indicator 1 (eulerSpherePt (2 * ψ) a b)) :=
    ((measurable_const (a := (1 : ℝ≥0∞))).indicator hs).comp hcont.measurable
  exact h_abs (fun ψ ↦ s.indicator 1 (eulerSpherePt (2 * ψ) a b)) hf

private theorem radial_unitCone_integral
    {s : Set (Metric.sphere (0 : EuclideanSpace ℂ (Fin 2)) 1)} (hs : MeasurableSet s)
    (a b : AddCircle (2 * Real.pi)) :
    (4 : ℝ≥0∞) * ∫⁻ r₀ in Ioi (0 : ℝ), ∫⁻ r₁ in Ioi (0 : ℝ), coneKernel s r₀ a r₁ b =
      (4 : ℝ≥0∞)⁻¹ * ∫⁻ β in Ioo 0 Real.pi, ENNReal.ofReal (Real.sin β) *
        s.indicator 1 (eulerSpherePt β a b) := by
  -- Step 1: apply `polarCoord` on `(0, ∞)²`, isolate `(0, ∞) × (0, π / 2)`, and integrate `r³`.
  have hK_ab : Measurable (fun q : ℝ × ℝ ↦ coneKernel s q.1 a q.2 b) :=
    (measurable_coneKernel hs).comp ((measurable_fst.prodMk measurable_const).prodMk
      (measurable_snd.prodMk measurable_const))
  have hIoi :
      ∫⁻ r₀ in Ioi (0 : ℝ), ∫⁻ r₁ in Ioi (0 : ℝ), coneKernel s r₀ a r₁ b =
        ∫⁻ q : ℝ × ℝ,
          (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)).indicator (fun q ↦ coneKernel s q.1 a q.2 b) q := by
    symm
    rw [lintegral_indicator (measurableSet_Ioi.prod measurableSet_Ioi),
      Measure.volume_eq_prod, ← Measure.prod_restrict, lintegral_prod _ hK_ab.aemeasurable]
  rw [hIoi, ← lintegral_comp_polarCoord_symm]
  simp_rw [smul_eq_mul]
  rw [radial_unitCone_polar_rew a b, radial_unitCone_quadrant_split hs a b]
  -- Step 2: substitute `β = 2ψ` and use `cos (β / 2) * sin (β / 2) = 2⁻¹ * sin β`.
  have h_abs (g : ℝ → ℝ≥0∞) (hg : Measurable g) :
      ∫⁻ ψ in Ioo 0 (Real.pi / 2), ENNReal.ofReal (Real.cos ψ * Real.sin ψ) * g (2 * ψ) =
        (4 : ℝ≥0∞)⁻¹ * ∫⁻ β in Ioo 0 Real.pi, ENNReal.ofReal (Real.sin β) * g β := by
    have hsmul := Measure.map_addHaar_smul (E := ℝ) volume (r := (2 : ℝ)) two_ne_zero
    simp only [Module.finrank_self, pow_one] at hsmul
    rw [abs_of_pos (inv_pos.mpr (zero_lt_two : (0 : ℝ) < 2)),
      ENNReal.ofReal_inv_of_pos (zero_lt_two : (0 : ℝ) < 2), ENNReal.ofReal_ofNat] at hsmul
    have hpre_beta : (fun ψ : ℝ ↦ (2 : ℝ) • ψ) ⁻¹' Ioo 0 Real.pi = Ioo 0 (Real.pi / 2) := by
      ext ψ
      simp only [mem_preimage, mem_Ioo, smul_eq_mul]
      constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
    have h_trig (β : ℝ) :
        ENNReal.ofReal (Real.cos (β / 2) * Real.sin (β / 2)) =
          (2 : ℝ≥0∞)⁻¹ * ENNReal.ofReal (Real.sin β) := by
      have h : Real.cos (β / 2) * Real.sin (β / 2) = 2⁻¹ * Real.sin β := by
        have h2 : 2 * (β / 2) = β := by ring
        have hsin2 := Real.sin_two_mul (β / 2)
        rw [h2] at hsin2
        linarith
      rw [h, ENNReal.ofReal_mul (by norm_num),
        ENNReal.ofReal_inv_of_pos (zero_lt_two : (0 : ℝ) < 2), ENNReal.ofReal_ofNat]
    have h_beta_meas : Measurable (fun β : ℝ ↦
        ENNReal.ofReal (Real.cos (β / 2) * Real.sin (β / 2)) * g β) :=
      (Measurable.ennreal_ofReal
        ((Real.continuous_cos.measurable.comp (measurable_id.div_const 2)).mul
          (Real.continuous_sin.measurable.comp (measurable_id.div_const 2)))).mul hg
    have h_eq_2 :
        ∫⁻ ψ in Ioo 0 (Real.pi / 2),
          ENNReal.ofReal (Real.cos ψ * Real.sin ψ) * g (2 * ψ) =
          (2 : ℝ≥0∞)⁻¹ * ∫⁻ β in Ioo 0 Real.pi,
            ENNReal.ofReal (Real.cos (β / 2) * Real.sin (β / 2)) * g β := by
      have harg (ψ : ℝ) :
          ENNReal.ofReal (Real.cos ψ * Real.sin ψ) * g (2 * ψ) =
            (fun β : ℝ ↦ ENNReal.ofReal (Real.cos (β / 2) * Real.sin (β / 2)) * g β)
              ((2 : ℝ) • ψ) := by
        simp [smul_eq_mul]
      simp_rw [harg]
      rw [← lintegral_indicator measurableSet_Ioo, ← hpre_beta]
      have h_ind (ψ : ℝ) :
          ((fun ψ : ℝ ↦ (2 : ℝ) • ψ) ⁻¹' Ioo 0 Real.pi).indicator
            (fun x ↦ (fun β : ℝ ↦ ENNReal.ofReal (Real.cos (β / 2) * Real.sin (β / 2)) * g β)
              ((2 : ℝ) • x)) ψ =
            (Ioo 0 Real.pi).indicator (fun β : ℝ ↦
              ENNReal.ofReal (Real.cos (β / 2) * Real.sin (β / 2)) * g β) ((2 : ℝ) • ψ) := rfl
      simp_rw [h_ind]
      rw [← lintegral_map' (h_beta_meas.indicator measurableSet_Ioo).aemeasurable
        (measurable_const_smul (2 : ℝ)).aemeasurable, hsmul, lintegral_smul_measure,
        lintegral_indicator measurableSet_Ioo, smul_eq_mul]
    rw [h_eq_2]
    simp_rw [h_trig]
    have hmul_assoc (β : ℝ) :
        (2 : ℝ≥0∞)⁻¹ * ENNReal.ofReal (Real.sin β) * g β =
          (2 : ℝ≥0∞)⁻¹ * (ENNReal.ofReal (Real.sin β) * g β) :=
      mul_assoc _ _ _
    simp_rw [hmul_assoc]
    have hsin_g : Measurable (fun β : ℝ ↦ ENNReal.ofReal (Real.sin β) * g β) :=
      (Measurable.ennreal_ofReal Real.continuous_sin.measurable).mul hg
    have h4inv : (2 : ℝ≥0∞)⁻¹ * (2 : ℝ≥0∞)⁻¹ = (4 : ℝ≥0∞)⁻¹ := by
      rw [← ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num))]
      norm_num
    rw [lintegral_const_mul (2 : ℝ≥0∞)⁻¹ hsin_g, ← mul_assoc, h4inv]
  have hcont : Continuous (fun β : ℝ ↦ eulerSpherePt β a b) :=
    continuous_eulerSpherePt.comp
      ((continuous_id' : Continuous fun β : ℝ ↦ β).prodMk
        (continuous_const : Continuous fun _ : ℝ ↦ (a, b)))
  have hg : Measurable (fun β : ℝ ↦ s.indicator 1 (eulerSpherePt β a b)) :=
    ((measurable_const (a := (1 : ℝ≥0∞))).indicator hs).comp hcont.measurable
  exact h_abs (fun β ↦ s.indicator 1 (eulerSpherePt β a b)) hg

private lemma lintegral_eulerBox_swap
    {s : Set (Metric.sphere (0 : EuclideanSpace ℂ (Fin 2)) 1)} (hs : MeasurableSet s) :
    (∫⁻ β in Ioo 0 Real.pi, ENNReal.ofReal (Real.sin β) *
        ∫⁻ α in Ico 0 (2 * Real.pi), ∫⁻ γ in Ico (-(2 * Real.pi)) (2 * Real.pi),
          s.indicator 1 (firstColHomeomorph (euler α β γ))) =
      ∫⁻ p in eulerBox, ENNReal.ofReal (Real.sin p.2.1) *
        s.indicator 1 (firstColHomeomorph (euler p.1 p.2.1 p.2.2)) := by
  have h_abs (f : ℝ × ℝ × ℝ → ℝ≥0∞) (hf : Measurable f) :
      (∫⁻ β in Ioo 0 Real.pi, ENNReal.ofReal (Real.sin β) *
          ∫⁻ α in Ico 0 (2 * Real.pi), ∫⁻ γ in Ico (-(2 * Real.pi)) (2 * Real.pi),
            f (α, β, γ)) =
        ∫⁻ p in eulerBox, ENNReal.ofReal (Real.sin p.2.1) * f p := by
    have hW : Measurable (fun p : ℝ × ℝ × ℝ ↦ ENNReal.ofReal (Real.sin p.2.1) * f p) :=
      (Measurable.ennreal_ofReal (Real.continuous_sin.measurable.comp measurable_snd.fst)).mul hf
    rw [eulerBox_def, Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.volume_eq_prod,
      ← Measure.prod_restrict, lintegral_prod _ hW.aemeasurable]
    have h_inner (α : ℝ) :
        ∫⁻ y : ℝ × ℝ, ENNReal.ofReal (Real.sin y.1) * f (α, y)
            ∂(volume.restrict (Ioo 0 Real.pi)).prod
              (volume.restrict (Ico (-(2 * Real.pi)) (2 * Real.pi))) =
          ∫⁻ β in Ioo 0 Real.pi, ∫⁻ γ in Ico (-(2 * Real.pi)) (2 * Real.pi),
            ENNReal.ofReal (Real.sin β) * f (α, (β, γ)) :=
      lintegral_prod (fun y : ℝ × ℝ ↦ ENNReal.ofReal (Real.sin y.1) * f (α, y))
        (hW.comp (measurable_const.prodMk measurable_id)).aemeasurable
    simp_rw [h_inner]
    have h_swap_meas : Measurable (fun q : ℝ × ℝ ↦
        ∫⁻ γ in Ico (-(2 * Real.pi)) (2 * Real.pi),
          ENNReal.ofReal (Real.sin q.2) * f (q.1, (q.2, γ))) :=
      Measurable.lintegral_prod_right'
        (hW.comp (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd)))
    rw [lintegral_lintegral_swap (f := fun α β ↦
        ∫⁻ γ in Ico (-(2 * Real.pi)) (2 * Real.pi),
          ENNReal.ofReal (Real.sin β) * f (α, (β, γ))) h_swap_meas.aemeasurable]
    refine setLIntegral_congr_fun measurableSet_Ioo fun β _ ↦ ?_
    have hαγ : Measurable (fun α : ℝ ↦
        ∫⁻ γ in Ico (-(2 * Real.pi)) (2 * Real.pi), f (α, β, γ)) :=
      Measurable.lintegral_prod_right'
        (hf.comp (measurable_fst.prodMk (measurable_const.prodMk measurable_snd)))
    rw [← lintegral_const_mul (ENNReal.ofReal (Real.sin β)) hαγ]
    refine setLIntegral_congr_fun measurableSet_Ico fun α _ ↦ ?_
    have hγ : Measurable (fun γ : ℝ ↦ f (α, β, γ)) :=
      hf.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
    rw [← lintegral_const_mul (ENNReal.ofReal (Real.sin β)) hγ]
  have hf : Measurable (fun p : ℝ × ℝ × ℝ ↦
      s.indicator 1 (firstColHomeomorph (euler p.1 p.2.1 p.2.2))) :=
    ((measurable_const (a := (1 : ℝ≥0∞))).indicator hs).comp
      (firstColHomeomorph.continuous.measurable.comp continuous_euler.measurable)
  exact h_abs (fun p ↦ s.indicator 1 (firstColHomeomorph (euler p.1 p.2.1 p.2.2))) hf

/-- Surface measure on `S³ ⊂ EuclideanSpace ℂ (Fin 2)` expressed in Euler coordinates. -/
private theorem toSphere_eq_setLIntegral_eulerBox
    (s : Set (Metric.sphere (0 : EuclideanSpace ℂ (Fin 2)) 1)) (hs : MeasurableSet s) :
    (volume : Measure (EuclideanSpace ℂ (Fin 2))).toSphere s =
      (8 : ℝ≥0∞)⁻¹ * ∫⁻ p in eulerBox,
        ENNReal.ofReal (Real.sin p.2.1) *
          s.indicator 1 (firstColHomeomorph (euler p.1 p.2.1 p.2.2)) := by
  -- Step 1: rewrite `volume.toSphere s` as `4` times the 4D Lebesgue measure of `unitCone s`.
  have hdim : Module.finrank ℝ (EuclideanSpace ℂ (Fin 2)) = 4 := by
    rw [finrank_real_of_complex, finrank_euclideanSpace_fin]
  have hcone_meas : MeasurableSet (unitCone s) := measurableSet_unitCone hs
  have hcone_def : Ioo (0 : ℝ) 1 • ((↑) '' s) = unitCone s := rfl
  rw [Measure.toSphere_apply' volume hs, hdim, Nat.cast_ofNat, hcone_def,
    ← lintegral_indicator_one hcone_meas, lintegral_unitCone_polar hs]
  -- Step 2: push the factor `4` inside `(θ₀, θ₁)` and evaluate each radial integral in `(r₀, r₁)`.
  have hK_real := measurable_coneKernel_real hs
  have h_pull4
      (K : ℝ × ℝ → ℝ≥0∞) (hK : Measurable K) :
      (4 : ℝ≥0∞) * ∫⁻ θ₀ in Ioo (-Real.pi) Real.pi, ∫⁻ θ₁ in Ioo (-Real.pi) Real.pi,
          K (θ₀, θ₁) =
        ∫⁻ θ₀ in Ioo (-Real.pi) Real.pi, (4 : ℝ≥0∞) *
          ∫⁻ θ₁ in Ioo (-Real.pi) Real.pi, K (θ₀, θ₁) :=
    (lintegral_const_mul (4 : ℝ≥0∞) (Measurable.lintegral_prod_right' hK)).symm
  have hK_int : Measurable (fun q : ℝ × ℝ ↦
      ∫⁻ r₀ in Ioi (0 : ℝ), ∫⁻ r₁ in Ioi (0 : ℝ), coneKernel s r₀ q.1 r₁ q.2) :=
    Measurable.lintegral_prod_right' (Measurable.lintegral_prod_right'
      (hK_real.comp ((measurable_fst.snd.prodMk measurable_fst.fst.fst).prodMk
        (measurable_snd.prodMk measurable_fst.fst.snd))))
  rw [h_pull4 _ hK_int]
  have h4_in (θ₀ : ℝ) :
      (4 : ℝ≥0∞) * ∫⁻ θ₁ in Ioo (-Real.pi) Real.pi,
        ∫⁻ r₀ in Ioi (0 : ℝ), ∫⁻ r₁ in Ioi (0 : ℝ), coneKernel s r₀ θ₀ r₁ θ₁ =
        ∫⁻ θ₁ in Ioo (-Real.pi) Real.pi,
          (4 : ℝ≥0∞)⁻¹ * ∫⁻ β in Ioo 0 Real.pi, ENNReal.ofReal (Real.sin β) *
            s.indicator 1 (eulerSpherePt β θ₀ θ₁) := by
    have hf : Measurable (fun θ₁ : ℝ ↦
        ∫⁻ r₀ in Ioi (0 : ℝ), ∫⁻ r₁ in Ioi (0 : ℝ), coneKernel s r₀ θ₀ r₁ θ₁) :=
      Measurable.lintegral_prod_right' (Measurable.lintegral_prod_right'
        (hK_real.comp ((measurable_fst.snd.prodMk measurable_const).prodMk
          (measurable_snd.prodMk measurable_fst.fst))))
    rw [← lintegral_const_mul (4 : ℝ≥0∞) hf]
    exact setLIntegral_congr_fun measurableSet_Ioo fun θ₁ _ ↦ radial_unitCone_integral hs θ₀ θ₁
  simp_rw [h4_in]
  -- Step 3: Tonelli-swap `β` outside `(θ₀, θ₁)`, reduce `(θ₀, θ₁)` to `(α, γ)`, and reorder.
  have h_fubini
      (g : ℝ → ℝ → ℝ → ℝ≥0∞) (hg : Measurable (fun p : (ℝ × ℝ) × ℝ ↦ g p.2 p.1.1 p.1.2)) :
      (∫⁻ θ₀ in Ioo (-Real.pi) Real.pi, ∫⁻ θ₁ in Ioo (-Real.pi) Real.pi,
          (4 : ℝ≥0∞)⁻¹ * ∫⁻ β in Ioo 0 Real.pi, ENNReal.ofReal (Real.sin β) * g β θ₀ θ₁) =
        (4 : ℝ≥0∞)⁻¹ * ∫⁻ β in Ioo 0 Real.pi, ENNReal.ofReal (Real.sin β) *
          (∫⁻ θ₀ in Ioo (-Real.pi) Real.pi, ∫⁻ θ₁ in Ioo (-Real.pi) Real.pi, g β θ₀ θ₁) := by
    have hM :
        Measurable (fun p : (ℝ × ℝ) × ℝ ↦ ENNReal.ofReal (Real.sin p.2) * g p.2 p.1.1 p.1.2) :=
      (Measurable.ennreal_ofReal (Real.continuous_sin.measurable.comp measurable_snd)).mul hg
    have hβ_pull (θ₀ : ℝ) :
        (∫⁻ θ₁ in Ioo (-Real.pi) Real.pi, (4 : ℝ≥0∞)⁻¹ *
          ∫⁻ β in Ioo 0 Real.pi, ENNReal.ofReal (Real.sin β) * g β θ₀ θ₁) =
          (4 : ℝ≥0∞)⁻¹ * ∫⁻ θ₁ in Ioo (-Real.pi) Real.pi,
            ∫⁻ β in Ioo 0 Real.pi, ENNReal.ofReal (Real.sin β) * g β θ₀ θ₁ :=
      lintegral_const_mul (4 : ℝ≥0∞)⁻¹
        (Measurable.lintegral_prod_right'
          (hM.comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)))
    simp_rw [hβ_pull]
    rw [lintegral_const_mul (4 : ℝ≥0∞)⁻¹
      (Measurable.lintegral_prod_right' (Measurable.lintegral_prod_right' hM))]
    congr 1
    have hfold :
        (∫⁻ θ₀ in Ioo (-Real.pi) Real.pi, ∫⁻ θ₁ in Ioo (-Real.pi) Real.pi,
          ∫⁻ β in Ioo 0 Real.pi, ENNReal.ofReal (Real.sin β) * g β θ₀ θ₁) =
          ∫⁻ q in Ioo (-Real.pi) Real.pi ×ˢ Ioo (-Real.pi) Real.pi,
            ∫⁻ β in Ioo 0 Real.pi, ENNReal.ofReal (Real.sin β) * g β q.1 q.2 := by
      rw [Measure.volume_eq_prod, ← Measure.prod_restrict,
        lintegral_prod (fun q : ℝ × ℝ ↦ ∫⁻ β in Ioo 0 Real.pi,
          ENNReal.ofReal (Real.sin β) * g β q.1 q.2)
          (Measurable.lintegral_prod_right' hM).aemeasurable]
    rw [hfold, lintegral_lintegral_swap hM.aemeasurable]
    refine setLIntegral_congr_fun measurableSet_Ioo fun β _ ↦ ?_
    have hgβ : Measurable (fun q : ℝ × ℝ ↦ g β q.1 q.2) :=
      hg.comp (measurable_id.prodMk measurable_const)
    rw [lintegral_const_mul (ENNReal.ofReal (Real.sin β)) hgβ]
    congr 1
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict,
      lintegral_prod (fun q : ℝ × ℝ ↦ g β q.1 q.2) hgβ.aemeasurable]
  have hcont_sph : Continuous (fun p : (ℝ × ℝ) × ℝ ↦
      eulerSpherePt p.2 (p.1.1 : AddCircle (2 * Real.pi))
        (p.1.2 : AddCircle (2 * Real.pi))) :=
    continuous_eulerSpherePt.comp (continuous_snd.prodMk
      ((continuous_quotient_mk'.comp continuous_fst.fst).prodMk
        (continuous_quotient_mk'.comp continuous_fst.snd)))
  have hg_sph : Measurable (fun p : (ℝ × ℝ) × ℝ ↦
      s.indicator 1 (eulerSpherePt p.2 (p.1.1 : AddCircle (2 * Real.pi))
        (p.1.2 : AddCircle (2 * Real.pi)))) :=
    ((measurable_const (a := (1 : ℝ≥0∞))).indicator hs).comp hcont_sph.measurable
  rw [h_fubini (fun β θ₀ θ₁ ↦ s.indicator 1 (eulerSpherePt β θ₀ θ₁)) hg_sph]
  simp_rw [addCircle_euler_reduction hs]
  have h_pull2 (F : ℝ → ℝ≥0∞) (hF : Measurable F) :
      (∫⁻ β in Ioo 0 Real.pi, ENNReal.ofReal (Real.sin β) * ((2 : ℝ≥0∞)⁻¹ * F β)) =
        (2 : ℝ≥0∞)⁻¹ * ∫⁻ β in Ioo 0 Real.pi, ENNReal.ofReal (Real.sin β) * F β := by
    have h_mul (β : ℝ) :
        ENNReal.ofReal (Real.sin β) * ((2 : ℝ≥0∞)⁻¹ * F β) =
          (2 : ℝ≥0∞)⁻¹ * (ENNReal.ofReal (Real.sin β) * F β) := by
      ring
    simp_rw [h_mul]
    exact lintegral_const_mul (2 : ℝ≥0∞)⁻¹
      ((Measurable.ennreal_ofReal Real.continuous_sin.measurable).mul hF)
  have hcont_eul : Continuous (fun p : (ℝ × ℝ) × ℝ ↦
      firstColHomeomorph (euler p.1.2 p.1.1 p.2)) :=
    firstColHomeomorph.continuous.comp (continuous_euler.comp
      (continuous_fst.snd.prodMk (continuous_fst.fst.prodMk continuous_snd)))
  have hF_meas : Measurable (fun β : ℝ ↦
      ∫⁻ α in Ico 0 (2 * Real.pi), ∫⁻ γ in Ico (-(2 * Real.pi)) (2 * Real.pi),
        s.indicator 1 (firstColHomeomorph (euler α β γ))) :=
    Measurable.lintegral_prod_right' (Measurable.lintegral_prod_right'
      (((measurable_const (a := (1 : ℝ≥0∞))).indicator hs).comp hcont_eul.measurable))
  rw [h_pull2 _ hF_meas, ← mul_assoc]
  have h8inv : (4 : ℝ≥0∞)⁻¹ * (2 : ℝ≥0∞)⁻¹ = (8 : ℝ≥0∞)⁻¹ := by
    rw [← ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num))]
    norm_num
  rw [h8inv, lintegral_eulerBox_swap hs]

/-- **Haar measure in Euler angles.** The normalized Haar probability measure of `SU(2)` is the
pushforward of `eulerMeasure` under `(α, β, γ) ↦ euler α β γ`. -/
theorem haarProb_eq_map_eulerMeasure :
    haarProb SU2 = eulerMeasure.map (fun p : ℝ × ℝ × ℝ ↦ euler p.1 p.2.1 p.2.2) := by
  let μ_euler : Measure SU2 := eulerMeasure.map (fun p : ℝ × ℝ × ℝ ↦ euler p.1 p.2.1 p.2.2)
  let μ_sphere : Measure SU2 :=
    ((volume : Measure (EuclideanSpace ℂ (Fin 2))).toSphere).map firstColHomeomorph.symm
  have hpi : ENNReal.ofReal (2 * Real.pi ^ 2) * ENNReal.ofReal (16 * Real.pi ^ 2)⁻¹ =
      (8 : ℝ≥0∞)⁻¹ := by
    have hpi0 : Real.pi ^ 2 ≠ 0 := pow_ne_zero 2 Real.pi_pos.ne'
    have hmul : 2 * Real.pi ^ 2 * (16 * Real.pi ^ 2)⁻¹ = (8 : ℝ)⁻¹ := by
      field_simp [hpi0]
      norm_num
    rw [← ENNReal.ofReal_mul (by positivity), hmul, ENNReal.ofReal_inv_of_pos (by norm_num),
      ENNReal.ofReal_ofNat]
  have h_eq : μ_sphere = ENNReal.ofReal (2 * Real.pi ^ 2) • μ_euler := by
    ext U hU
    have hpre : MeasurableSet ((fun p : ℝ × ℝ × ℝ ↦ euler p.1 p.2.1 p.2.2) ⁻¹' U) :=
      continuous_euler.measurable hU
    rw [Measure.map_apply firstColHomeomorph.symm.continuous.measurable hU,
      toSphere_eq_setLIntegral_eulerBox _ (firstColHomeomorph.symm.continuous.measurable hU),
      smul_apply, smul_eq_mul,
      Measure.map_apply continuous_euler.measurable hU,
      eulerMeasure_def, smul_apply, smul_eq_mul,
      withDensity_apply _ hpre, Measure.restrict_restrict hpre,
      ← setLIntegral_indicator hpre, ← mul_assoc, hpi]
    congr 1
    refine setLIntegral_congr_fun measurableSet_eulerBox fun p _ ↦ ?_
    by_cases hp : euler p.1 p.2.1 p.2.2 ∈ U <;> simp [hp]
  have h_inv : μ_euler.IsMulLeftInvariant := by
    have h_smul : (ENNReal.ofReal (2 * Real.pi ^ 2))⁻¹ • μ_sphere = μ_euler := by
      rw [h_eq, smul_smul, ENNReal.inv_mul_cancel
        (ENNReal.ofReal_ne_zero_iff.mpr (by positivity)) ENNReal.ofReal_ne_top, one_smul]
    rw [← h_smul]
    have : μ_sphere.IsMulLeftInvariant := isMulLeftInvariant_map_toSphere_firstColHomeomorph
    infer_instance
  have huniv : μ_euler univ = (haarProb SU2) univ := by
    rw [Measure.map_apply continuous_euler.measurable MeasurableSet.univ, preimage_univ,
      eulerMeasure_univ, measure_univ]
  exact (Measure.isMulLeftInvariant_eq_of_measure_univ_eq μ_euler (haarProb SU2) huniv).symm

/-- **Lebesgue Haar integral in Euler angles.** -/
theorem lintegral_haarProb_eq_setLIntegral_eulerBox (f : SU2 → ℝ≥0∞)
    (hf : AEMeasurable f (haarProb SU2)) :
    ∫⁻ g, f g ∂haarProb SU2 =
      ENNReal.ofReal (16 * Real.pi ^ 2)⁻¹ *
        ∫⁻ p in eulerBox, f (euler p.1 p.2.1 p.2.2) * ENNReal.ofReal (Real.sin p.2.1) := by
  have hsin_meas : Measurable (fun p : ℝ × ℝ × ℝ ↦ ENNReal.ofReal (Real.sin p.2.1)) :=
    Measurable.ennreal_ofReal (Real.continuous_sin.measurable.comp measurable_snd.fst)
  rw [haarProb_eq_map_eulerMeasure, lintegral_map' (by rwa [← haarProb_eq_map_eulerMeasure])
    continuous_euler.measurable.aemeasurable, eulerMeasure_def, lintegral_smul_measure, smul_eq_mul]
  congr 1
  rw [lintegral_withDensity_eq_lintegral_mul_non_measurable (volume.restrict eulerBox)
    hsin_meas (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)
    (fun p : ℝ × ℝ × ℝ ↦ f (euler p.1 p.2.1 p.2.2))]
  exact setLIntegral_congr_fun measurableSet_eulerBox fun p _ ↦ mul_comm _ _

/-- **The Haar integral in Euler angles.** For every Haar-integrable function `f`, integrating
against `haarProb SU2` reduces to `(16π²)⁻¹ • ∫ p in eulerBox, sin p.2.1 • f (euler p)`. -/
theorem integral_haarProb_eq_setIntegral_eulerBox {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f : SU2 → F) (hf : Integrable f (haarProb SU2)) :
    ∫ g, f g ∂haarProb SU2 =
      (16 * Real.pi ^ 2)⁻¹ •
        ∫ p in eulerBox, Real.sin p.2.1 • f (euler p.1 p.2.1 p.2.2) := by
  have hmeas : AEStronglyMeasurable f
      (eulerMeasure.map (fun p : ℝ × ℝ × ℝ ↦ euler p.1 p.2.1 p.2.2)) :=
    haarProb_eq_map_eulerMeasure ▸ hf.aestronglyMeasurable
  have hsin_meas : Measurable (fun p : ℝ × ℝ × ℝ ↦ ENNReal.ofReal (Real.sin p.2.1)) :=
    Measurable.ennreal_ofReal (Real.continuous_sin.measurable.comp measurable_snd.fst)
  rw [haarProb_eq_map_eulerMeasure, integral_map continuous_euler.measurable.aemeasurable hmeas,
    eulerMeasure_def, integral_smul_measure, ENNReal.toReal_ofReal (by positivity),
    integral_withDensity_eq_integral_toReal_smul hsin_meas
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)
      (fun p : ℝ × ℝ × ℝ ↦ f (euler p.1 p.2.1 p.2.2))]
  congr 1
  refine setIntegral_congr_fun measurableSet_eulerBox fun p hp ↦ ?_
  rw [ENNReal.toReal_ofReal
    (Real.sin_pos_of_pos_of_lt_pi (mem_eulerBox.mp hp).2.1.1 (mem_eulerBox.mp hp).2.1.2).le]

/-- **Haar measure of `SO(3)`.** Pushing `haarProb SU2` forward along the continuous surjective
double cover `toSO3 : SU(2) →* SO(3)` yields the normalized Haar measure of `SO(3)`. -/
theorem map_toSO3_haarProb :
    (haarProb SU2).map toSO3 = haarProb (Matrix.specialOrthogonalGroup (Fin 3) ℝ) := by
  have : ((haarProb SU2).map toSO3).IsHaarMeasure :=
    Measure.isHaarMeasure_map_of_isFiniteMeasure (haarProb SU2) toSO3 continuous_toSO3
      toSO3_surjective
  exact Measure.isHaarMeasure_eq_of_isProbabilityMeasure _ _

/-- Pushing `haarProb SU2` forward to `3 × 3` matrices via `toSO3` agrees with the pushforward of
`haarProb SO(3)`. -/
theorem map_coe_toSO3_haarProb :
    (haarProb SU2).map (fun g : SU2 ↦ (toSO3 g : Matrix (Fin 3) (Fin 3) ℝ)) =
      (haarProb (Matrix.specialOrthogonalGroup (Fin 3) ℝ)).map
        (fun R : Matrix.specialOrthogonalGroup (Fin 3) ℝ ↦ (R : Matrix (Fin 3) (Fin 3) ℝ)) := by
  rw [← map_toSO3_haarProb, Measure.map_map continuous_subtypeVal.measurable
    continuous_toSO3.measurable]
  rfl

end TauCeti.SU2
