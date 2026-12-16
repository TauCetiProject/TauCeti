/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.RepresentationTheory.MotionGroup.CircleModel
public import TauCeti.RepresentationTheory.Multiplier.Rep
public import TauCeti.Analysis.Fourier.AddCircle
public import TauCeti.MeasureTheory.Function.Lp.Translation
import TauCeti.Analysis.Fourier.Monomial
import Mathlib.MeasureTheory.Function.Holder

/-!
# Realization of the circle model on L²

For every complex frequency `R`, the plane motion group acts by bounded operators on
`L²` of the circle with Haar probability measure. Each orbit is continuous jointly in
the translation and rotation coordinates. The representation is unitary precisely for
real `R`.

The two factors in the action have different continuity properties. Translation of the
argument is strongly continuous on `L²`, while the plane wave varies continuously in
the uniform norm. Hölder multiplication `L∞ × L² → L²` combines these facts.

See Vilenkin and Klimyk, *Representation of Lie Groups and Special Functions*, vol. 1,
§4.1.2, pp. 166–167, and B. Braams, *lean-SFVK*, `SFVK/MotionGroups/CircleModel.lean`.
As in `TauCeti.SU11.exists_principalSeries`, we use `exists_multiplierRepresentation`
and the density criterion `exists_isUnitary_multiplierAction_iff`.
-/

public noncomputable section

open AddCircle Complex MeasureTheory Matrix.SpecialOrthogonalGroup
open scoped Real InnerProductSpace ENNReal

namespace TauCeti.MotionGroup

local notation "𝕋" => AddCircle (2 * π)
local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "K" => Matrix.specialOrthogonalGroup (Fin 2) ℝ
local instance : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩
local notation "σ" => haarAddCircle (T := 2 * π)
local notation "H" => Lp ℂ 2 σ

/-- The action on directions preserves Haar probability measure. -/
theorem measurePreserving_circleMulAction (g : MotionGroup 2) :
    MeasurePreserving (fun ψ : 𝕋 ↦ g • ψ) σ σ := by
  rw [funext (circleMulAction_smul g)]
  exact measurePreserving_add_right _ _

scoped instance : SMulInvariantMeasure (MotionGroup 2) 𝕋 σ where
  measure_preimage_smul g _ hs :=
    (measurePreserving_circleMulAction g).measure_preimage hs.nullMeasurableSet

/-- A realization of the circle model agrees almost everywhere with the action on functions
and has continuous orbit maps for the product topology in motion coordinates `(a, k)`. -/
structure IsCircleRealization (R : ℂ) (U : ContRepresentation ℂ (MotionGroup 2) H) : Prop where
  /-- The formula on representatives. -/
  ae_eq (g : MotionGroup 2) (f : H) : (U g f : 𝕋 → ℂ) =ᵐ[σ] circleAction R g f
  /-- Joint continuity in the translation vector and the rotation matrix. -/
  continuous_orbit (f : H) :
    Continuous fun p : E × K ↦ U ⟨Multiplicative.ofAdd p.1, p.2⟩ f

variable {R : ℂ} {U V : ContRepresentation ℂ (MotionGroup 2) H}

/-- Almost-everywhere agreement with the circle action determines the representation. -/
theorem IsCircleRealization.unique (hU : IsCircleRealization R U)
    (hV : IsCircleRealization R V) : U = V := by
  apply multiplierRep_unique (α := circleMultiplier R)
  · rw [← circleAction_eq_multiplierAction]
    exact hU.ae_eq
  · rw [← circleAction_eq_multiplierAction]
    exact hV.ae_eq

/-- The product of the plane wave with the shifted vector represents the circle action. -/
private theorem holder_circleMultiplier_ae_eq (R : ℂ) (g : MotionGroup 2) (f : H) :
    (ContinuousLinearMap.mul ℂ ℂ).holderL σ ∞ 2 2
      (ContinuousMap.toLp ∞ σ ℂ ⟨circleMultiplier R g, continuous_circleMultiplier R g⟩)
      (Measure.translateLp σ 2 (-(rotAngleHom g.right).toAdd) f) =ᵐ[σ] circleAction R g f := by
  rw [ContinuousLinearMap.holderL_apply_apply]
  filter_upwards [(ContinuousLinearMap.mul ℂ ℂ).coeFn_holder (r := 2)
    (ContinuousMap.toLp ∞ σ ℂ ⟨circleMultiplier R g, continuous_circleMultiplier R g⟩)
    (Measure.translateLp σ 2 (-(rotAngleHom g.right).toAdd) f),
    ContinuousMap.coeFn_toLp (p := ∞) (𝕜 := ℂ) σ
      (⟨circleMultiplier R g, continuous_circleMultiplier R g⟩ : C(𝕋, ℂ)),
    Measure.coeFn_translateLp (-(rotAngleHom g.right).toAdd) f] with ψ h h₁ h₂
  rw [h, h₁, h₂, ContinuousMap.coe_mk, Function.comp_apply, ContinuousLinearMap.mul_apply',
    circleAction_apply, sub_eq_add_neg]

/-- Almost-everywhere agreement suffices for realization, including orbit continuity. -/
theorem isCircleRealization_iff :
    IsCircleRealization R U ↔ ∀ g f, (U g f : 𝕋 → ℂ) =ᵐ[σ] circleAction R g f := by
  refine ⟨fun h ↦ h.ae_eq, fun h ↦ ⟨h, fun f ↦ ?_⟩⟩
  let wave : E × K → C(𝕋, ℂ) := fun p ↦
    ⟨circleMultiplier R ⟨Multiplicative.ofAdd p.1, p.2⟩, continuous_circleMultiplier R _⟩
  have hwave : Continuous wave := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    simp only [wave, ContinuousMap.coe_mk, circleMultiplier_def, toAdd_ofAdd]
    fun_prop
  have hangle : Continuous fun k : K ↦ (rotAngleHom k).toAdd := by
    simp only [rotAngleHom_apply]
    exact continuous_rotAngle
  have hshift := (Measure.continuous_translateLp (by simp) f).comp
    (hangle.comp (continuous_snd (X := E))).neg
  have hmul := ((ContinuousLinearMap.mul ℂ ℂ).holderL σ ∞ 2 2).continuous.comp
    ((ContinuousMap.toLp ∞ σ ℂ).continuous.comp hwave)
  exact (hmul.clm_apply hshift).congr fun p ↦ Lp.ext
    ((holder_circleMultiplier_ae_eq R ⟨Multiplicative.ofAdd p.1, p.2⟩ f).trans (h _ f).symm)

/-- Every complex frequency gives a strongly continuous circle model on `L²`. -/
theorem exists_circleRealization (R : ℂ) : ∃ U, IsCircleRealization R U := by
  simp only [isCircleRealization_iff, circleAction_eq_multiplierAction]
  refine exists_multiplierRepresentation (isMultiplierCocycle_circleMultiplier R)
    (fun g ↦ (measurePreserving_circleMulAction g).quasiMeasurePreserving.tendsto_ae)
    fun g f ↦ ?_
  rw [← circleAction_eq_multiplierAction]
  exact MemLp.ae_eq (holder_circleMultiplier_ae_eq R g f) (Lp.memLp _)

/-- The growth of the operator norm is at most exponential in the translation length. -/
theorem IsCircleRealization.norm_le (hU : IsCircleRealization R U) (g : MotionGroup 2) :
    ‖U g‖ ≤ Real.exp (|R.im| * ‖g.left.toAdd‖) := by
  refine (U g).opNorm_le_bound (Real.exp_pos _).le fun f ↦ ?_
  rw [← (Measure.translateLp σ 2 (-(rotAngleHom g.right).toAdd)).norm_map f]
  refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
  filter_upwards [hU.ae_eq g f, Measure.coeFn_translateLp (-(rotAngleHom g.right).toAdd) f]
    with ψ h h'
  rw [h, h', circleAction_apply, norm_mul, Function.comp_apply, sub_eq_add_neg]
  exact mul_le_mul_of_nonneg_right (norm_circleMultiplier_le R g ψ) (norm_nonneg _)

/-- A realization is unitary exactly when the frequency is real. -/
theorem IsCircleRealization.isUnitary_iff (hU : IsCircleRealization R U) :
    U.IsUnitary ↔ R.im = 0 := by
  have hcrit := exists_isUnitary_multiplierAction_iff (μ := σ)
    (isMultiplierCocycle_circleMultiplier R)
    (fun g ↦ (continuous_circleMultiplier R g).aemeasurable)
    (ρ := 1) (fun _ ↦ aemeasurable_const) Measure.isQuasiInvariantWith_one
  simp only [← circleAction_eq_multiplierAction, ← isCircleRealization_iff,
    Pi.one_apply] at hcrit
  constructor
  · intro hu
    -- At a unit translation, evaluate the modulus in its own direction.
    let g : MotionGroup 2 := ⟨Multiplicative.ofAdd (circleSphereHomeomorph 0 : E), 1⟩
    have heq := hcrit.mp ⟨U, hu, hU⟩ g
    have hnorm : (fun ψ ↦ ‖circleMultiplier R g ψ‖ ^ 2) =ᵐ[σ] fun _ ↦ (1 : ℝ) := by
      filter_upwards [heq] with ψ hψ
      simpa only [ENNReal.toReal_pow, toReal_eNorm, ENNReal.toReal_one] using
        congrArg ENNReal.toReal hψ
    have h := congrFun (Measure.eq_of_ae_eq hnorm
      ((continuous_circleMultiplier R g).norm.pow 2) continuous_const) 0
    simp only [norm_circleMultiplier, g, toAdd_ofAdd, real_inner_self_eq_norm_sq,
      norm_eq_of_mem_sphere, one_pow, mul_one, ← Real.exp_natCast_mul, Real.exp_eq_one_iff] at h
    norm_num at h
    exact h
  · intro hR
    obtain ⟨V, hu, hV⟩ := hcrit.mpr fun g ↦ .of_forall fun ψ ↦ by
      rw [← ofReal_norm, norm_circleMultiplier]
      simp [hR]
    exact hU.unique hV ▸ hu

namespace IsCircleRealization

/-- Pure rotations translate the argument by the negative of the rotation angle. -/
theorem apply_rotation (hU : IsCircleRealization R U) (α : ℝ) (f : H) :
    U ⟨1, planeRotation α⟩ f = Measure.translateLp σ 2 (-(α : 𝕋)) f := by
  refine Lp.ext ?_
  filter_upwards [hU.ae_eq ⟨1, planeRotation α⟩ f, Measure.coeFn_translateLp (-(α : 𝕋)) f]
    with ψ h h'
  simp only [h, h', circleAction_apply, circleMultiplier_def, toAdd_one, inner_zero_left,
    ofReal_zero, mul_zero, exp_zero, one_mul, rotAngleHom_planeRotation, toAdd_ofAdd,
    Function.comp_apply, sub_eq_add_neg]

/-- The rotation weight of the `n`-th Fourier mode is `-n`. -/
theorem apply_rotation_fourierLp (hU : IsCircleRealization R U) (α : ℝ) (n : ℤ) :
    U ⟨1, planeRotation α⟩ (AddCircle.fourierLp 2 n) =
      exp (-(n * α * I)) • AddCircle.fourierLp 2 n := by
  rw [hU.apply_rotation]
  have hχ : AddCircle.fourier n (-(α : 𝕋)) = exp (-(n * α * I)) := by
    rw [← AddCircle.coe_neg, fourier_coe_two_pi, ofReal_neg, mul_neg, neg_mul]
  rw [← hχ, ← AddCircle.compMeasurePreserving_add_right_fourierLp]
  exact Lp.ext ((Measure.coeFn_translateLp _ _).trans
    (Lp.coeFn_compMeasurePreserving _ _).symm)

end IsCircleRealization

end TauCeti.MotionGroup
