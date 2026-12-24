/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.HyperbolicMotionGroup.HyperbolaModel
public import TauCeti.RepresentationTheory.Multiplier.Rep
import TauCeti.Analysis.SpecialFunctions.MacdonaldIntegral
import TauCeti.Analysis.Normed.Operator.Basic
import TauCeti.MeasureTheory.Function.Lp.Operator.Multiplication
import TauCeti.MeasureTheory.Function.Lp.Translation

/-!
# Realization of the hyperbola model of `ISO(1,1)` on `L²(ℝ)`

The hyperbola model `TauCeti.ISO11.hyperbolaAction R` of the pseudo-Euclidean motion group is
realized by bounded operators on `L²(ℝ)` exactly when `Re R = 0`. The realization is then unique
and unitary, and its orbit maps are continuous.

If `Re R ≠ 0`, the multiplier of a suitable translation is unbounded: the operator would map the
square-integrable function `e^{-c cosh θ}`, `c > 0`, to a function of modulus one. This is in
contrast to the circle model of the plane motion group, which is realized on `L²` for every complex
parameter.

## Main definitions

* `TauCeti.ISO11.IsHyperbolaRealization R U`: the representation `U` on `L²(ℝ)` agrees almost
  everywhere with the hyperbola model and has continuous orbit maps.

## Main results

* `TauCeti.ISO11.exists_hyperbolaRealization_iff`: a realization exists exactly when `Re R = 0`.
* `TauCeti.ISO11.IsHyperbolaRealization.isUnitary`: every realization is unitary.
* `TauCeti.ISO11.IsHyperbolaRealization.unique`: two realizations with the same `R` are equal.
* `TauCeti.ISO11.isHyperbolaRealization_iff`: the continuity of the orbit maps follows from the
  formula for the operators.

## References

* N. Ja. Vilenkin and A. U. Klimyk, *Representation of Lie Groups and Special Functions*, Vol. 1,
  Kluwer, 1991, §4.2.3, pp. 173–175.

The same results are formalized in B. Braams, `lean-SFVK`
(<https://github.com/bjbraams/lean-SFVK>), `SFVK/MotionGroups/Hyperbola.lean`. The proof of strong
continuity follows it in separating the shift from the multiplier; existence and unitarity are
obtained here from `TauCeti.exists_isUnitary_multiplierAction_iff`.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Measure
open scoped ENNReal Topology

namespace TauCeti.ISO11

local notation "H" => Lp ℂ 2 (volume : Measure ℝ)

/-- The action of motions on the parameter of the hyperbola preserves Lebesgue measure. -/
scoped instance : SMulInvariantMeasure ISO11 ℝ volume where
  measure_preimage_smul g _ _ := by
    rw [funext (hyperbolaMulAction_smul g), measure_preimage_add_right]

/-- A representation on `L²(ℝ)` realizes the hyperbola model if it agrees almost everywhere with
the formula on functions and has continuous orbit maps. -/
structure IsHyperbolaRealization (R : ℂ) (U : ContRepresentation ℂ ISO11 H) : Prop where
  /-- The formula on representatives. -/
  ae_eq (g : ISO11) (f : H) : (U g f : ℝ → ℂ) =ᵐ[volume] hyperbolaAction R g f
  /-- The orbit maps are continuous. -/
  continuous_orbit (f : H) : Continuous fun g ↦ U g f

variable {R : ℂ} {U V : ContRepresentation ℂ ISO11 H}

/-- A realization of the hyperbola model is unique. -/
theorem IsHyperbolaRealization.unique (hU : IsHyperbolaRealization R U)
    (hV : IsHyperbolaRealization R V) : U = V := by
  have h := hU.ae_eq
  have h' := hV.ae_eq
  rw [hyperbolaAction_eq_multiplierAction] at h h'
  exact multiplierRep_unique h h'

/-- If a representation on `L²(ℝ)` agrees with the hyperbola model, then `Re R = 0`. -/
private theorem re_eq_zero_of_ae_eq
    (hU : ∀ g f, (U g f : ℝ → ℂ) =ᵐ[volume] hyperbolaAction R g f) : R.re = 0 := by
  by_contra hR
  -- The translation by `(-Re R, 0)` has the unbounded multiplier `m` of modulus
  -- `e^{(Re R)² cosh θ}`, and the inverse translation has the square-integrable multiplier `m⁻¹`.
  let g : ISO11 := ⟨(-R.re, 0), 0⟩
  have hgs : g.s = 0 := rfl
  have hinv : g⁻¹ = ⟨(R.re, 0), 0⟩ := by ext1 <;> simp [g]
  have hmem : MemLp (hyperbolaMultiplier R g⁻¹) 2 volume := by
    refine (memLp_two_iff_integrable_sq_norm
      (continuous_hyperbolaMultiplier R g⁻¹).aestronglyMeasurable).2 ?_
    refine (Real.integrable_exp_mul_mul_exp_neg_mul_cosh 0 (ζ := 2 * R.re ^ 2)
      (by positivity)).congr (.of_forall fun θ ↦ ?_)
    dsimp only
    rw [norm_hyperbolaMultiplier, hinv, ← Real.exp_natCast_mul, ← Real.exp_add]
    congr 1
    push_cast
    ring
  -- The operator of the translation would map `m⁻¹` to the constant function `1`.
  have hone : (U g (hmem.toLp _) : ℝ → ℂ) =ᵐ[volume] fun _ ↦ 1 := by
    filter_upwards [hU g (hmem.toLp _), hmem.coeFn_toLp] with θ h h'
    have hcocycle := (isMultiplierCocycle_hyperbolaMultiplier R).apply_mul g g⁻¹ θ
    rw [mul_inv_cancel, hyperbolaMultiplier_one, hyperbolaMulAction_inv_smul] at hcocycle
    rw [hgs, sub_zero] at hcocycle
    rw [h, hyperbolaAction_apply, hgs, sub_zero, h', ← hcocycle]
  have := (memLp_const_iff ENNReal.ofNat_ne_top).1 ((Lp.memLp _).ae_eq hone)
  simp at this

/-- For `Re R = 0` a unitary representation on `L²(ℝ)` agrees with the hyperbola model. -/
private theorem exists_isUnitary_ae_eq (hR : R.re = 0) :
    ∃ U : ContRepresentation ℂ ISO11 H,
      U.IsUnitary ∧ ∀ g f, (U g f : ℝ → ℂ) =ᵐ[volume] hyperbolaAction R g f := by
  rw [hyperbolaAction_eq_multiplierAction]
  refine (exists_isUnitary_multiplierAction_iff (isMultiplierCocycle_hyperbolaMultiplier R)
    (fun g ↦ (continuous_hyperbolaMultiplier R g).aemeasurable) (ρ := 1)
    (fun _ ↦ aemeasurable_const) isQuasiInvariantWith_one).2 fun g ↦ .of_forall fun θ ↦ ?_
  rw [← ofReal_norm, norm_hyperbolaMultiplier_of_re_eq_zero hR]
  simp

/-- A representation on `L²(ℝ)` that agrees with the hyperbola model is unitary. -/
private theorem isUnitary_of_ae_eq
    (hU : ∀ g f, (U g f : ℝ → ℂ) =ᵐ[volume] hyperbolaAction R g f) : U.IsUnitary := by
  obtain ⟨V, hV, hV'⟩ := exists_isUnitary_ae_eq (re_eq_zero_of_ae_eq hU)
  rw [hyperbolaAction_eq_multiplierAction] at hV' hU
  exact multiplierRep_unique hV' hU ▸ hV

/-- The operators of the hyperbola model have strongly continuous orbits on `L²(ℝ)`. -/
private theorem continuous_orbit_of_ae_eq
    (hU : ∀ g f, (U g f : ℝ → ℂ) =ᵐ[volume] hyperbolaAction R g f) (f : H) :
    Continuous fun g ↦ U g f := by
  have hR := re_eq_zero_of_ae_eq hU
  let F (g : ISO11) (θ : ℝ) := ContinuousLinearMap.mul ℂ ℂ (hyperbolaMultiplier R g θ)
  have hc (v : ℂ) : Continuous fun q : ISO11 × ℝ ↦ F q.1 q.2 v := by
    simp only [F, ContinuousLinearMap.mul_apply']
    exact (continuous_uncurry_hyperbolaMultiplier R).mul continuous_const
  have hb (g θ) : ‖F g θ‖ ≤ 1 :=
    (ContinuousLinearMap.opNorm_mul_apply_le ℂ ℂ _).trans_eq
      (norm_hyperbolaMultiplier_of_re_eq_zero hR g θ)
  let T (g : ISO11) := Lp.strongOperatorMultiplication volume (p := 2) ENNReal.ofNat_ne_top
    (F g) (fun v ↦ by
      simp only [F, ContinuousLinearMap.mul_apply']
      exact (continuous_hyperbolaMultiplier R g).mul continuous_const) ⟨1, hb g⟩
  have hT (h : H) : Continuous fun g ↦ T g h :=
    Lp.continuous_strongOperatorMultiplication_apply volume ENNReal.ofNat_ne_top F hc hb h
  have hbound (g : ISO11) (h : H) : ‖T g h‖ ≤ 1 * ‖h‖ :=
    (T g).le_of_opNorm_le (Lp.norm_strongOperatorMultiplication_le volume ENNReal.ofNat_ne_top
      _ _ _ zero_le_one (hb g)) h
  have hshift : Continuous fun g : ISO11 ↦ translateLp volume 2 (-g.s) f :=
    (continuous_translateLp ENNReal.ofNat_ne_top f).comp continuous_s.neg
  refine (AddMonoidHomClass.continuous_apply_of_bound (T := T) hT hbound hshift).congr
    fun g ↦ Lp.ext ?_
  refine (Lp.strongOperatorMultiplication_ae volume (p := 2) ENNReal.ofNat_ne_top
    (F g) _ _ (translateLp volume 2 (-g.s) f)).trans ?_
  filter_upwards [hU g f, coeFn_translateLp (-g.s) f] with θ h h'
  rw [h, hyperbolaAction_apply, h', Function.comp_apply, sub_eq_add_neg]
  simp only [F, ContinuousLinearMap.mul_apply']

/-- Agreement with the hyperbola model almost everywhere suffices for a realization: the orbit maps
are then continuous. -/
theorem isHyperbolaRealization_iff :
    IsHyperbolaRealization R U ↔
      ∀ g f, (U g f : ℝ → ℂ) =ᵐ[volume] hyperbolaAction R g f :=
  ⟨fun hU ↦ hU.ae_eq, fun hU ↦ ⟨hU, continuous_orbit_of_ae_eq hU⟩⟩

/-- If the hyperbola model has a realization on `L²(ℝ)`, then `Re R = 0`. -/
theorem IsHyperbolaRealization.re_eq_zero (hU : IsHyperbolaRealization R U) : R.re = 0 :=
  re_eq_zero_of_ae_eq hU.ae_eq

/-- **`L²` realization exactly on the imaginary axis**: the hyperbola model has a realization on
`L²(ℝ)` exactly when `Re R = 0`. -/
theorem exists_hyperbolaRealization_iff (R : ℂ) :
    (∃ U, IsHyperbolaRealization R U) ↔ R.re = 0 := by
  refine ⟨fun ⟨U, hU⟩ ↦ hU.re_eq_zero, fun hR ↦ ?_⟩
  obtain ⟨U, -, hU⟩ := exists_isUnitary_ae_eq hR
  exact ⟨U, isHyperbolaRealization_iff.2 hU⟩

/-- **Unitarity of the hyperbola model**: every realization is unitary. -/
theorem IsHyperbolaRealization.isUnitary (hU : IsHyperbolaRealization R U) : U.IsUnitary :=
  isUnitary_of_ae_eq hU.ae_eq

end TauCeti.ISO11
