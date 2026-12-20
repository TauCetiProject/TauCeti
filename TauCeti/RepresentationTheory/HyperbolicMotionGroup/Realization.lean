/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.HyperbolicMotionGroup.HyperbolaModel
public import TauCeti.RepresentationTheory.Multiplier.Rep
import TauCeti.Analysis.SpecialFunctions.MacdonaldIntegral
import TauCeti.MeasureTheory.Function.Lp.DominatedConvergence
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

scoped instance : MeasurableConstSMul ISO11 ℝ where
  measurable_const_smul g := by
    simp only [hyperbolaMulAction_smul]
    exact measurable_id.add_const _

/-- A representation on `L²(ℝ)` realizes the hyperbola model if it agrees almost everywhere with
the formula on functions and has continuous orbit maps. -/
structure IsHyperbolaRealization (R : ℂ) (U : ContRepresentation ℂ ISO11 H) : Prop where
  /-- The formula on representatives. -/
  ae_eq (g : ISO11) (f : H) : (U g f : ℝ → ℂ) =ᵐ[volume] hyperbolaAction R g f
  /-- The orbit maps are continuous. -/
  continuous_orbit (f : H) : Continuous fun g ↦ U g f

variable {R : ℂ} {U V : ContRepresentation ℂ ISO11 H}

/-- Agreement with the formula of the hyperbola model determines the representation. -/
private theorem eq_of_ae_eq (hU : ∀ g f, (U g f : ℝ → ℂ) =ᵐ[volume] hyperbolaAction R g f)
    (hV : ∀ g f, (V g f : ℝ → ℂ) =ᵐ[volume] hyperbolaAction R g f) : U = V := by
  rw [hyperbolaAction_eq_multiplierAction] at hU hV
  exact multiplierRep_unique hU hV

/-- A realization of the hyperbola model is unique. -/
theorem IsHyperbolaRealization.unique (hU : IsHyperbolaRealization R U)
    (hV : IsHyperbolaRealization R V) : U = V :=
  eq_of_ae_eq hU.ae_eq hV.ae_eq

/-- If a representation on `L²(ℝ)` agrees with the hyperbola model, then `Re R = 0`. -/
private theorem re_eq_zero_of_ae_eq
    (hU : ∀ g f, (U g f : ℝ → ℂ) =ᵐ[volume] hyperbolaAction R g f) : R.re = 0 := by
  by_contra hR
  -- The translation by `(-Re R, 0)` has the unbounded multiplier `m` of modulus
  -- `e^{(Re R)² cosh θ}`, and the inverse translation has the square-integrable multiplier `m⁻¹`.
  let g : ISO11 := ⟨(-R.re, 0), 0⟩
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
    rw [sub_zero] at hcocycle
    rw [h, hyperbolaAction_apply, sub_zero, h', ← hcocycle]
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
  exact eq_of_ae_eq hV' hU ▸ hV

/-- The operators of the hyperbola model have strongly continuous orbits on `L²(ℝ)`. -/
private theorem continuous_orbit_of_ae_eq
    (hU : ∀ g f, (U g f : ℝ → ℂ) =ᵐ[volume] hyperbolaAction R g f) (f : H) :
    Continuous fun g ↦ U g f := by
  have hR := re_eq_zero_of_ae_eq hU
  -- Boosts translate the argument, which is strongly continuous.
  have hboost : Continuous fun g : ISO11 ↦ U ⟨0, g.s⟩ f := by
    have hshift : Continuous fun g : ISO11 ↦ translateLp volume 2 (-g.s) f :=
      (continuous_translateLp ENNReal.ofNat_ne_top f).comp continuous_s.neg
    refine hshift.congr fun g ↦ Lp.ext ?_
    filter_upwards [hU ⟨0, g.s⟩ f, coeFn_translateLp (-g.s) f] with θ h h'
    rw [h, hyperbolaAction_boost, h', Function.comp_apply, sub_eq_add_neg]
  -- Translations multiply by a continuous function of modulus one.
  have htrans (h : H) : Continuous fun g : ISO11 ↦ U ⟨g.a, 0⟩ h := by
    have hae (g : ISO11) : (U ⟨g.a, 0⟩ h : ℝ → ℂ) =ᵐ[volume]
        fun θ ↦ hyperbolaMultiplier R ⟨g.a, 0⟩ θ * h θ :=
      (hU _ h).trans (.of_forall fun θ ↦ by rw [hyperbolaAction_apply, sub_zero])
    have hmem (g : ISO11) := (Lp.memLp (U ⟨g.a, 0⟩ h)).ae_eq (hae g)
    refine continuous_iff_continuousAt.2 fun g₀ ↦ ?_
    refine (tendsto_toLp_of_ae_tendsto_of_norm_le ENNReal.ofNat_ne_top hmem (hae g₀)
      (fun g ↦ .of_forall fun θ ↦ ?_) (.of_forall fun θ ↦ ?_)).congr
      fun g ↦ Lp.ext ((hmem g).coeFn_toLp.trans (hae g).symm)
    · simp only [norm_mul, norm_hyperbolaMultiplier_of_re_eq_zero hR, le_refl]
    · have hc : Continuous fun g : ISO11 ↦ hyperbolaMultiplier R ⟨g.a, 0⟩ θ := by
        simp only [hyperbolaMultiplier_def]
        fun_prop
      exact (hc.mul continuous_const).tendsto g₀
  have hsplit : (fun g ↦ U g f) = fun g : ISO11 ↦ U ⟨g.a, 0⟩ (U ⟨0, g.s⟩ f) := funext fun g ↦ by
    rw [← mul_apply_eq_comp, ← map_mul, mk_zero_mul_zero_mk]
  rw [hsplit]
  refine continuous_iff_continuousAt.2 fun g₀ ↦ tendsto_iff_dist_tendsto_zero.2 ?_
  have hlim := (tendsto_iff_dist_tendsto_zero.1 (hboost.tendsto g₀)).add
    (tendsto_iff_dist_tendsto_zero.1 ((htrans (U ⟨0, g₀.s⟩ f)).tendsto g₀))
  rw [add_zero] at hlim
  refine squeeze_zero (fun _ ↦ dist_nonneg) (fun g ↦ ?_) hlim
  rw [← ((isUnitary_of_ae_eq hU).isometry ⟨g.a, 0⟩).dist_eq (U ⟨0, g.s⟩ f)]
  exact dist_triangle _ _ _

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
