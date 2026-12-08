/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Continuous.LeftRegular.Basic
public import TauCeti.RepresentationTheory.Multiplier.StrongContinuity
import Mathlib.Analysis.Real.Sqrt

/-!
# Regular and quasi-regular representations as multipliers

The nonnegative square root of a pointwise cocycle for the densities of the translates of a
measure gives the unitary quasi-regular representation. Joint continuity of the densities
gives strong continuity. For measure-preserving actions, the constant multiplier `1` gives
the Koopman representation, hence the left regular representation for left translations.

These are the regular and quasi-regular models of Vilenkin–Klimyk,
*Representation of Lie Groups and Special Functions*, vol. 1, §2.1.6, Examples 1–2.
-/

public noncomputable section

open Function MeasureTheory
open scoped ENNReal NNReal

namespace TauCeti

variable {G X : Type*}

/-- The multiplier for the quasi-regular representation is the nonnegative square root of the
translated measure's density. -/
def quasiRegularCocycle (𝕜 : Type*) [RCLike 𝕜] (ρ : G → X → ℝ≥0) (g : G) (x : X) : 𝕜 :=
  ((NNReal.sqrt (ρ g x) : ℝ) : 𝕜)

/-- The quasi-regular multiplier at a point. -/
theorem quasiRegularCocycle_apply (𝕜 : Type*) [RCLike 𝕜] (ρ : G → X → ℝ≥0) (g : G) (x : X) :
    quasiRegularCocycle 𝕜 ρ g x = ((NNReal.sqrt (ρ g x) : ℝ) : 𝕜) :=
  (rfl)

/-- The squared modulus of the quasi-regular multiplier recovers the density. -/
@[simp]
theorem sq_eNorm_quasiRegularCocycle (𝕜 : Type*) [RCLike 𝕜] (ρ : G → X → ℝ≥0) (g : G) (x : X) :
    ‖quasiRegularCocycle 𝕜 ρ g x‖ₑ ^ 2 = (ρ g x : ℝ≥0∞) := by
  rw [← ofReal_norm, quasiRegularCocycle_apply, RCLike.norm_ofReal, abs_of_nonneg (by positivity),
    ← ENNReal.ofReal_pow (by positivity), ← NNReal.coe_pow, NNReal.sq_sqrt,
    ENNReal.ofReal_coe_nnreal]

variable [Group G] [MulAction G X]

/-- The square root of a nonnegative multiplier cocycle is a multiplier cocycle. -/
theorem IsMultiplierCocycle.quasiRegularCocycle {ρ : G → X → ℝ≥0}
    (hρ : IsMultiplierCocycle ρ) (𝕜 : Type*) [RCLike 𝕜] :
    IsMultiplierCocycle (quasiRegularCocycle 𝕜 ρ) := by
  refine .mk' (fun x ↦ ?_) (fun g h x ↦ ?_)
  · simp [quasiRegularCocycle_apply, hρ.apply_one]
  · simp only [quasiRegularCocycle_apply, hρ.apply_mul, NNReal.sqrt_mul, NNReal.coe_mul,
      RCLike.ofReal_mul]

/-- The quasi-regular representation realizes the square-root multiplier and is unitary. -/
theorem multiplierRep_quasiRegular_spec {𝕜 : Type*} [RCLike 𝕜] [MeasurableSpace X]
    [MeasurableConstSMul G X] {μ : Measure X} {ρ : G → X → ℝ≥0}
    (hρc : IsMultiplierCocycle ρ) (hρm : ∀ g, AEMeasurable (ρ g) μ)
    (hρ : μ.IsQuasiInvariantWith (fun g x ↦ (ρ g x : ℝ≥0∞))) :
    (∀ g f, (multiplierRep μ (quasiRegularCocycle 𝕜 ρ) g f : X → 𝕜) =ᵐ[μ]
      multiplierAction (quasiRegularCocycle 𝕜 ρ) g f) ∧
    (multiplierRep μ (quasiRegularCocycle 𝕜 ρ)).IsUnitary := by
  refine multiplierRep_spec (hρc.quasiRegularCocycle 𝕜) (fun g ↦ ?_) hρ
    (fun g ↦ Filter.Eventually.of_forall (sq_eNorm_quasiRegularCocycle 𝕜 ρ g))
  exact RCLike.continuous_ofReal.measurable.comp_aemeasurable <|
    (continuous_subtypeVal.comp NNReal.continuous_sqrt).measurable.comp_aemeasurable (hρm g)

/-- The quasi-regular representation for a jointly continuous pointwise density cocycle is
strongly continuous. -/
theorem continuous_multiplierRep_quasiRegular_apply {𝕜 : Type*} [RCLike 𝕜]
    [TopologicalSpace G] [ContinuousInv G] [TopologicalSpace X] [R1Space X]
    [WeaklyLocallyCompactSpace X] [MeasurableSpace X] [BorelSpace X] [ContinuousSMul G X]
    {μ : Measure X} [IsFiniteMeasureOnCompacts μ] [μ.InnerRegularCompactLTTop] {ρ : G → X → ℝ≥0}
    (hρc : IsMultiplierCocycle ρ) (hcont : Continuous (uncurry ρ))
    (hρ : μ.IsQuasiInvariantWith (fun g x ↦ (ρ g x : ℝ≥0∞))) (v : Lp 𝕜 2 μ) :
    Continuous fun g ↦ multiplierRep μ (quasiRegularCocycle 𝕜 ρ) g v := by
  refine continuous_multiplierRep_apply (hρc.quasiRegularCocycle 𝕜) ?_ hρ
    (fun g ↦ Filter.Eventually.of_forall (sq_eNorm_quasiRegularCocycle 𝕜 ρ g)) v
  exact RCLike.continuous_ofReal.comp (continuous_subtypeVal.comp
    (NNReal.continuous_sqrt.comp hcont))

/-- For a measure-preserving action, the multiplier `1` gives the Koopman representation
on `L²`. -/
theorem multiplierRep_one_eq_lpKoopman {𝕜 : Type*} [NormedField 𝕜] [MeasurableSpace X]
    {μ : Measure X} (hμ : ∀ g : G, MeasurePreserving (g • ·) μ μ) :
    multiplierRep μ (1 : G → X → 𝕜) = lpKoopman 𝕜 𝕜 2 μ hμ :=
  multiplierRep_eq fun g f ↦ by
    filter_upwards [coeFn_lpKoopman (𝕜 := 𝕜) (hμ := hμ) g f] with x hx
    simpa only [multiplierAction_apply, Pi.one_apply, one_mul] using hx

/-- For a left-invariant measure on a group, the multiplier `1` gives the left regular
representation on `L²`. -/
theorem multiplierRep_one_eq_leftRegular {H 𝕜 : Type*} [Group H] [MeasurableSpace H]
    [MeasurableMul H] [NormedField 𝕜] (ν : Measure H) [ν.IsMulLeftInvariant] :
    multiplierRep ν (1 : H → H → 𝕜) = ν.leftRegular 𝕜 𝕜 2 := by
  rw [ν.leftRegular_eq_lpKoopman]
  exact multiplierRep_one_eq_lpKoopman (measurePreserving_mul_left ν)

end TauCeti
