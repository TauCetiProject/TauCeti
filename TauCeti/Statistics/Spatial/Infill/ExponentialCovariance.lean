/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.RandomField.GaussianField.Law
public import TauCeti.Statistics.Spatial.Infill.Microergodic
import TauCeti.Analysis.PositiveDefinite.CompletelyMonotone
import TauCeti.Analysis.PositiveDefinite.RealValued
import TauCeti.Statistics.Spatial.Infill.SlopeOrthogonality

/-!
# Exponential covariances on an interval

The exponential covariance `σ² exp (-α |t|)` on the line has variance `σ²` and one-sided derivative
`-σ² α` at `0`. Two stationary Gaussian laws with exponential covariances and different products
`σ² α` are mutually singular on every index set that contains an interval of positive length. A
single path thus distinguishes any given pair with different products almost surely. This is
microergodicity of `σ² α` for the family with parameters mean, variance and decay rate.

## Main results

* `TauCeti.gaussianFieldLaw_exponential_mutuallySingular`: the laws are mutually singular when
  `σ₀² α₀ ≠ σ₁² α₁`.
* `TauCeti.isMicroergodic_exponentialCovariance`: `σ² α` is microergodic.

## References

* B. Braams stated `gaussianFieldLaw_exponential` without proof in
  `MSSS/Geostatistics/Equivalence.lean` of `lean-MSSS`. We prove its orthogonality part here.
* M. L. Stein, *Interpolation of Spatial Data: Some Theory for Kriging*, Springer Series in
  Statistics, Springer, 1999, §4.2, p. 122, and §6.2, p. 163.
* H. Zhang, Inconsistent estimation and asymptotically equal interpolations in model-based
  geostatistics, *Journal of the American Statistical Association* 99 (2004), 250–261, p. 252.
-/

public section

open MeasureTheory Set
open scoped NNReal

namespace TauCeti

/-- **Exponential covariances with different `σ² α` give orthogonal laws.** Let `S` be a set of real
numbers that contains an interval of positive length. If `σ₀² α₀ ≠ σ₁² α₁`, the Gaussian laws on
`S → ℝ` with constant means `m₀`, `m₁` and covariances `σⱼ² exp (-αⱼ |s - t|)`, `σⱼ², αⱼ ≥ 0`, are
mutually singular. -/
theorem gaussianFieldLaw_exponential_mutuallySingular {S : Set ℝ} {a b : ℝ} (hab : a < b)
    (hS : Icc a b ⊆ S) (m₀ m₁ : ℝ) {σsq₀ σsq₁ α₀ α₁ : ℝ} (hσ₀ : 0 ≤ σsq₀) (hσ₁ : 0 ≤ σsq₁)
    (hα₀ : 0 ≤ α₀) (hα₁ : 0 ≤ α₁) (hne : σsq₀ * α₀ ≠ σsq₁ * α₁) :
    gaussianFieldLaw (D := S) (fun _ ↦ m₀) (fun s t ↦ σsq₀ * Real.exp (-α₀ * |(s : ℝ) - t|)) ⟂ₘ
      gaussianFieldLaw (D := S) (fun _ ↦ m₁)
        (fun s t ↦ σsq₁ * Real.exp (-α₁ * |(s : ℝ) - t|)) := by
  have hder (σsq α : ℝ) :
      derivWithin (fun t ↦ σsq * Real.exp (-α * t)) (Ici 0) 0 = -(σsq * α) := by
    have h := ((hasDerivAt_id (0 : ℝ)).const_mul (-α)).exp.const_mul σsq
    simpa using h.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ici 0)
  have hK {σsq α : ℝ} (hσ : 0 ≤ σsq) (hα : 0 ≤ α) :
      (Matrix.of fun s t : ℝ ↦ σsq * Real.exp (-α * |s - t|)).PosSemidef := by
    convert (isPositiveDefiniteSub_ofReal_iff_posSemidef.mp
      (isPositiveDefiniteSub_exp_neg_mul_norm (E := ℝ) hα)).smul hσ using 1
    ext s t
    simp
  refine (hK hσ₀ hα₀).gaussianFieldLaw_mutuallySingular_of_derivWithin_ne
    (f₀ := fun t ↦ σsq₀ * Real.exp (-α₀ * t)) (f₁ := fun t ↦ σsq₁ * Real.exp (-α₁ * t))
    (hK hσ₁ hα₁) m₀ m₁ (by fun_prop) (by fun_prop) ?_ hab hS
  rw [hder, hder]
  exact neg_injective.ne hne

/-- **The product `σ² α` is microergodic** for the stationary Gaussian laws with constant mean `m`
and exponential covariance `σ² exp (-α |s - t|)`, with parameter `(m, σ², α)`, on a set `S` of
real numbers that contains an interval of positive length. -/
theorem isMicroergodic_exponentialCovariance {S : Set ℝ} {a b : ℝ} (hab : a < b)
    (hS : Icc a b ⊆ S) :
    IsMicroergodic (fun θ : ℝ × ℝ≥0 × ℝ≥0 ↦ gaussianFieldLaw (D := S) (fun _ ↦ θ.1)
      fun s t ↦ θ.2.1 * Real.exp (-θ.2.2 * |(s : ℝ) - t|)) fun θ ↦ θ.2.1 * θ.2.2 :=
  isMicroergodic_iff.2 fun _ _ h ↦ gaussianFieldLaw_exponential_mutuallySingular hab hS _ _
    (NNReal.coe_nonneg _) (NNReal.coe_nonneg _) (NNReal.coe_nonneg _) (NNReal.coe_nonneg _)
    (by exact_mod_cast h)

end TauCeti
