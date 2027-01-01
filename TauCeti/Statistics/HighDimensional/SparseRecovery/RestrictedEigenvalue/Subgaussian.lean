/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Moments.SubGaussian
public import TauCeti.Statistics.HighDimensional.SparseRecovery.RestrictedEigenvalue.Basic
import TauCeti.Statistics.HighDimensional.SparseRecovery.RestrictedEigenvalue.OfRIP
import TauCeti.Statistics.HighDimensional.SparseRecovery.SubgaussianDesign

/-!
# Restricted eigenvalues of sub-Gaussian designs

Let the `n × p` design `X` have independent entries, each sub-Gaussian with variance proxy `K²`
and of second moment `1`. Once `n ≥ C s log (e p / s)`, `s ≤ p`, the restricted eigenvalue
condition holds with the constant `κ₀ = ((2/3)(1/√2 - √6/4))² ≈ 0.003989` on the cones
`‖δ_{Sᶜ}‖₁ ≤ 3 ‖δ_S‖₁` of all sets `S` of at most `s` coordinates simultaneously, except on an
event of probability at most `2 exp (-c n)`, for constants `C, c > 0` depending only on `K`. This
is the design condition under which the lasso attains its fast rates.

The proof applies the deterministic implication `Matrix.hasRestrictedEigenvalue_of_rip` on the
event that `n^{-1/2} X` has the restricted isometry property of order `37 s` with constant `1/2`.

## Main results

* `TauCeti.hasRestrictedEigenvalue_of_subgaussian`: the restricted eigenvalue condition with
  constant `κ₀`, for all sets of at most `s` coordinates at once, with probability at least
  `1 - 2 exp (-c n)`.

## References

* S. Foucart and H. Rauhut, *A Mathematical Introduction to Compressive Sensing*, Birkhäuser,
  2013, Thm 9.2 (p. 273), for the restricted isometry property, and Lemma 6.10 and the proof of
  Thm 6.9 (p. 142), for the block argument on the cone.
-/

public section

open MeasureTheory ProbabilityTheory Real Matrix
open scoped NNReal

namespace TauCeti

/-- **Restricted eigenvalues of sub-Gaussian designs.** There are constants `C, c > 0` depending
only on `K` such that, if the design `X` has independent entries, each sub-Gaussian with variance
proxy `K²` and of second moment `1`, `s ≤ p` and `C s log (e p / s) ≤ n`, then with probability at
least `1 - 2 exp (-c n)` the restricted eigenvalue condition with constant
`((2/3)(1/√2 - √6/4))²` holds on the cone `‖δ_{Sᶜ}‖₁ ≤ 3 ‖δ_S‖₁` for every set `S` of at most `s`
coordinates. -/
theorem hasRestrictedEigenvalue_of_subgaussian (K : ℝ≥0) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (n p s : ℕ)
        (X : Ω → Matrix (Fin n) (Fin p) ℝ),
        iIndepFun (fun ij : Fin n × Fin p ↦ fun ω ↦ X ω ij.1 ij.2) μ →
        (∀ i j, HasSubgaussianMGF (fun ω ↦ X ω i j) (K ^ 2) μ) →
        (∀ i j, ∫ ω, X ω i j ^ 2 ∂μ = 1) →
        s ≤ p → C * s * log (exp 1 * p / s) ≤ n →
        1 - 2 * exp (-c * n) ≤ μ.real {ω | ∀ S : Finset (Fin p), S.card ≤ s →
          HasRestrictedEigenvalue (X ω) S 3 (((2 / 3) * (1 / √2 - √6 / 4)) ^ 2)} := by
  obtain ⟨C, c, hC, hc, hrip⟩ := rip_mul_of_subgaussian K 37 (δ := 1 / 2) (by norm_num)
  refine ⟨C, c, hC, hc, fun μ n p s X hindep hsub hvar hsp hn ↦ ?_⟩
  have : IsProbabilityMeasure μ := hindep.isProbabilityMeasure
  refine (hrip μ n p s X hindep hsub hvar hsp hn).trans
    (measureReal_mono (fun ω hω S hS ↦ ?_) (measure_ne_top _ _))
  exact hasRestrictedEigenvalue_of_rip (X ω) (hω.mono (Nat.mul_le_mul_left 37 hS) le_rfl)

end TauCeti
