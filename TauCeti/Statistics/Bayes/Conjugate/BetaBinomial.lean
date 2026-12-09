/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Binomial
public import TauCeti.Probability.Distributions.Beta.Basic
import TauCeti.Probability.Distributions.Beta.PowerBias
public import TauCeti.Probability.Kernel.Posterior

/-!
# The beta–binomial conjugate update

The beta laws are conjugate to the binomial likelihood. Under the prior `Beta(a, b)` on a success
probability `p`, with positive shapes, and `n` independent trials, the posterior after `k ≤ n`
successes is `Beta(a + k, b + (n - k))`. The statement is an exact identity for Mathlib's
posterior kernel `κ†π` at every `k ≤ n`, the observations of positive marginal probability, not
only for almost every `k`. At `k > n` the marginal mass vanishes and the posterior is not
determined.

The binomial kernel takes a real `p` to `binomial n (Set.projIcc 0 1 _ p)`, so that it is defined
on all of `ℝ`; the beta prior is carried by `(0, 1)`, where the clamping does nothing.

The beta density times the binomial mass is `C(n, k) B(a + k, b + n - k) / B(a, b)` times the
density of `Beta(a + k, b + n - k)`
(`TauCeti.Probability.withDensity_rpow_mul_one_sub_rpow_betaMeasure`), and Bayes' formula at an
atom of the observation (`ProbabilityTheory.posterior_apply_eq_of_withDensity_eq_smul`)
normalizes it.

## Main results

* `TauCeti.posterior_binomial_betaMeasure`: the posterior of a beta prior after `k` successes in
  `n` binomial trials is `Beta(a + k, b + (n - k))`.

## References

* A. Gelman, J. B. Carlin, H. S. Stern, D. B. Dunson, A. Vehtari and D. B. Rubin, *Bayesian Data
  Analysis*, 3rd ed., CRC Press, 2013, §2.4, p. 35.
-/

public section

open MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal ProbabilityTheory

namespace TauCeti

/-- **Beta–binomial conjugacy.** Let `π` be the prior `Beta(a, b)` with positive shapes and let
`κ p` be the binomial law of `n` trials with success probability `p` (clamped to `[0, 1]`). After
`k ≤ n` successes the posterior is `Beta(a + k, b + (n - k))`. -/
theorem posterior_binomial_betaMeasure {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {n : ℕ}
    {π : Measure ℝ} [IsFiniteMeasure π] {κ : Kernel ℝ ℕ} [IsFiniteKernel κ]
    (hπ : π = betaMeasure a b) (hκ : ∀ p, κ p = binomial n (Set.projIcc 0 1 zero_le_one p))
    {k : ℕ} (hk : k ≤ n) :
    (κ†π) k = betaMeasure (a + k) (b + (n - k)) := by
  have hnk : (0 : ℝ) ≤ n - k := sub_nonneg.2 (Nat.cast_le.2 hk)
  have hak : 0 < a + k := by positivity
  have hbnk : 0 < b + (n - k) := by positivity
  have := isProbabilityMeasureBeta hak hbnk
  refine posterior_apply_eq_of_withDensity_eq_smul
    (c := ENNReal.ofReal (n.choose k) *
      ENNReal.ofReal (beta (a + k) (b + (n - k)) / beta a b))
    (mul_ne_zero (by simpa using (Nat.choose_pos hk).ne')
      (by simpa using div_pos (beta_pos hak hbnk) (beta_pos ha hb))) ?_
  -- On `(0, 1)` the likelihood of `k` is `C(n, k) p ^ k (1 - p) ^ (n - k)`.
  have hlik : (fun p ↦ κ p {k}) =ᵐ[betaMeasure a b]
      ENNReal.ofReal (n.choose k) •
        fun p ↦ ENNReal.ofReal (p ^ (k : ℝ) * (1 - p) ^ ((n : ℝ) - k)) := by
    filter_upwards [ae_mem_Ioo_betaMeasure a b] with p hp
    rw [Pi.smul_apply, smul_eq_mul, hκ, binomial_singleton,
      Set.projIcc_of_mem zero_le_one ⟨hp.1.le, hp.2.le⟩, mul_assoc,
      ENNReal.ofReal_mul (Nat.cast_nonneg _), ← Nat.cast_sub hk, Real.rpow_natCast,
      Real.rpow_natCast]
  rw [hπ, withDensity_congr_ae hlik, withDensity_smul' _ _ ENNReal.ofReal_ne_top,
    withDensity_rpow_mul_one_sub_rpow_betaMeasure hak hbnk, smul_smul]

end TauCeti
