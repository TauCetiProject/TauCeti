/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Statistics.Bayes.EvidenceLowerBound.Basic
import Mathlib.Probability.Independence.InfinitePi
import TauCeti.Probability.ImportanceSampling.Log
import TauCeti.Probability.Moments.Sample.Mean
import TauCeti.Probability.ProductMeasure

/-!
# The importance-weighted bounds increase to the log-evidence

Let `p` be a measure on the latent space (the model at a fixed observation) and `q` a
probability measure with `log (dp/dq)` integrable under `q`. The importance-weighted bound
`L_k = E log M_k` (`MeasureTheory.Measure.iwElbo`) is the expectation of the logarithm of the
average `M_k` of the importance weights `w = dp/dq` of `k` independent samples of `q`.

* `log M_k` is integrable (`TauCeti.integrable_log_isEstimator_one`), since
  `|log M_k| ≤ ∑_{i<k} |log w(zᵢ)| + log k`.
* For finite `p`, `q ≪ p` and `k ≥ 1`, `E log M_k ≤ log p(Z)`
  (`TauCeti.integral_log_isEstimator_one_le_log`), so `L_k ≤ log p(Z)`
  (`MeasureTheory.Measure.iwElbo_le_log`).

These two results only use that each sample has law `q`; the samples need not be independent.
* For σ-finite `p` and `q ≪ p`, `k ↦ L_k` is monotone on `k ≥ 1`
  (`MeasureTheory.Measure.monotoneOn_iwElbo`): averaging more weights never makes the bound
  worse.
* For finite `p` with `p ≪ q` and `q ≪ p`, `L_k → log p(Z)` as `k → ∞`
  (`MeasureTheory.Measure.tendsto_iwElbo`). This is the case `∫ w dq = p(Z)` of
  `TauCeti.tendsto_integral_log_isEstimator_one`, which needs only `q ≪ p` and gives the limit
  `log ∫ w dq`, the logarithm of the mass of the part of `p` that `q` sees.

For σ-finite `p`, the hypothesis `q ≪ p` makes the weights positive almost surely
(`TauCeti.ae_forall_isWeight_pos`); without it a weight can vanish
with positive probability and the junk value `Real.log 0 = 0` breaks both inequalities (for `q`
uniform on `{0, 1}` and `p` the point mass at `1`, `L_1 = (1/2) log 2 > 0 = log p(Z)` and
`L_2 = (1/4) log 2 < L_1`).

The upper bound is Jensen's inequality for the logarithm on the positive reals,
`E log M_k ≤ log E M_k`, together with `E M_k = ∫ w dq ≤ p(Z)`; `p ≪ q` is not assumed.
Monotonicity is Jensen's inequality for the logarithm: `M_(k+1)` is the average of the `k + 1`
leave-one-out averages of `k` weights, each of which has the law of `M_k` because a transposition
of coordinates preserves the product measure.

Burda, Grosse and Salakhutdinov state the convergence for a bounded weight. As printed that is
false: for `q` uniform on `{0, 1}` and `w = (0, 2)`, every `M_k` vanishes with positive
probability. The hypotheses here, positivity of the weight (`q ≪ p`) and integrability of its
logarithm, are those under which the convergence is proved.

## References

* Yuri Burda, Roger Grosse and Ruslan Salakhutdinov, *Importance weighted autoencoders*,
  ICLR 2016; arXiv:1509.00519, Theorem 1, eq. (10), p. 4, proof in Appendix A, parts 1 to 3,
  p. 10.
-/

public section

open MeasureTheory ProbabilityTheory Finset TauCeti Filter
open scoped ENNReal Topology

namespace MeasureTheory.Measure

variable {Z : Type*} {mZ : MeasurableSpace Z} {p q : Measure Z} [IsProbabilityMeasure q]

/-- **The importance-weighted bounds lie below the log-evidence.** For a finite `p` and a
probability measure `q ≪ p` with `log (dp/dq)` integrable under `q`, every importance-weighted
bound `L_k` with `k ≥ 1` is at most `log p(Z)`. The proposal need not dominate `p`. -/
theorem iwElbo_le_log [IsFiniteMeasure p] (hqp : q ≪ p)
    (hlog : Integrable (fun z ↦ Real.log (isWeight p q z)) q) {k : ℕ} (hk : 1 ≤ k) :
    iwElbo p q k ≤ Real.log (p.real Set.univ) :=
  (iwElbo_def p q k).trans_le <| TauCeti.integral_log_isEstimator_one_le_log hqp
    (fun i ↦ (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ q) i).hasLaw) hlog hk

/-- Summing, over `j ≤ k`, the sums of `k` of the reals `x 0, …, x k` that leave out `x j` counts
each `x i` exactly `k` times. The sum leaving out `x j` is written as the sum of the first `k`
values permuted by the transposition of `j` and `k`. -/
private theorem sum_sum_swap_eq (x : ℕ → ℝ) (k : ℕ) :
    ∑ j ∈ range (k + 1), ∑ i ∈ range k, x (Equiv.swap j k i) = k * ∑ i ∈ range (k + 1), x i := by
  -- The `k` values other than `x j` have sum `∑_{i ≤ k} x i - x j`.
  have hsum (j : ℕ) (hj : j ∈ range (k + 1)) :
      ∑ i ∈ range k, x (Equiv.swap j k i) = ∑ i ∈ range (k + 1), x i - x j := by
    have h := Equiv.Perm.sum_comp (Equiv.swap j k) (range (k + 1)) x fun a ha ↦ ?_
    · rw [sum_range_succ, Equiv.swap_apply_right] at h
      linarith
    · have := (Equiv.swap_apply_ne_self_iff.1 ha).2
      simp only [Finset.mem_coe, mem_range] at hj ⊢
      omega
  rw [Finset.sum_congr rfl hsum, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul]
  push_cast
  ring

omit [IsProbabilityMeasure q] in
/-- Pointwise Jensen inequality for the leave-one-out averages: where the weights are positive,
the average of the logarithms of the `k + 1` averages of `k` weights that leave out one of the
first `k + 1` samples is at most the logarithm of the average of all `k + 1` weights. The average
leaving out the sample `j` is written as the average of the first `k` samples permuted by the
transposition of `j` and `k`. -/
private theorem inv_mul_sum_log_isEstimator_swap_le {k : ℕ} (hk : 1 ≤ k) {ω : ℕ → Z}
    (hω : ∀ i, 0 < isWeight p q (ω i)) :
    ((k + 1 : ℕ) : ℝ)⁻¹ * ∑ j ∈ range (k + 1),
        Real.log (isEstimator p q (fun _ ↦ 1) (fun i ω ↦ ω i) k fun i ↦ ω (Equiv.swap j k i)) ≤
      Real.log (isEstimator p q (fun _ ↦ 1) (fun i ω ↦ ω i) (k + 1) ω) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hpos (j : ℕ) :
      0 < isEstimator p q (fun _ ↦ 1) (fun i ω ↦ ω i) k fun i ↦ ω (Equiv.swap j k i) := by
    rw [isEstimator_one]
    exact mul_pos (inv_pos.2 hk0) (sum_pos (fun i _ ↦ hω _) (nonempty_range_iff.2 (by omega)))
  -- Jensen's inequality for the uniform average of the leave-one-out averages.
  have hJ := strictConcaveOn_log_Ioi.concaveOn.le_map_centerMass (t := range (k + 1))
    (w := fun _ ↦ (1 : ℝ))
    (p := fun j ↦ isEstimator p q (fun _ ↦ 1) (fun i (ω : ℕ → Z) ↦ ω i) k
      fun i ↦ ω (Equiv.swap j k i))
    (fun _ _ ↦ zero_le_one) (sum_pos (fun _ _ ↦ zero_lt_one) (nonempty_range_iff.2 k.succ_ne_zero))
    (fun j _ ↦ hpos j)
  simp only [centerMass, sum_const, card_range, nsmul_eq_mul, mul_one, one_mul, smul_eq_mul,
    Function.comp_apply] at hJ
  refine hJ.trans_eq ?_
  -- The leave-one-out averages average to the average of all `k + 1` weights.
  simp only [isEstimator_one, ← mul_sum, sum_sum_swap_eq (fun i ↦ isWeight p q (ω i))]
  rw [inv_mul_cancel_left₀ hk0.ne']

/-- One step of monotonicity: `L_k ≤ L_(k+1)` for `k ≥ 1`. Each leave-one-out average of
`inv_mul_sum_log_isEstimator_swap_le` has the law of `M_k`, since a transposition of the samples
preserves their law, so integrating that inequality gives the claim. -/
private theorem iwElbo_le_iwElbo_succ [SigmaFinite p] (hqp : q ≪ p)
    (hlog : Integrable (fun z ↦ Real.log (isWeight p q z)) q) {k : ℕ} (hk : 1 ≤ k) :
    iwElbo p q k ≤ iwElbo p q (k + 1) := by
  set P := Measure.infinitePi fun _ : ℕ ↦ q
  set M : ℕ → (ℕ → Z) → ℝ := fun n ↦ isEstimator p q (fun _ ↦ 1) (fun i (ω : ℕ → Z) ↦ ω i) n
  have hmp (j : ℕ) : MeasurePreserving (fun (ω : ℕ → Z) i ↦ ω (Equiv.swap j k i)) P P :=
    measurePreserving_infinitePi_comp_of_injective (fun _ : ℕ ↦ q) (Equiv.swap j k).injective
  have hX (i : ℕ) : HasLaw (fun ω : ℕ → Z ↦ ω i) q P :=
    (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ q) i).hasLaw
  have hInt := integrable_log_isEstimator_one hX hlog k
  have hIntj (j : ℕ) : Integrable (fun ω ↦ Real.log (M k fun i ↦ ω (Equiv.swap j k i))) P :=
    (hmp j).hasLaw.integrable_comp hInt
  -- Each leave-one-out average has the law of `M_k`, so the average of their logarithms has
  -- mean `L_k`.
  have hE := integral_inv_mul_sum_comp (fun j ↦ (hmp j).hasLaw) hInt (k + 1)
  rw [inv_mul_cancel₀ (by positivity), one_mul, ← iwElbo_def] at hE
  calc iwElbo p q k = ∫ ω, ((k + 1 : ℕ) : ℝ)⁻¹ *
        ∑ j ∈ range (k + 1), Real.log (M k fun i ↦ ω (Equiv.swap j k i)) ∂P := hE.symm
    _ ≤ ∫ ω, Real.log (M (k + 1) ω) ∂P :=
        integral_mono_ae ((integrable_finsetSum _ fun j _ ↦ hIntj j).const_mul _)
          (integrable_log_isEstimator_one hX hlog (k + 1))
          (by
            filter_upwards [ae_forall_isWeight_pos hqp hX] with ω hω
            exact inv_mul_sum_log_isEstimator_swap_le hk hω)
    _ = iwElbo p q (k + 1) := (iwElbo_def p q (k + 1)).symm

/-- **The importance-weighted bounds increase.** For a σ-finite `p` and a probability measure
`q ≪ p` with `log (dp/dq)` integrable under `q`, the importance-weighted bound `L_k` is monotone
in `k ≥ 1`. The proposal need not dominate `p`. -/
theorem monotoneOn_iwElbo [SigmaFinite p] (hqp : q ≪ p)
    (hlog : Integrable (fun z ↦ Real.log (isWeight p q z)) q) :
    MonotoneOn (iwElbo p q) (Set.Ici 1) :=
  monotoneOn_nat_Ici_of_le_succ fun _ hk ↦ iwElbo_le_iwElbo_succ hqp hlog hk

/-- **The importance-weighted bounds converge to the log-evidence.** For a finite `p` and a
probability measure `q` with `p ≪ q`, `q ≪ p` and `log (dp/dq)` integrable under `q`, the
importance-weighted bound `L_k` tends to `log p(Z)` as `k → ∞`. -/
theorem tendsto_iwElbo [IsFiniteMeasure p] (hpq : p ≪ q) (hqp : q ≪ p)
    (hlog : Integrable (fun z ↦ Real.log (isWeight p q z)) q) :
    Tendsto (iwElbo p q) atTop (𝓝 (Real.log (p.real Set.univ))) := by
  have hX (i : ℕ) : HasLaw (fun ω : ℕ → Z ↦ ω i) q (Measure.infinitePi fun _ ↦ q) :=
    (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ q) i).hasLaw
  have h := TauCeti.tendsto_integral_log_isEstimator_one hqp hX
    (fun _ _ hij ↦ (iIndepFun_infinitePi fun _ ↦ measurable_id).indepFun hij)
    (integrable_isWeight p q) hlog
  simpa only [isWeight_def, Measure.integral_toReal_rnDeriv hpq, ← iwElbo_def] using h

end MeasureTheory.Measure
