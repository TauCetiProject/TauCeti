/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Statistics.Bayes.EvidenceLowerBound.Basic
import Mathlib.Probability.Independence.InfinitePi
import TauCeti.Analysis.Convex.Integral
import TauCeti.Probability.HasLaw
import TauCeti.Probability.ImportanceSampling.Log
import TauCeti.Probability.Moments.Sample.Mean
import TauCeti.Probability.ProductMeasure

/-!
# The importance-weighted bounds increase and lie below the log-evidence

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
  worse. If the weight is not `q`-almost everywhere constant, `k ↦ L_k` is strictly increasing
  on `k ≥ 1` (`MeasureTheory.Measure.strictMonoOn_iwElbo_of_not_ae_eq_const`).
* For finite `p`, `q ≪ p` and `k ≥ 1`, `L_k = log p(Z)` exactly when `q` is the posterior
  `(p Z)⁻¹ • p` (`MeasureTheory.Measure.iwElbo_eq_log_iff`); `p ≪ q` is not assumed. If
  moreover `p ≪ q` and `q` is not the posterior, `k ↦ L_k` is strictly increasing on `k ≥ 1`
  (`MeasureTheory.Measure.strictMonoOn_iwElbo`).

The weight of the posterior is the evidence `p(Z)` almost everywhere
(`MeasureTheory.Measure.isWeight_ae_eq_of_eq_inv_smul`), and when `p ≪ q` a weight that is almost
everywhere constant makes `q` the posterior
(`MeasureTheory.Measure.eq_inv_smul_of_isWeight_ae_eq`). Without `p ≪ q` a constant weight does
not: for `q = δ₀` and `p = δ₀ + δ₁` on `{0, 1}` the weight is `1`, every `L_k` is `0 < log 2`, and
the bounds are constant although `q` is not the posterior.

For σ-finite `p`, the hypothesis `q ≪ p` makes the weights positive almost surely
(`TauCeti.ae_forall_isWeight_pos`); without it a weight can vanish
with positive probability and the junk value `Real.log 0 = 0` breaks both inequalities (for `q`
uniform on `{0, 1}` and `p` the point mass at `1`, `L_1 = (1/2) log 2 > 0 = log p(Z)` and
`L_2 = (1/4) log 2 < L_1`).

The upper bound is Jensen's inequality for the logarithm on the positive reals,
`E log M_k ≤ log E M_k`, together with `E M_k = ∫ w dq ≤ p(Z)`; `p ≪ q` is not assumed.
Monotonicity is Jensen's inequality for the logarithm: `M_(k+1)` is the average of the `k + 1`
leave-one-out averages of `k` weights, each of which has the law of `M_k` because a transposition
of coordinates preserves the product measure. Where the samples `0` and `k` have different
weights, the averages leaving each of them out differ, and strict concavity of the logarithm makes
the inequality strict; two independent samples have different weights with positive probability
unless the weight is almost everywhere constant. Equality `L_k = log p(Z)` forces equality in
`L_k ≤ log ∫ w dq ≤ log p(Z)`, so `∫ w dq = p(Z)`, the singular part of `p` with respect to `q`
vanishes and `p ≪ q`; were `q` not the posterior, the weight would not be constant and
`L_k < L_(k+1) ≤ log p(Z)`.

## References

* Yuri Burda, Roger Grosse and Ruslan Salakhutdinov, *Importance weighted autoencoders*,
  ICLR 2016; arXiv:1509.00519, Theorem 1, eq. (10), p. 4, proof in Appendix A, parts 1 and 2,
  p. 10.
-/

public section

open MeasureTheory ProbabilityTheory Finset TauCeti
open scoped ENNReal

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

/-- The `k` of the reals `x 0, …, x k` other than `x j`, written as the first `k` values permuted
by the transposition of `j` and `k`, have sum `∑_{i ≤ k} x i - x j`. -/
private theorem sum_range_swap_eq_sub (x : ℕ → ℝ) {j k : ℕ} (hj : j ∈ range (k + 1)) :
    ∑ i ∈ range k, x (Equiv.swap j k i) = ∑ i ∈ range (k + 1), x i - x j := by
  have h := Equiv.Perm.sum_comp (Equiv.swap j k) (range (k + 1)) x fun a ha ↦ ?_
  · rw [sum_range_succ, Equiv.swap_apply_right] at h
    linarith
  · have := (Equiv.swap_apply_ne_self_iff.1 ha).2
    simp only [Finset.mem_coe, mem_range] at hj ⊢
    omega

/-- Summing, over `j ≤ k`, the sums of `k` of the reals `x 0, …, x k` that leave out `x j` counts
each `x i` exactly `k` times. -/
private theorem sum_sum_swap_eq (x : ℕ → ℝ) (k : ℕ) :
    ∑ j ∈ range (k + 1), ∑ i ∈ range k, x (Equiv.swap j k i) = k * ∑ i ∈ range (k + 1), x i := by
  rw [Finset.sum_congr rfl fun j hj ↦ sum_range_swap_eq_sub x hj, sum_sub_distrib, sum_const,
    card_range, nsmul_eq_mul]
  push_cast
  ring

omit [IsProbabilityMeasure q] in
/-- The uniform average of the `k + 1` leave-one-out averages of `k` of the first `k + 1` weights
is the average of all `k + 1` weights. The average leaving out the sample `j` is written as the
average of the first `k` samples permuted by the transposition of `j` and `k`. -/
private theorem sum_smul_isEstimator_swap {k : ℕ} (hk : 1 ≤ k) (ω : ℕ → Z) :
    ∑ j ∈ range (k + 1), ((k + 1 : ℕ) : ℝ)⁻¹ •
        isEstimator p q (fun _ ↦ 1) (fun i ω ↦ ω i) k (fun i ↦ ω (Equiv.swap j k i)) =
      isEstimator p q (fun _ ↦ 1) (fun i ω ↦ ω i) (k + 1) ω := by
  have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  simp only [isEstimator_one, smul_eq_mul, ← mul_sum, sum_sum_swap_eq (fun i ↦ isWeight p q (ω i))]
  rw [inv_mul_cancel_left₀ hk0]

/-- The uniform weights `(k + 1)⁻¹` on the first `k + 1` indices sum to `1`. -/
private theorem sum_inv_card_range_succ (k : ℕ) :
    ∑ _j ∈ range (k + 1), ((k + 1 : ℕ) : ℝ)⁻¹ = 1 := by
  rw [sum_const, card_range, nsmul_eq_mul]
  exact mul_inv_cancel₀ (by positivity)

omit [IsProbabilityMeasure q] in
/-- Where the weights are positive, each leave-one-out average of `k ≥ 1` weights is positive. -/
private theorem isEstimator_swap_pos {k : ℕ} (hk : 1 ≤ k) {ω : ℕ → Z}
    (hω : ∀ i, 0 < isWeight p q (ω i)) (j : ℕ) :
    0 < isEstimator p q (fun _ ↦ 1) (fun i ω ↦ ω i) k fun i ↦ ω (Equiv.swap j k i) := by
  rw [isEstimator_one]
  exact mul_pos (inv_pos.2 (by exact_mod_cast hk))
    (sum_pos (fun i _ ↦ hω _) (nonempty_range_iff.2 (by omega)))

omit [IsProbabilityMeasure q] in
/-- Pointwise Jensen inequality for the leave-one-out averages: where the weights are positive,
the average of the logarithms of the `k + 1` averages of `k` weights that leave out one of the
first `k + 1` samples is at most the logarithm of the average of all `k + 1` weights. -/
private theorem inv_mul_sum_log_isEstimator_swap_le {k : ℕ} (hk : 1 ≤ k) {ω : ℕ → Z}
    (hω : ∀ i, 0 < isWeight p q (ω i)) :
    ((k + 1 : ℕ) : ℝ)⁻¹ * ∑ j ∈ range (k + 1),
        Real.log (isEstimator p q (fun _ ↦ 1) (fun i ω ↦ ω i) k fun i ↦ ω (Equiv.swap j k i)) ≤
      Real.log (isEstimator p q (fun _ ↦ 1) (fun i ω ↦ ω i) (k + 1) ω) := by
  rw [← sum_smul_isEstimator_swap hk, mul_sum]
  exact strictConcaveOn_log_Ioi.concaveOn.le_map_sum (fun _ _ ↦ by positivity)
    (sum_inv_card_range_succ k) fun j _ ↦ isEstimator_swap_pos hk hω j

omit [IsProbabilityMeasure q] in
/-- The strict form of `inv_mul_sum_log_isEstimator_swap_le`: if moreover the samples `0` and `k`
have different weights, the averages leaving out each of them differ and, `log` being strictly
concave, the inequality is strict. -/
private theorem inv_mul_sum_log_isEstimator_swap_lt {k : ℕ} (hk : 1 ≤ k) {ω : ℕ → Z}
    (hω : ∀ i, 0 < isWeight p q (ω i)) (hne : isWeight p q (ω 0) ≠ isWeight p q (ω k)) :
    ((k + 1 : ℕ) : ℝ)⁻¹ * ∑ j ∈ range (k + 1),
        Real.log (isEstimator p q (fun _ ↦ 1) (fun i ω ↦ ω i) k fun i ↦ ω (Equiv.swap j k i)) <
      Real.log (isEstimator p q (fun _ ↦ 1) (fun i ω ↦ ω i) (k + 1) ω) := by
  have hk0 : (k : ℝ)⁻¹ ≠ 0 := inv_ne_zero (by exact_mod_cast (show k ≠ 0 by omega))
  -- The averages leaving out the samples `0` and `k` differ.
  have hdiff : isEstimator p q (fun _ ↦ 1) (fun i ω ↦ ω i) k (fun i ↦ ω (Equiv.swap 0 k i)) ≠
      isEstimator p q (fun _ ↦ 1) (fun i ω ↦ ω i) k (fun i ↦ ω (Equiv.swap k k i)) := by
    simp only [isEstimator_one]
    rw [sum_range_swap_eq_sub (fun i ↦ isWeight p q (ω i)) (by simp),
      sum_range_swap_eq_sub (fun i ↦ isWeight p q (ω i)) (by simp)]
    intro h
    exact hne (by linarith [mul_left_cancel₀ hk0 h])
  rw [← sum_smul_isEstimator_swap hk, mul_sum]
  exact strictConcaveOn_log_Ioi.lt_map_sum (fun _ _ ↦ by positivity) (sum_inv_card_range_succ k)
    (fun j _ ↦ isEstimator_swap_pos hk hω j) ⟨0, by simp, k, by simp, hdiff⟩

/-- The leave-one-out representation of `L_k`: the averages of `k` weights that leave out one of
the first `k + 1` samples each have the law of `M_k`, since a transposition of the
samples preserves their law, so the uniform average of their logarithms is integrable with mean
`L_k`. -/
private theorem integrable_and_iwElbo_eq_integral_swap
    (hlog : Integrable (fun z ↦ Real.log (isWeight p q z)) q) (k : ℕ) :
    Integrable (fun ω : ℕ → Z ↦ ((k + 1 : ℕ) : ℝ)⁻¹ * ∑ j ∈ range (k + 1),
        Real.log (isEstimator p q (fun _ ↦ 1) (fun i ω ↦ ω i) k fun i ↦ ω (Equiv.swap j k i)))
      (Measure.infinitePi fun _ : ℕ ↦ q) ∧
    iwElbo p q k = ∫ ω, ((k + 1 : ℕ) : ℝ)⁻¹ * ∑ j ∈ range (k + 1),
        Real.log (isEstimator p q (fun _ ↦ 1) (fun i ω ↦ ω i) k fun i ↦ ω (Equiv.swap j k i))
      ∂Measure.infinitePi fun _ : ℕ ↦ q := by
  have hmp (j : ℕ) : MeasurePreserving (fun (ω : ℕ → Z) i ↦ ω (Equiv.swap j k i))
      (Measure.infinitePi fun _ : ℕ ↦ q) (Measure.infinitePi fun _ : ℕ ↦ q) :=
    measurePreserving_infinitePi_comp_of_injective (fun _ : ℕ ↦ q) (Equiv.swap j k).injective
  have hInt := integrable_log_isEstimator_one
    (fun i ↦ (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ q) i).hasLaw) hlog k
  refine ⟨(integrable_finsetSum _ fun j _ ↦ (hmp j).hasLaw.integrable_comp hInt).const_mul _, ?_⟩
  have hE := integral_inv_mul_sum_comp (fun j ↦ (hmp j).hasLaw) hInt (k + 1)
  rw [inv_mul_cancel₀ (by positivity), one_mul, ← iwElbo_def] at hE
  exact hE.symm

/-- One step of monotonicity: `L_k ≤ L_(k+1)` for `k ≥ 1`, by integrating
`inv_mul_sum_log_isEstimator_swap_le` against the leave-one-out representation of `L_k`. -/
private theorem iwElbo_le_iwElbo_succ [SigmaFinite p] (hqp : q ≪ p)
    (hlog : Integrable (fun z ↦ Real.log (isWeight p q z)) q) {k : ℕ} (hk : 1 ≤ k) :
    iwElbo p q k ≤ iwElbo p q (k + 1) := by
  have hX (i : ℕ) := (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ q) i).hasLaw
  obtain ⟨hF, hE⟩ := integrable_and_iwElbo_eq_integral_swap hlog k
  rw [hE, iwElbo_def]
  exact integral_mono_ae hF (integrable_log_isEstimator_one hX hlog (k + 1))
    (by
      filter_upwards [ae_forall_isWeight_pos hqp hX] with ω hω
      exact inv_mul_sum_log_isEstimator_swap_le hk hω)

/-- **The importance-weighted bounds increase.** For a σ-finite `p` and a probability measure
`q ≪ p` with `log (dp/dq)` integrable under `q`, the importance-weighted bound `L_k` is monotone
in `k ≥ 1`. The proposal need not dominate `p`. -/
theorem monotoneOn_iwElbo [SigmaFinite p] (hqp : q ≪ p)
    (hlog : Integrable (fun z ↦ Real.log (isWeight p q z)) q) :
    MonotoneOn (iwElbo p q) (Set.Ici 1) :=
  monotoneOn_nat_Ici_of_le_succ fun _ hk ↦ iwElbo_le_iwElbo_succ hqp hlog hk

/-- If the importance weight is not `q`-almost everywhere constant, two distinct samples, being
independent of law `q`, have different weights with positive probability. -/
private theorem infinitePi_setOf_isWeight_ne_ne_zero
    (hw : ∀ c, ¬ isWeight p q =ᵐ[q] fun _ ↦ c) {k : ℕ} (hk : k ≠ 0) :
    Measure.infinitePi (fun _ : ℕ ↦ q) {ω | isWeight p q (ω 0) ≠ isWeight p q (ω k)} ≠ 0 := by
  intro h0
  have hind : IndepFun (fun ω : ℕ → Z ↦ ω 0) (fun ω ↦ ω k) (Measure.infinitePi fun _ ↦ q) :=
    (iIndepFun_infinitePi (X := fun _ z ↦ z) fun _ ↦ measurable_id).indepFun hk.symm
  have hmap : (Measure.infinitePi fun _ : ℕ ↦ q).map (fun ω ↦ (ω 0, ω k)) = q.prod q := by
    rw [hind.map_prod_eq_prod_map_map (measurable_pi_apply _).aemeasurable
      (measurable_pi_apply _).aemeasurable, Measure.infinitePi_map_eval,
      Measure.infinitePi_map_eval]
  -- Almost surely the two weights agree, so for `q`-almost every `x` the weight is `w x` almost
  -- everywhere.
  have hprod : ∀ᵐ z ∂q.prod q, isWeight p q z.1 = isWeight p q z.2 := by
    rw [← hmap, ae_map_iff (by fun_prop)
      (measurableSet_eq_fun (by fun_prop) (by fun_prop))]
    exact measure_eq_zero_iff_ae_notMem.1 h0 |>.mono fun ω hω ↦ not_not.1 hω
  obtain ⟨x, hx⟩ := (Measure.ae_ae_of_ae_prod hprod).exists
  exact hw (isWeight p q x) (hx.mono fun _ hy ↦ hy.symm)

/-- One step of strict increase: `L_k < L_(k+1)` for `k ≥ 1` when the weight is not
`q`-almost everywhere constant. The inequality of `inv_mul_sum_log_isEstimator_swap_le` is strict
on the event that the samples `0` and `k` have different weights, which has positive probability
by `infinitePi_setOf_isWeight_ne_ne_zero`. -/
private theorem iwElbo_lt_iwElbo_succ [SigmaFinite p] (hqp : q ≪ p)
    (hlog : Integrable (fun z ↦ Real.log (isWeight p q z)) q)
    (hw : ∀ c, ¬ isWeight p q =ᵐ[q] fun _ ↦ c) {k : ℕ} (hk : 1 ≤ k) :
    iwElbo p q k < iwElbo p q (k + 1) := by
  have hX (i : ℕ) := (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ q) i).hasLaw
  obtain ⟨hF, hE⟩ := integrable_and_iwElbo_eq_integral_swap hlog k
  have hG := integrable_log_isEstimator_one hX hlog (k + 1)
  rw [hE, iwElbo_def, ← sub_pos, ← integral_sub hG hF]
  refine (integral_pos_iff_support_of_nonneg_ae ?_ (hG.sub hF)).2 ?_
  · filter_upwards [ae_forall_isWeight_pos hqp hX] with ω hω
    exact sub_nonneg.2 (inv_mul_sum_log_isEstimator_swap_le hk hω)
  · refine pos_iff_ne_zero.2 fun h0 ↦ infinitePi_setOf_isWeight_ne_ne_zero hw
      (show k ≠ 0 by omega) (measure_mono_null_ae ?_ h0)
    filter_upwards [ae_forall_isWeight_pos hqp hX] with ω hω hne
    exact (sub_pos.2 (inv_mul_sum_log_isEstimator_swap_lt hk hω hne)).ne'

/-- **The importance-weighted bounds increase strictly when the weight is not constant.** For a
σ-finite `p` and a probability measure `q ≪ p` with `log (dp/dq)` integrable under `q`, if the
weight `dp/dq` is not `q`-almost everywhere constant, the importance-weighted bound `L_k` is
strictly increasing in `k ≥ 1`. The proposal need not dominate `p`. -/
theorem strictMonoOn_iwElbo_of_not_ae_eq_const [SigmaFinite p] (hqp : q ≪ p)
    (hlog : Integrable (fun z ↦ Real.log (isWeight p q z)) q)
    (hw : ∀ c, ¬ isWeight p q =ᵐ[q] fun _ ↦ c) :
    StrictMonoOn (iwElbo p q) (Set.Ici 1) :=
  fun _ ha _ _ hab ↦ Nat.rel_of_forall_rel_succ_of_le_of_lt (· < ·) (f := iwElbo p q)
    (fun _ hn ↦ iwElbo_lt_iwElbo_succ hqp hlog hw hn) ha hab

/-! ### The weight of the posterior -/

/-- The importance weight of the posterior `(p Z)⁻¹ • p` is the evidence: if the probability
measure `q` is the posterior, then `dp/dq = p(Z)` `q`-almost everywhere. -/
theorem isWeight_ae_eq_of_eq_inv_smul (hq : q = (p Set.univ)⁻¹ • p) :
    isWeight p q =ᵐ[q] fun _ ↦ p.real Set.univ := by
  have hq0 : q ≠ 0 := IsProbabilityMeasure.ne_zero q
  have hc0 : p Set.univ ≠ 0 := fun h ↦ hq0 (by simp [hq, Measure.measure_univ_eq_zero.1 h])
  have hctop : p Set.univ ≠ ∞ := fun h ↦ hq0 (by simp [hq, h])
  -- The model is the posterior scaled by the evidence.
  have hp : p = p Set.univ • q := by
    rw [hq, smul_smul, ENNReal.mul_inv_cancel hc0 hctop, one_smul]
  have hself : isWeight q q =ᵐ[q] fun _ ↦ 1 := by
    filter_upwards [Measure.rnDeriv_self q] with x hx
    simp [isWeight_def, hx]
  have hw := isWeight_smul_left_ae_eq (p := q) (q := q) hctop
  rw [← hp] at hw
  filter_upwards [hw, hself] with x hx h1
  rw [hx, h1, mul_one, measureReal_def]

/-- A constant weight characterizes the posterior: if `p ≠ 0` is σ-finite, `p ≪ q` and
`dp/dq` is `q`-almost everywhere a constant `c`, then the probability measure `q` is the posterior
`(p Z)⁻¹ • p`. Without `p ≪ q` this fails: for `q = δ₀` and `p = δ₀ + δ₁` on `{0, 1}` the weight is
constant `1`, but the posterior is uniform. -/
theorem eq_inv_smul_of_isWeight_ae_eq [SigmaFinite p] (hp : p ≠ 0) (hpq : p ≪ q) {c : ℝ}
    (hc : isWeight p q =ᵐ[q] fun _ ↦ c) : q = (p Set.univ)⁻¹ • p := by
  -- The model is `q` with the constant density `c`.
  have hpc : p = ENNReal.ofReal c • q := by
    rw [← withDensity_const, ← Measure.withDensity_rnDeriv_eq p q hpq]
    refine withDensity_congr_ae ?_
    filter_upwards [ofReal_isWeight_ae_eq (p := p) (q := q), hc] with x hx hcx
    rw [← hx, hcx]
  have hc0 : ENNReal.ofReal c ≠ 0 := fun h ↦ hp (by rw [hpc, h, zero_smul])
  rw [hpc, smul_apply, measure_univ, smul_eq_mul, mul_one, smul_smul,
    ENNReal.inv_mul_cancel hc0 ENNReal.ofReal_ne_top, one_smul]

/-! ### Equality and strict increase -/

/-- **The importance-weighted bounds increase strictly away from the posterior.** For a σ-finite
`p` and a probability measure `q` with `p ≪ q`, `q ≪ p` and `log (dp/dq)` integrable under `q`,
if `q` is not the posterior `(p Z)⁻¹ • p`, the importance-weighted bound `L_k` is strictly
increasing in `k ≥ 1`. Without `p ≪ q` the bounds can be constant: for `q = δ₀` and
`p = δ₀ + δ₁` on `{0, 1}` the weight is constant `1` and every `L_k` is `0`. -/
theorem strictMonoOn_iwElbo [SigmaFinite p] (hpq : p ≪ q) (hqp : q ≪ p)
    (hlog : Integrable (fun z ↦ Real.log (isWeight p q z)) q) (hne : q ≠ (p Set.univ)⁻¹ • p) :
    StrictMonoOn (iwElbo p q) (Set.Ici 1) :=
  strictMonoOn_iwElbo_of_not_ae_eq_const hqp hlog fun _ hc ↦
    hne (eq_inv_smul_of_isWeight_ae_eq
      (fun h0 ↦ IsProbabilityMeasure.ne_zero q (absolutelyContinuous_zero_iff.1 (h0 ▸ hqp))) hpq hc)

/-- **The importance-weighted bounds equal the log-evidence exactly at the posterior.** For a finite
`p`, a probability measure `q ≪ p` with `log (dp/dq)` integrable under `q`, and `k ≥ 1`, the
importance-weighted bound `L_k` equals `log p(Z)` if and only if `q` is the posterior
`(p Z)⁻¹ • p`. The proposal need not dominate `p`: equality forces it. -/
theorem iwElbo_eq_log_iff [IsFiniteMeasure p] (hqp : q ≪ p)
    (hlog : Integrable (fun z ↦ Real.log (isWeight p q z)) q) {k : ℕ} (hk : 1 ≤ k) :
    iwElbo p q k = Real.log (p.real Set.univ) ↔ q = (p Set.univ)⁻¹ • p := by
  have hX (i : ℕ) := (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ q) i).hasLaw
  refine ⟨fun h ↦ ?_, fun hq ↦ ?_⟩
  · -- Jensen's bound `L_k ≤ log ∫ w dq ≤ log p(Z)` is an equality, so `∫ w dq = p(Z)`.
    set c := ∫ z, isWeight p q z ∂q
    have hc0 : 0 < c := (convex_Ioi 0).integral_mem_of_isOpen isOpen_Ioi (ae_isWeight_pos hqp)
      (integrable_isWeight p q)
    have hcle : c ≤ p.real Set.univ := by
      simpa using setIntegral_isWeight_le (p := p) (q := q) (measure_ne_top p Set.univ)
    have hJ := TauCeti.integral_log_isEstimator_one_le_log_integral hqp hX
      (integrable_isWeight p q) hlog hk
    rw [← iwElbo_def, h, Real.log_le_log_iff (hc0.trans_le hcle) hc0] at hJ
    -- So the singular part of `p` with respect to `q` has no mass, and `p ≪ q`.
    have hsing : (p.singularPart q).real Set.univ = 0 := by
      have hint := integral_mul_isWeight (p := p) (q := q) (integrable_const (1 : ℝ))
      simp only [one_mul, integral_const, smul_eq_mul, mul_one] at hint
      linarith
    have hpq : p ≪ q := (Measure.singularPart_eq_zero p q).1
      (Measure.measure_univ_eq_zero.1 ((measureReal_eq_zero_iff (measure_ne_top _ _)).1 hsing))
    -- Away from the posterior, `L_k < L_(k+1) ≤ log p(Z)`.
    by_contra hne
    have hlt := strictMonoOn_iwElbo hpq hqp hlog hne (Set.mem_Ici.2 hk)
      (Set.mem_Ici.2 (by omega : 1 ≤ k + 1)) k.lt_succ_self
    linarith [iwElbo_le_log hqp hlog (by omega : 1 ≤ k + 1)]
  · -- At the posterior every weight is `p(Z)`, so `M_k = p(Z)` almost surely.
    have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
    rw [iwElbo_def, integral_congr_ae (g := fun _ ↦ Real.log (p.real Set.univ)), integral_const,
      probReal_univ, one_smul]
    filter_upwards [ae_all_iff.2 fun i ↦ (hX i).ae (isWeight_ae_eq_of_eq_inv_smul hq)] with ω hω
    simp only [isEstimator_one, hω, sum_const, card_range, nsmul_eq_mul, inv_mul_cancel_left₀ hk0]

end MeasureTheory.Measure
