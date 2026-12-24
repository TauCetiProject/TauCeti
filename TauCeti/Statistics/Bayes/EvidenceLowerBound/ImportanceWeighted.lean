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
# The importance-weighted bounds: upper bound, monotonicity and equality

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
* For finite `p`, `q ≪ p` and `k ≥ 1`, `L_k = log p(Z)` exactly when `q` is the posterior
  `(p Z)⁻¹ • p` (`MeasureTheory.Measure.iwElbo_eq_log_iff`); `p ≪ q` is not assumed.
* For σ-finite `p`, `p ≪ q`, `q ≪ p` and `q` not the posterior, `k ↦ L_k` is strictly increasing
  on `k ≥ 1` (`MeasureTheory.Measure.strictMonoOn_iwElbo`).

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

Equality `L_k = log p(Z)` forces equality in `L_k ≤ log ∫ w dq ≤ log p(Z)`. The second equality
makes the part of `p` singular to `q` vanish, so `p ≪ q`. The first makes `M_k` almost surely
constant (`StrictConcaveOn.ae_eq_integral_of_map_integral_eq`), so the weight is almost everywhere
constant, since otherwise all `k` weights exceed (or all lie below) that constant with positive
probability; and a constant weight with `p ≪ q` makes `q` the posterior. For strict increase, the
leave-one-out Jensen inequality is strict wherever the first two weights differ, and when `q` is
not the posterior this happens with positive probability, as the first two samples are
independent.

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

/-- For `j ≤ k`, the first `k` of the reals `x 0, …, x k` permuted by the transposition of `j`
and `k` are the values other than `x j`, so their sum is `∑_{i ≤ k} x i - x j`. -/
private theorem sum_range_swap_eq_sub (x : ℕ → ℝ) {j k : ℕ} (hj : j ≤ k) :
    ∑ i ∈ range k, x (Equiv.swap j k i) = ∑ i ∈ range (k + 1), x i - x j := by
  have h := Equiv.Perm.sum_comp (Equiv.swap j k) (range (k + 1)) x fun a ha ↦ ?_
  · rw [sum_range_succ, Equiv.swap_apply_right] at h
    linarith
  · have := (Equiv.swap_apply_ne_self_iff.1 ha).2
    simp only [Finset.mem_coe, mem_range]
    omega

/-- Summing, over `j ≤ k`, the sums of `k` of the reals `x 0, …, x k` that leave out `x j` counts
each `x i` exactly `k` times. -/
private theorem sum_sum_swap_eq (x : ℕ → ℝ) (k : ℕ) :
    ∑ j ∈ range (k + 1), ∑ i ∈ range k, x (Equiv.swap j k i) = k * ∑ i ∈ range (k + 1), x i := by
  rw [Finset.sum_congr rfl fun j hj ↦ sum_range_swap_eq_sub x (Nat.lt_succ_iff.1 (mem_range.1 hj)),
    sum_sub_distrib, sum_const, card_range, nsmul_eq_mul]
  push_cast
  ring

omit [IsProbabilityMeasure q] in
/-- The `k + 1` averages of `k` weights that leave out one of the first `k + 1` samples average to
the average of all `k + 1` weights. The average leaving out the sample `j` is written as the
average of the first `k` samples permuted by the transposition of `j` and `k`. -/
private theorem inv_mul_sum_isEstimator_swap {k : ℕ} (hk : 1 ≤ k) (ω : ℕ → Z) :
    ((k + 1 : ℕ) : ℝ)⁻¹ * ∑ j ∈ range (k + 1),
        isEstimator p q (fun _ ↦ 1) (fun i ω ↦ ω i) k (fun i ↦ ω (Equiv.swap j k i)) =
      isEstimator p q (fun _ ↦ 1) (fun i ω ↦ ω i) (k + 1) ω := by
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  simp only [isEstimator_one, ← mul_sum, sum_sum_swap_eq (fun i ↦ isWeight p q (ω i))]
  rw [inv_mul_cancel_left₀ hk0]

omit [IsProbabilityMeasure q] in
/-- Where the weights are positive, each average of `k ≥ 1` of them is positive. -/
private theorem isEstimator_swap_pos {k : ℕ} (hk : 1 ≤ k) {ω : ℕ → Z}
    (hω : ∀ i, 0 < isWeight p q (ω i)) (j : ℕ) :
    0 < isEstimator p q (fun _ ↦ 1) (fun i ω ↦ ω i) k fun i ↦ ω (Equiv.swap j k i) := by
  rw [isEstimator_one]
  exact mul_pos (inv_pos.2 (by exact_mod_cast hk))
    (sum_pos (fun i _ ↦ hω _) (nonempty_range_iff.2 (by omega)))

/-- The leave-one-out Jensen gap at `ω`: the logarithm of the average of the first `k + 1`
weights minus the average of the logarithms of the `k + 1` averages of `k` weights that leave out
one of the first `k + 1` samples. The average leaving out the sample `j` is written as the average
of the first `k` samples permuted by the transposition of `j` and `k`. -/
private noncomputable def looGap (p q : Measure Z) (k : ℕ) (ω : ℕ → Z) : ℝ :=
  Real.log (isEstimator p q (fun _ ↦ 1) (fun i ω ↦ ω i) (k + 1) ω) - ((k + 1 : ℕ) : ℝ)⁻¹ *
    ∑ j ∈ range (k + 1),
      Real.log (isEstimator p q (fun _ ↦ 1) (fun i ω ↦ ω i) k fun i ↦ ω (Equiv.swap j k i))

omit [IsProbabilityMeasure q] in
/-- Pointwise Jensen inequality for the leave-one-out averages: where the weights are positive,
the leave-one-out gap is nonnegative. -/
private theorem looGap_nonneg {k : ℕ} (hk : 1 ≤ k) {ω : ℕ → Z}
    (hω : ∀ i, 0 < isWeight p q (ω i)) : 0 ≤ looGap p q k ω := by
  have hJ := strictConcaveOn_log_Ioi.concaveOn.le_map_sum (t := range (k + 1))
    (w := fun _ ↦ ((k + 1 : ℕ) : ℝ)⁻¹)
    (p := fun j ↦ isEstimator p q (fun _ ↦ 1) (fun i (ω : ℕ → Z) ↦ ω i) k
      fun i ↦ ω (Equiv.swap j k i))
    (fun _ _ ↦ by positivity)
    (by rw [sum_const, card_range, nsmul_eq_mul]; exact mul_inv_cancel₀ (by positivity))
    (fun j _ ↦ isEstimator_swap_pos hk hω j)
  simp only [smul_eq_mul, ← mul_sum, inv_mul_sum_isEstimator_swap hk] at hJ
  exact sub_nonneg.2 hJ

omit [IsProbabilityMeasure q] in
/-- The strict form of `looGap_nonneg`: if moreover the weights of the first two samples differ,
the leave-one-out averages are not all equal, and strict concavity of the logarithm makes the gap
positive. -/
private theorem looGap_pos {k : ℕ} (hk : 1 ≤ k) {ω : ℕ → Z}
    (hω : ∀ i, 0 < isWeight p q (ω i)) (hne : isWeight p q (ω 0) ≠ isWeight p q (ω 1)) :
    0 < looGap p q k ω := by
  -- The average leaving out the sample `j ≤ k` is `(∑_{i ≤ k} w(ω i) - w(ω j)) / k`.
  have hloo (j : ℕ) (hj : j ≤ k) :
      isEstimator p q (fun _ ↦ 1) (fun i (ω : ℕ → Z) ↦ ω i) k (fun i ↦ ω (Equiv.swap j k i)) =
        (k : ℝ)⁻¹ * (∑ i ∈ range (k + 1), isWeight p q (ω i) - isWeight p q (ω j)) := by
    rw [isEstimator_one, sum_range_swap_eq_sub (fun i ↦ isWeight p q (ω i)) hj]
  have hJ := strictConcaveOn_log_Ioi.lt_map_sum (t := range (k + 1))
    (w := fun _ ↦ ((k + 1 : ℕ) : ℝ)⁻¹)
    (p := fun j ↦ isEstimator p q (fun _ ↦ 1) (fun i (ω : ℕ → Z) ↦ ω i) k
      fun i ↦ ω (Equiv.swap j k i))
    (fun _ _ ↦ by positivity)
    (by rw [sum_const, card_range, nsmul_eq_mul]; exact mul_inv_cancel₀ (by positivity))
    (fun j _ ↦ isEstimator_swap_pos hk hω j)
    ⟨0, by simp, 1, by simp; omega, fun h ↦ hne ?_⟩
  · simp only [smul_eq_mul, ← mul_sum, inv_mul_sum_isEstimator_swap hk] at hJ
    exact sub_pos.2 hJ
  · rw [hloo 0 (by omega), hloo 1 hk] at h
    have := mul_left_cancel₀ (inv_ne_zero (Nat.cast_ne_zero.2 (by omega : k ≠ 0))) h
    linarith

/-- The leave-one-out gap is integrable and its mean is `L_(k+1) - L_k`: each leave-one-out
average has the law of `M_k`, since a transposition of the samples preserves their law. -/
private theorem integrable_looGap_and_integral_eq
    (hlog : Integrable (fun z ↦ Real.log (isWeight p q z)) q) (k : ℕ) :
    Integrable (looGap p q k) (Measure.infinitePi fun _ : ℕ ↦ q) ∧
      ∫ ω, looGap p q k ω ∂(Measure.infinitePi fun _ : ℕ ↦ q) =
        iwElbo p q (k + 1) - iwElbo p q k := by
  set P := Measure.infinitePi fun _ : ℕ ↦ q
  have hmp (j : ℕ) : MeasurePreserving (fun (ω : ℕ → Z) i ↦ ω (Equiv.swap j k i)) P P :=
    measurePreserving_infinitePi_comp_of_injective (fun _ : ℕ ↦ q) (Equiv.swap j k).injective
  have hX (i : ℕ) : HasLaw (fun ω : ℕ → Z ↦ ω i) q P :=
    (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ q) i).hasLaw
  have hInt := integrable_log_isEstimator_one hX hlog k
  have hA : Integrable (fun ω ↦ ((k + 1 : ℕ) : ℝ)⁻¹ * ∑ j ∈ range (k + 1),
      Real.log (isEstimator p q (fun _ ↦ 1) (fun i ω ↦ ω i) k fun i ↦ ω (Equiv.swap j k i))) P :=
    (integrable_finsetSum _ fun j _ ↦ (hmp j).hasLaw.integrable_comp hInt).const_mul _
  -- The average of the logarithms of the leave-one-out averages has mean `L_k`.
  have hE := integral_inv_mul_sum_comp (fun j ↦ (hmp j).hasLaw) hInt (k + 1)
  rw [inv_mul_cancel₀ (by positivity), one_mul, ← iwElbo_def] at hE
  refine ⟨(integrable_log_isEstimator_one hX hlog (k + 1)).sub hA, ?_⟩
  unfold looGap
  rw [integral_sub (integrable_log_isEstimator_one hX hlog (k + 1)) hA, ← hE,
    iwElbo_def p q (k + 1)]

/-- One step of monotonicity: `L_k ≤ L_(k+1)` for `k ≥ 1`, by integrating `looGap_nonneg`. -/
private theorem iwElbo_le_iwElbo_succ [SigmaFinite p] (hqp : q ≪ p)
    (hlog : Integrable (fun z ↦ Real.log (isWeight p q z)) q) {k : ℕ} (hk : 1 ≤ k) :
    iwElbo p q k ≤ iwElbo p q (k + 1) := by
  have h0 : 0 ≤ ∫ ω, looGap p q k ω ∂(Measure.infinitePi fun _ : ℕ ↦ q) := by
    refine integral_nonneg_of_ae ?_
    filter_upwards [ae_forall_isWeight_pos hqp
      fun i ↦ (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ q) i).hasLaw] with ω hω
    exact looGap_nonneg hk hω
  linarith [(integrable_looGap_and_integral_eq hlog k).2]

/-- **The importance-weighted bounds increase.** For a σ-finite `p` and a probability measure
`q ≪ p` with `log (dp/dq)` integrable under `q`, the importance-weighted bound `L_k` is monotone
in `k ≥ 1`. The proposal need not dominate `p`. -/
theorem monotoneOn_iwElbo [SigmaFinite p] (hqp : q ≪ p)
    (hlog : Integrable (fun z ↦ Real.log (isWeight p q z)) q) :
    MonotoneOn (iwElbo p q) (Set.Ici 1) :=
  monotoneOn_nat_Ici_of_le_succ fun _ hk ↦ iwElbo_le_iwElbo_succ hqp hlog hk


/-! ### Equality and strict increase -/

/-- If `p ≪ q ≪ p` and the importance weight is almost everywhere a constant `c`, then
`p = c • q` and `q` is the posterior `(p Z)⁻¹ • p`. -/
private theorem eq_inv_smul_of_isWeight_ae_eq [SigmaFinite p] (hpq : p ≪ q) (hqp : q ≪ p)
    {c : ℝ} (hc : ∀ᵐ z ∂q, isWeight p q z = c) : q = (p Set.univ)⁻¹ • p := by
  have hp : p = ENNReal.ofReal c • q :=
    calc p = q.withDensity (p.rnDeriv q) := (withDensity_rnDeriv_eq p q hpq).symm
      _ = q.withDensity fun _ ↦ ENNReal.ofReal c := by
          refine withDensity_congr_ae ?_
          filter_upwards [ofReal_isWeight_ae_eq (p := p) (q := q), hc] with z h1 h2
          rw [← h1, h2]
      _ = ENNReal.ofReal c • q := withDensity_const _
  have hc0 : ENNReal.ofReal c ≠ 0 := by
    intro h0
    rw [h0, zero_smul] at hp
    exact NeZero.ne q (absolutelyContinuous_zero_iff.1 (hp ▸ hqp))
  rw [hp, smul_apply, measure_univ, smul_eq_mul, mul_one, smul_smul,
    ENNReal.inv_mul_cancel hc0 ENNReal.ofReal_ne_top, one_smul]

/-- If `q` is the posterior `(p Z)⁻¹ • p` of a finite `p`, the importance weight is almost
everywhere the evidence `p(Z)`. -/
private theorem isWeight_ae_eq_of_eq_inv_smul [IsFiniteMeasure p] (h : q = (p Set.univ)⁻¹ • p) :
    ∀ᵐ z ∂q, isWeight p q z = p.real Set.univ := by
  have hp0 : p Set.univ ≠ 0 := fun h0 ↦
    NeZero.ne q (by rw [h, measure_univ_eq_zero.1 h0, smul_zero])
  have hp : p = p Set.univ • q := by
    rw [h, smul_smul, ENNReal.mul_inv_cancel hp0 (measure_ne_top p _), one_smul]
  filter_upwards [isWeight_smul_left_ae_eq (p := q) (q := q) (measure_ne_top p Set.univ),
    rnDeriv_self q] with z h1 h2
  conv_lhs => rw [hp]
  rw [h1, isWeight_def, h2, ENNReal.toReal_one, mul_one, measureReal_def]

/-- If the average `M_k` of the weights of the first `k ≥ 1` samples is almost surely a constant
`c`, the weight is `q`-almost everywhere equal to `c`: otherwise, with positive probability all
`k` weights exceed `c`, or all lie below it. -/
private theorem ae_isWeight_eq_of_ae_isEstimator_eq {k : ℕ} (hk : 1 ≤ k) {c : ℝ}
    (h : isEstimator p q (fun _ ↦ 1) (fun i ω ↦ ω i) k =ᵐ[Measure.infinitePi fun _ : ℕ ↦ q]
      fun _ ↦ c) :
    ∀ᵐ z ∂q, isWeight p q z = c := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  -- A measurable set `S` such that `M_k ≠ c` whenever the first `k` samples lie in `S` is null.
  have hnull (S : Set Z) (hS : MeasurableSet S)
      (hne : ∀ ω : ℕ → Z, (∀ i ∈ range k, ω i ∈ S) →
        isEstimator p q (fun _ ↦ 1) (fun i ω ↦ ω i) k ω ≠ c) : q S = 0 := by
    have h0 : Measure.infinitePi (fun _ : ℕ ↦ q) (Set.pi (range k : Set ℕ) fun _ ↦ S) = 0 :=
      measure_mono_null (fun ω hω ↦ hne ω fun i hi ↦ hω i hi) (ae_iff.1 h)
    rw [infinitePi_pi (fun _ : ℕ ↦ q) fun _ _ ↦ hS, prod_const, card_range] at h0
    exact (pow_eq_zero_iff (by omega)).1 h0
  have hgt : q {z | c < isWeight p q z} = 0 := by
    refine hnull _ (measurableSet_lt measurable_const (measurable_isWeight p q)) fun ω hω ↦ ?_
    have hsum : ∑ _ ∈ range k, c < ∑ i ∈ range k, isWeight p q (ω i) :=
      sum_lt_sum_of_nonempty (nonempty_range_iff.2 (by omega)) hω
    rw [sum_const, card_range, nsmul_eq_mul] at hsum
    exact ((lt_inv_mul_iff₀ hk0).2 hsum).ne' ∘ (isEstimator_one p q _ k ω).symm.trans
  have hlt : q {z | isWeight p q z < c} = 0 := by
    refine hnull _ (measurableSet_lt (measurable_isWeight p q) measurable_const) fun ω hω ↦ ?_
    have hsum : ∑ i ∈ range k, isWeight p q (ω i) < ∑ _ ∈ range k, c :=
      sum_lt_sum_of_nonempty (nonempty_range_iff.2 (by omega)) hω
    rw [sum_const, card_range, nsmul_eq_mul] at hsum
    exact ((inv_mul_lt_iff₀ hk0).2 hsum).ne ∘ (isEstimator_one p q _ k ω).symm.trans
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 hgt, measure_eq_zero_iff_ae_notMem.1 hlt]
    with z h1 h2
  simp only [not_lt] at h1 h2
  exact le_antisymm h1 h2

/-- **The importance-weighted bounds are exact only at the posterior.** For a finite `p`, a
probability measure `q ≪ p` with `log (dp/dq)` integrable under `q` and `k ≥ 1`, the bound
`L_k` equals the log-evidence `log p(Z)` exactly when `q` is the
posterior `(p Z)⁻¹ • p`. Neither side requires `p ≪ q`: equality forces it, since
`L_k ≤ log ∫ w dq ≤ log p(Z)` and `∫ w dq` misses the mass of the part of `p` singular to `q`.
Equality in the first inequality makes the average weight `M_k` almost surely constant, by strict
concavity of the logarithm, and then the weight is almost everywhere constant. -/
theorem iwElbo_eq_log_iff [IsFiniteMeasure p] (hqp : q ≪ p)
    (hlog : Integrable (fun z ↦ Real.log (isWeight p q z)) q) {k : ℕ} (hk : 1 ≤ k) :
    iwElbo p q k = Real.log (p.real Set.univ) ↔ q = (p Set.univ)⁻¹ • p := by
  set P := Measure.infinitePi fun _ : ℕ ↦ q
  set M := isEstimator p q (fun _ ↦ 1) (fun i (ω : ℕ → Z) ↦ ω i) k
  have hX (i : ℕ) : HasLaw (fun ω : ℕ → Z ↦ ω i) q P :=
    (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ q) i).hasLaw
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · set c := ∫ z, isWeight p q z ∂q
    have hc0 : 0 < c := (convex_Ioi 0).integral_mem_of_isOpen isOpen_Ioi (ae_isWeight_pos hqp)
      (integrable_isWeight p q)
    have hcp : c ≤ p.real Set.univ := by
      simpa using setIntegral_isWeight_le (p := p) (q := q) (measure_ne_top p Set.univ)
    have hJ : iwElbo p q k ≤ Real.log c := (iwElbo_def p q k).trans_le
      (integral_log_isEstimator_one_le_log_integral hqp hX (integrable_isWeight p q) hlog hk)
    have hceq : c = p.real Set.univ :=
      le_antisymm hcp ((Real.log_le_log_iff (hc0.trans_le hcp) hc0).1 (h ▸ hJ))
    -- The part of `p` singular to `q` has mass `p(Z) - ∫ w dq = 0`, so `p ≪ q`.
    have hpq : p ≪ q := by
      have hs := integral_mul_isWeight (p := p) (q := q) (f := fun _ ↦ (1 : ℝ))
        (integrable_const 1)
      simp only [one_mul, integral_const, smul_eq_mul, mul_one] at hs
      rw [← singularPart_eq_zero, ← measure_univ_eq_zero, ← measureReal_eq_zero_iff]
      linarith
    -- Equality in Jensen's inequality makes `M_k` almost surely equal to its mean `∫ w dq`.
    have hmean : ∫ ω, M ω ∂P = c := by
      have h := integral_inv_mul_sum_comp hX (integrable_isWeight p q) k
      rw [inv_mul_cancel₀ (by positivity), one_mul] at h
      simpa only [M, isEstimator_one] using h
    have hMpos : ∀ᵐ ω ∂P, M ω ∈ Set.Ioi 0 := by
      filter_upwards [ae_forall_isWeight_pos hqp hX] with ω hω
      simp only [M, isEstimator_one, Set.mem_Ioi]
      exact mul_pos (by positivity) (sum_pos (fun i _ ↦ hω i) (nonempty_range_iff.2 (by omega)))
    have hM := strictConcaveOn_log_Ioi.ae_eq_integral_of_map_integral_eq isOpen_Ioi hMpos
      (integrable_isEstimator hX (integrable_const (1 : ℝ)) k)
      (integrable_log_isEstimator_one hX hlog k)
      (by rw [hmean, hceq, ← h, iwElbo_def])
    rw [hmean] at hM
    exact eq_inv_smul_of_isWeight_ae_eq hpq hqp (ae_isWeight_eq_of_ae_isEstimator_eq hk hM)
  · -- At the posterior every weight is `p(Z)`, so `M_k = p(Z)` almost surely.
    have hw := isWeight_ae_eq_of_eq_inv_smul h
    rw [iwElbo_def, integral_congr_ae (g := fun _ ↦ Real.log (p.real Set.univ)), integral_const,
      probReal_univ, one_smul]
    filter_upwards [ae_all_iff.2 fun i ↦ (hX i).ae hw] with ω hω
    simp only [isEstimator_one, hω, sum_const, card_range, nsmul_eq_mul]
    rw [inv_mul_cancel_left₀ (Nat.cast_ne_zero.2 (by omega))]

/-- One step of strict monotonicity: `L_k < L_(k+1)` for `k ≥ 1` when `p ≪ q ≪ p` and `q` is not
the posterior. If the two bounds were equal, the nonnegative leave-one-out gap would vanish almost
surely, so by `looGap_pos` the weights of the first two samples would almost surely agree. As these
samples are independent, the weight would be almost everywhere constant, and `q` would be the
posterior. -/
private theorem iwElbo_lt_iwElbo_succ [SigmaFinite p] (hpq : p ≪ q) (hqp : q ≪ p)
    (hlog : Integrable (fun z ↦ Real.log (isWeight p q z)) q) (hq : q ≠ (p Set.univ)⁻¹ • p)
    {k : ℕ} (hk : 1 ≤ k) :
    iwElbo p q k < iwElbo p q (k + 1) := by
  set P := Measure.infinitePi fun _ : ℕ ↦ q
  have hX (i : ℕ) : HasLaw (fun ω : ℕ → Z ↦ ω i) q P :=
    (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ q) i).hasLaw
  obtain ⟨hgi, hgint⟩ := integrable_looGap_and_integral_eq hlog k
  have hg0 : 0 ≤ᵐ[P] looGap p q k := by
    filter_upwards [ae_forall_isWeight_pos hqp hX] with ω hω
    exact looGap_nonneg hk hω
  by_contra hlt
  have hgae := (integral_eq_zero_iff_of_nonneg_ae hg0 hgi).1
    (le_antisymm (by linarith [not_lt.1 hlt]) (integral_nonneg_of_ae hg0))
  -- So the weights of the first two samples agree almost surely.
  have h01 : ∀ᵐ ω ∂P, isWeight p q (ω 0) = isWeight p q (ω 1) := by
    filter_upwards [hgae, ae_forall_isWeight_pos hqp hX] with ω hω hpos
    by_contra hne
    exact (looGap_pos hk hpos hne).ne' hω
  -- The first two samples are independent, so the weight is almost everywhere constant.
  have hpair : HasLaw (fun ω : ℕ → Z ↦ (ω 0, ω 1)) (q.prod q) P :=
    ((iIndepFun_infinitePi (P := fun _ : ℕ ↦ q) (X := fun _ ↦ id) fun _ ↦ measurable_id).indepFun
      zero_ne_one).hasLaw_prod (hX 0) (hX 1)
  have hprod : ∀ᵐ x ∂q.prod q, isWeight p q x.1 = isWeight p q x.2 := by
    rw [← hpair.map_eq]
    exact (ae_map_iff hpair.aemeasurable
      (measurableSet_eq_fun (by fun_prop) (by fun_prop))).2 h01
  obtain ⟨x, hx⟩ := (ae_ae_of_ae_prod hprod).exists
  exact hq (eq_inv_smul_of_isWeight_ae_eq (c := isWeight p q x) hpq hqp
    (hx.mono fun _ h ↦ h.symm))

/-- **The importance-weighted bounds increase strictly away from the posterior.** For a
σ-finite `p` and a probability measure `q` with `p ≪ q`, `q ≪ p` and `log (dp/dq)` integrable
under `q`, if `q` is not the posterior `(p Z)⁻¹ • p` then `k ↦ L_k` is strictly increasing on
`k ≥ 1`. At the posterior the bounds are all `log p(Z)` (`MeasureTheory.Measure.iwElbo_eq_log_iff`).
The hypothesis `p ≪ q` cannot be dropped: for `q = δ₀` and `p = δ₀ + δ₁` on `{0, 1}` the weight is
`1` almost everywhere for `q`, so every `L_k` with `k ≥ 1` is `0`, although `q` is not the
posterior. -/
theorem strictMonoOn_iwElbo [SigmaFinite p] (hpq : p ≪ q) (hqp : q ≪ p)
    (hlog : Integrable (fun z ↦ Real.log (isWeight p q z)) q) (hq : q ≠ (p Set.univ)⁻¹ • p) :
    StrictMonoOn (iwElbo p q) (Set.Ici 1) :=
  strictMonoOn_of_lt_succ Set.ordConnected_Ici fun k _ hk _ ↦ by
    simpa only [Order.succ_eq_add_one] using iwElbo_lt_iwElbo_succ hpq hqp hlog hq hk

end MeasureTheory.Measure
