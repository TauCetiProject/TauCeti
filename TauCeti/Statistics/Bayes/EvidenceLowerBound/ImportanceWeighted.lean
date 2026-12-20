/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Statistics.Bayes.EvidenceLowerBound.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import TauCeti.Probability.Moments.Sample.Mean
import TauCeti.Probability.ProductMeasure

/-!
# The importance-weighted bounds increase and lie below the log-evidence

Let `p` be a measure on the latent space (the model at a fixed observation) and `q` a
probability measure with `log (dp/dq)` integrable under `q`. The importance-weighted bound
`L_k = E log M_k` (`MeasureTheory.Measure.iwElbo`) is the expectation of the logarithm of the
average `M_k` of the importance weights `w = dp/dq` of `k` independent samples of `q`.

* `log M_k` is integrable (`MeasureTheory.Measure.integrable_log_isEstimator_one`), since
  `|log M_k| ≤ ∑_{i<k} |log w(zᵢ)| + log k`.
* For finite `p`, `q ≪ p` and `k ≥ 1`, `L_k ≤ log p(Z)`
  (`MeasureTheory.Measure.iwElbo_le_log`).
* For σ-finite `p` and `q ≪ p`, `k ↦ L_k` is monotone on `k ≥ 1`
  (`MeasureTheory.Measure.monotoneOn_iwElbo`): averaging more weights never makes the bound
  worse.

The hypothesis `q ≪ p` makes the weights positive almost surely; without it a weight can vanish
with positive probability and the junk value `Real.log 0 = 0` breaks both inequalities (for `q`
uniform on `{0, 1}` and `p` the point mass at `1`, `L_1 = (1/2) log 2 > 0 = log p(Z)` and
`L_2 = (1/4) log 2 < L_1`).

The upper bound integrates the tangent line `log M ≤ log p(Z) + M / p(Z) - 1` of the logarithm,
using `E M_k = ∫ w dq ≤ p(Z)`; `p ≪ q` is not assumed. Monotonicity is Jensen's inequality for
the logarithm: `M_(k+1)` is the average of the `k + 1` leave-one-out averages of `k` weights, each
of which has the law of `M_k` because a transposition of coordinates preserves the product
measure.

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

/-- For `q ≪ p`, the importance weights of all the samples are positive almost surely. -/
private theorem ae_forall_isWeight_pos [SigmaFinite p] (hqp : q ≪ p) :
    ∀ᵐ ω ∂Measure.infinitePi (fun _ : ℕ ↦ q), ∀ i, 0 < isWeight p q (ω i) :=
  ae_all_iff.2 fun i ↦ (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ q) i)
    |>.quasiMeasurePreserving.ae (ae_isWeight_pos hqp)

/-- **Integrability of the logarithm of the average weight.** If `log (dp/dq)` is integrable
under `q`, the logarithm of the average of the importance weights of the first `k` of independent
samples of `q` is integrable, so the importance-weighted bound `L_k` is the expectation of an
integrable function. Neither `q ≪ p` nor finiteness of `p` is needed: the logarithm of the
average is bounded by `∑_{i<k} |log w(zᵢ)| + log k`. -/
theorem integrable_log_isEstimator_one
    (hlog : Integrable (fun z ↦ Real.log (isWeight p q z)) q) (k : ℕ) :
    Integrable (fun ω ↦ Real.log (isEstimator p q (fun _ ↦ 1) (fun i ω ↦ ω i) k ω))
      (Measure.infinitePi fun _ : ℕ ↦ q) := by
  have hX (i : ℕ) : HasLaw (fun ω : ℕ → Z ↦ ω i) q (Measure.infinitePi fun _ : ℕ ↦ q) :=
    (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ q) i).hasLaw
  refine ((integrable_finsetSum (range k) fun i _ ↦ ((hX i).integrable_comp hlog).abs).add
    (integrable_const (Real.log k))).mono'
    (((measurable_isEstimator measurable_const (fun i ↦ measurable_pi_apply i) k).log)
      |>.aestronglyMeasurable) (ae_of_all _ fun ω ↦ ?_)
  -- With `x_m` the largest of the weights `xᵢ`, the average `M` satisfies `x_m / k ≤ M ≤ x_m`.
  set x : ℕ → ℝ := fun i ↦ isWeight p q (ω i)
  have hx (i : ℕ) : 0 ≤ x i := isWeight_nonneg p q _
  simp only [isEstimator_one, Real.norm_eq_abs, Pi.add_apply, Function.comp_apply]
  rcases (Finset.sum_nonneg fun i (_ : i ∈ range k) ↦ hx i).eq_or_lt with h0 | hpos
  · rw [← h0, mul_zero, Real.log_zero, abs_zero]
    exact add_nonneg (Finset.sum_nonneg fun i _ ↦ abs_nonneg _)
      (Real.log_natCast_nonneg k)
  obtain ⟨m, hm, hmax⟩ := Finset.exists_max_image (range k) x
    (Finset.nonempty_of_sum_ne_zero hpos.ne')
  have hk0 : (0 : ℝ) < k := Nat.cast_pos.2 (Nat.zero_lt_of_lt (mem_range.1 hm))
  have hxm : 0 < x m := by
    by_contra h
    have : ∑ i ∈ range k, x i ≤ 0 :=
      Finset.sum_nonpos fun i hi ↦ (hmax i hi).trans (not_lt.1 h)
    linarith
  have hle : ∑ i ∈ range k, x i ≤ k * x m := by
    simpa using Finset.sum_le_card_nsmul (range k) x (x m) hmax
  have hge : x m ≤ ∑ i ∈ range k, x i := Finset.single_le_sum (fun i _ ↦ hx i) hm
  have hMpos : 0 < (k : ℝ)⁻¹ * ∑ i ∈ range k, x i := mul_pos (inv_pos.2 hk0) hpos
  have hup : Real.log ((k : ℝ)⁻¹ * ∑ i ∈ range k, x i) ≤ Real.log (x m) :=
    Real.log_le_log hMpos (by rw [inv_mul_le_iff₀ hk0]; exact hle)
  have hlow : Real.log (x m) - Real.log k ≤ Real.log ((k : ℝ)⁻¹ * ∑ i ∈ range k, x i) := by
    rw [← Real.log_div hxm.ne' hk0.ne']
    exact Real.log_le_log (div_pos hxm hk0) (by rw [div_eq_inv_mul]; gcongr)
  have hsum : |Real.log (x m)| ≤ ∑ i ∈ range k, |Real.log (x i)| :=
    Finset.single_le_sum (f := fun i ↦ |Real.log (x i)|) (fun i _ ↦ abs_nonneg _) hm
  exact abs_le.2 ⟨by linarith [neg_abs_le (Real.log (x m))],
    by linarith [le_abs_self (Real.log (x m)), Real.log_natCast_nonneg k]⟩

/-- **The importance-weighted bounds lie below the log-evidence.** For a finite `p` and a
probability measure `q ≪ p` with `log (dp/dq)` integrable under `q`, every importance-weighted
bound `L_k` with `k ≥ 1` is at most `log p(Z)`. The proposal need not dominate `p`. -/
theorem iwElbo_le_log [IsFiniteMeasure p] (hqp : q ≪ p)
    (hlog : Integrable (fun z ↦ Real.log (isWeight p q z)) q) {k : ℕ} (hk : 1 ≤ k) :
    iwElbo p q k ≤ Real.log (p.real Set.univ) := by
  set P := Measure.infinitePi fun _ : ℕ ↦ q
  set M := isEstimator p q (fun _ ↦ 1) (fun i (ω : ℕ → Z) ↦ ω i) k
  have hX (i : ℕ) : HasLaw (fun ω : ℕ → Z ↦ ω i) q P :=
    (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ q) i).hasLaw
  have hM : Integrable M P := integrable_isEstimator (p := p) hX (integrable_const 1) k
  have hp0 : p ≠ 0 := fun h ↦
    IsProbabilityMeasure.ne_zero q (absolutelyContinuous_zero_iff.1 (h ▸ hqp))
  have hP : 0 < p.real Set.univ :=
    ENNReal.toReal_pos (measure_univ_ne_zero.2 hp0) (measure_ne_top _ _)
  -- The mean of `M_k` is `∫ w dq`, which is at most `p(Z)`.
  have hmean : ∫ ω, M ω ∂P ≤ p.real Set.univ := by
    have h := integral_inv_mul_sum_comp hX (integrable_isWeight p q) k
    rw [inv_mul_cancel₀ (Nat.cast_ne_zero.2 (by omega : k ≠ 0) : (k : ℝ) ≠ 0), one_mul] at h
    simp only [M, isEstimator_one, h]
    simpa using setIntegral_isWeight_le (p := p) (q := q) (measure_ne_top p Set.univ)
  -- The tangent line of `log` at `p(Z)`: `log M ≤ log p(Z) + M / p(Z) - 1` where `M > 0`.
  have htan : ∀ᵐ ω ∂P,
      Real.log (M ω) ≤ M ω / p.real Set.univ + (Real.log (p.real Set.univ) - 1) := by
    filter_upwards [ae_forall_isWeight_pos hqp] with ω hω
    have hMpos : 0 < M ω := by
      simp only [M, isEstimator_one]
      exact mul_pos (inv_pos.2 (by exact_mod_cast hk))
        (sum_pos (fun i _ ↦ hω i) (nonempty_range_iff.2 (by omega)))
    have h := Real.log_le_sub_one_of_pos (div_pos hMpos hP)
    rw [Real.log_div hMpos.ne' hP.ne'] at h
    linarith
  calc iwElbo p q k = ∫ ω, Real.log (M ω) ∂P := iwElbo_def p q k
    _ ≤ ∫ ω, (M ω / p.real Set.univ + (Real.log (p.real Set.univ) - 1)) ∂P :=
        integral_mono_ae (integrable_log_isEstimator_one hlog k)
          ((hM.div_const _).add (integrable_const _)) htan
    _ = (∫ ω, M ω ∂P) / p.real Set.univ + (Real.log (p.real Set.univ) - 1) := by
        rw [integral_add (hM.div_const _) (integrable_const _), integral_div, integral_const]
        simp only [probReal_univ, one_smul]
    _ ≤ Real.log (p.real Set.univ) := by
        have := (div_le_one hP).2 hmean
        linarith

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
  set S := ∑ i ∈ range (k + 1), isWeight p q (ω i)
  -- The `k` samples other than `j` have total weight `S - w(ω j)`.
  have hsum (j : ℕ) (hj : j ∈ range (k + 1)) :
      ∑ i ∈ range k, isWeight p q (ω (Equiv.swap j k i)) = S - isWeight p q (ω j) := by
    have h := Equiv.Perm.sum_comp (Equiv.swap j k) (range (k + 1))
      (fun i ↦ isWeight p q (ω i)) fun a ha ↦ ?_
    · rw [sum_range_succ, Equiv.swap_apply_right] at h
      linarith
    · have := (Equiv.swap_apply_ne_self_iff.1 ha).2
      simp only [Finset.mem_coe, mem_range] at hj ⊢
      omega
  have hpos (j : ℕ) :
      0 < isEstimator p q (fun _ ↦ 1) (fun i ω ↦ ω i) k fun i ↦ ω (Equiv.swap j k i) := by
    rw [isEstimator_one]
    exact mul_pos (inv_pos.2 hk0) (sum_pos (fun i _ ↦ hω _) (nonempty_range_iff.2 (by omega)))
  have hJ := strictConcaveOn_log_Ioi.concaveOn.le_map_sum (t := range (k + 1))
    (w := fun _ ↦ ((k + 1 : ℕ) : ℝ)⁻¹)
    (p := fun j ↦ isEstimator p q (fun _ ↦ 1) (fun i (ω : ℕ → Z) ↦ ω i) k
      fun i ↦ ω (Equiv.swap j k i))
    (fun _ _ ↦ by positivity)
    (by rw [sum_const, card_range, nsmul_eq_mul, mul_inv_cancel₀ (by positivity)])
    (fun j _ ↦ hpos j)
  simp only [smul_eq_mul, ← mul_sum] at hJ
  convert hJ using 2
  -- The leave-one-out averages average to the average of all `k + 1` weights.
  have hy : ∑ j ∈ range (k + 1),
      (k : ℝ)⁻¹ * ∑ i ∈ range k, isWeight p q (ω (Equiv.swap j k i)) = (k : ℝ)⁻¹ * (k * S) := by
    rw [← mul_sum, Finset.sum_congr rfl hsum, sum_sub_distrib, sum_const, card_range,
      nsmul_eq_mul]
    push_cast
    ring
  simp only [isEstimator_one]
  rw [hy, inv_mul_cancel_left₀ hk0.ne']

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
  have hInt := integrable_log_isEstimator_one hlog k
  have hIntj (j : ℕ) : Integrable (fun ω ↦ Real.log (M k fun i ↦ ω (Equiv.swap j k i))) P :=
    (hmp j).hasLaw.integrable_comp hInt
  have hEj (j : ℕ) : ∫ ω, Real.log (M k fun i ↦ ω (Equiv.swap j k i)) ∂P = iwElbo p q k :=
    ((hmp j).hasLaw.integral_comp hInt.aestronglyMeasurable).trans (iwElbo_def p q k).symm
  calc iwElbo p q k = ((k + 1 : ℕ) : ℝ)⁻¹ *
        ∑ j ∈ range (k + 1), ∫ ω, Real.log (M k fun i ↦ ω (Equiv.swap j k i)) ∂P := by
        simp only [hEj, sum_const, card_range, nsmul_eq_mul]
        field_simp
    _ = ∫ ω, ((k + 1 : ℕ) : ℝ)⁻¹ *
        ∑ j ∈ range (k + 1), Real.log (M k fun i ↦ ω (Equiv.swap j k i)) ∂P := by
        rw [integral_const_mul, integral_finsetSum _ fun j _ ↦ hIntj j]
    _ ≤ ∫ ω, Real.log (M (k + 1) ω) ∂P :=
        integral_mono_ae ((integrable_finsetSum _ fun j _ ↦ hIntj j).const_mul _)
          (integrable_log_isEstimator_one hlog (k + 1))
          (by
            filter_upwards [ae_forall_isWeight_pos hqp] with ω hω
            exact inv_mul_sum_log_isEstimator_swap_le hk hω)
    _ = iwElbo p q (k + 1) := (iwElbo_def p q (k + 1)).symm

/-- **The importance-weighted bounds increase.** For a σ-finite `p` and a probability measure
`q ≪ p` with `log (dp/dq)` integrable under `q`, the importance-weighted bound `L_k` is monotone
in `k ≥ 1`. The proposal need not dominate `p`. -/
theorem monotoneOn_iwElbo [SigmaFinite p] (hqp : q ≪ p)
    (hlog : Integrable (fun z ↦ Real.log (isWeight p q z)) q) :
    MonotoneOn (iwElbo p q) (Set.Ici 1) :=
  monotoneOn_nat_Ici_of_le_succ fun _ hk ↦ iwElbo_le_iwElbo_succ hqp hlog hk

end MeasureTheory.Measure
