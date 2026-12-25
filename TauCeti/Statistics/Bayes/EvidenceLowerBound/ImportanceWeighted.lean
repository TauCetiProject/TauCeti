/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Statistics.Bayes.EvidenceLowerBound.Basic
import TauCeti.Analysis.Convex.Integral
import TauCeti.MeasureTheory.Integral.Bochner.Fatou
import TauCeti.Probability.HasLaw
import TauCeti.Probability.ImportanceSampling.Log
import TauCeti.Probability.Moments.Sample.Mean
import TauCeti.Probability.ProductMeasure
import TauCeti.Probability.StrongLaw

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
  worse. If the weight is not `q`-almost everywhere constant, `k ↦ L_k` is strictly increasing
  on `k ≥ 1` (`MeasureTheory.Measure.strictMonoOn_iwElbo_of_not_ae_eq_const`).
* For σ-finite `p`, `q ≪ p` and `w` integrable under `q`, `L_k → log ∫ w dq`
  (`MeasureTheory.Measure.tendsto_iwElbo_log_integral`). For finite `p` with also `p ≪ q`,
  `∫ w dq = p(Z)`, so `L_k → log p(Z)` (`MeasureTheory.Measure.tendsto_iwElbo`).
* For finite `p`, `q ≪ p` and `k ≥ 1`, `L_k = log p(Z)` exactly when `q` is the posterior
  `(p Z)⁻¹ • p` (`MeasureTheory.Measure.iwElbo_eq_log_iff`); `p ≪ q` is not assumed. If
  moreover `p ≪ q` and `q` is not the posterior, `k ↦ L_k` is strictly increasing on `k ≥ 1`
  (`MeasureTheory.Measure.strictMonoOn_iwElbo`).

The weight of the posterior is the evidence `p(Z)` almost everywhere
(`TauCeti.isWeight_ae_eq_of_eq_inv_smul`), and when `p ≪ q` a weight that is almost everywhere
constant makes `q` the posterior (`TauCeti.eq_inv_smul_of_isWeight_ae_eq`). Without `p ≪ q` a
constant weight does not: for `q = δ₀` and `p = δ₀ + δ₁` on `{0, 1}` the weight is `1`, every
`L_k` is `0 < log 2`, and the bounds are constant although `q` is not the posterior.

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

Convergence combines the upper bound with a lower bound from Fatou's lemma. Let `A_k` be the
average of the logarithms of the first `k` weights, so that `log M_k - A_k ≥ 0` by concavity and
`E A_k = ∫ log w dq`. By the strong law `log M_k → log ∫ w dq` and `A_k → ∫ log w dq` almost
surely, and Fatou's lemma (`TauCeti.integral_le_of_tendsto_of_integral_le`) applied to
`log M_k - A_k` gives `log ∫ w dq ≤ lim L_k`. When `p ≪ q`, `∫ w dq = p(Z)`. Burda, Grosse and
Salakhutdinov assume instead that `w` is bounded, which does not suffice: for `q` uniform on
`{0, 1}` and `w = (0, 2)` every `M_k` vanishes with positive probability, so with the paper's
extended-real convention `log 0 = -∞` (not Lean's junk value `Real.log 0 = 0`) `E log M_k = -∞`
for every `k` while `log p(Z) = 0`. Here `q ≪ p` makes the weights positive and the
integrability of `log w` takes the place of boundedness.

## References

* Yuri Burda, Roger Grosse and Ruslan Salakhutdinov, *Importance weighted autoencoders*,
  ICLR 2016; arXiv:1509.00519, Theorem 1, eq. (10), p. 4, proof in Appendix A, parts 1 to 3,
  p. 10.
-/

public section

open MeasureTheory ProbabilityTheory Finset Filter TauCeti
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
`TauCeti.inv_mul_sum_log_isEstimator_swap_le` against the leave-one-out representation of `L_k`. -/
private theorem iwElbo_le_iwElbo_succ [SigmaFinite p] (hqp : q ≪ p)
    (hlog : Integrable (fun z ↦ Real.log (isWeight p q z)) q) {k : ℕ} (hk : 1 ≤ k) :
    iwElbo p q k ≤ iwElbo p q (k + 1) := by
  have hX (i : ℕ) := (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ q) i).hasLaw
  obtain ⟨hF, hE⟩ := integrable_and_iwElbo_eq_integral_swap hlog k
  rw [hE, iwElbo_def]
  exact integral_mono_ae hF (integrable_log_isEstimator_one hX hlog (k + 1))
    (by
      filter_upwards [ae_forall_isWeight_pos hqp hX] with ω hω
      exact inv_mul_sum_log_isEstimator_swap_le hk fun i _ ↦ hω i)

/-- **The importance-weighted bounds increase.** For a σ-finite `p` and a probability measure
`q ≪ p` with `log (dp/dq)` integrable under `q`, the importance-weighted bound `L_k` is monotone
in `k ≥ 1`. The proposal need not dominate `p`. -/
theorem monotoneOn_iwElbo [SigmaFinite p] (hqp : q ≪ p)
    (hlog : Integrable (fun z ↦ Real.log (isWeight p q z)) q) :
    MonotoneOn (iwElbo p q) (Set.Ici 1) :=
  monotoneOn_nat_Ici_of_le_succ fun _ hk ↦ iwElbo_le_iwElbo_succ hqp hlog hk


/-- The lower half of the convergence: for a σ-finite `p` and a probability measure `q ≪ p` with
`dp/dq` and `log (dp/dq)` integrable under `q`, every common upper bound `L` of the
importance-weighted bounds `L_k` with `k ≥ 1` is at least `log ∫ w dq`. Write `M_k` for the
average of the first `k` weights and `A_k` for the average of their logarithms. Then
`log M_k - A_k ≥ 0` by concavity of the logarithm, it tends almost surely to
`log ∫ w dq - ∫ log w dq` by the strong law, and its mean is `L_k - ∫ log w dq`, so Fatou's lemma
gives the claim. -/
private theorem log_integral_le_of_forall_iwElbo_le [SigmaFinite p] (hqp : q ≪ p)
    (hw : Integrable (isWeight p q) q)
    (hlog : Integrable (fun z ↦ Real.log (isWeight p q z)) q) {L : ℝ}
    (hL : ∀ k, 1 ≤ k → iwElbo p q k ≤ L) : Real.log (∫ z, isWeight p q z ∂q) ≤ L := by
  set P := Measure.infinitePi fun _ : ℕ ↦ q
  have hX (i : ℕ) : HasLaw (fun ω : ℕ → Z ↦ ω i) q P :=
    (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ q) i).hasLaw
  set c := ∫ z, Real.log (isWeight p q z) ∂q
  set A : ℕ → (ℕ → Z) → ℝ :=
    fun k ω ↦ (k : ℝ)⁻¹ * ∑ i ∈ range k, Real.log (isWeight p q (ω i))
  set D : ℕ → (ℕ → Z) → ℝ :=
    fun k ω ↦ Real.log (isEstimator p q (fun _ ↦ 1) (fun i ω ↦ ω i) k ω) - A k ω
  have hA (k : ℕ) : Integrable (A k) P :=
    (integrable_finsetSum _ fun i _ ↦ (hX i).integrable_fun_comp hlog).const_mul _
  have hD (k : ℕ) : Integrable (D k) P := (integrable_log_isEstimator_one hX hlog k).sub (hA k)
  -- `D_k ≥ 0` by concavity of the logarithm, as the weights are positive almost surely.
  have hD₀ {k : ℕ} (hk : 1 ≤ k) : 0 ≤ᵐ[P] D k := by
    have hk0 : (k : ℝ) ≠ 0 := by positivity
    filter_upwards [ae_forall_isWeight_pos hqp hX] with ω hω
    have hJ := strictConcaveOn_log_Ioi.concaveOn.le_map_sum (t := range k)
      (w := fun _ ↦ (k : ℝ)⁻¹) (p := fun i ↦ isWeight p q (ω i)) (fun _ _ ↦ by positivity)
      (by simp [hk0]) (fun i _ ↦ hω i)
    simp only [smul_eq_mul, ← mul_sum] at hJ
    simpa only [D, A, isEstimator_one, Pi.zero_apply, sub_nonneg] using hJ
  -- By the strong law, `M_k → ∫ w dq` and `A_k → c` almost surely; `∫ w dq > 0` as `q ≪ p`.
  have hlim : ∀ᵐ ω ∂P, Tendsto (fun k ↦ D k ω) atTop
      (𝓝 (Real.log (∫ z, isWeight p q z ∂q) - c)) := by
    have hw₀ : 0 < ∫ z, isWeight p q z ∂q :=
      (convex_Ioi 0).integral_mem_of_isOpen isOpen_Ioi (ae_isWeight_pos hqp) hw
    filter_upwards [TauCeti.Probability.strong_law_ae_infinitePi q hw,
      TauCeti.Probability.strong_law_ae_infinitePi q hlog] with ω hM hA
    simp only [smul_eq_mul] at hM hA
    exact ((hM.log hw₀.ne').sub hA).congr fun k ↦ by
      simp only [D, A, isEstimator_one]
  -- `E D_k = L_k - c ≤ L - c` for `k ≥ 1`, so Fatou's lemma gives `log ∫ w dq - c ≤ L - c`.
  have hED : ∃ᶠ k in atTop, ∫ ω, D k ω ∂P ≤ L - c := by
    refine (eventually_ge_atTop 1).frequently.mono fun k hk ↦ ?_
    have hEA : ∫ ω, A k ω ∂P = c := by
      have h := integral_inv_mul_sum_comp hX hlog k
      rwa [inv_mul_cancel₀ (by positivity), one_mul] at h
    rw [integral_sub (integrable_log_isEstimator_one hX hlog k) (hA k), ← iwElbo_def, hEA]
    linarith [hL k hk]
  have h := TauCeti.integral_le_of_tendsto_of_integral_le (.of_forall hD)
    ((eventually_ge_atTop 1).mono fun _ hk ↦ hD₀ hk) hlim hED
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul] at h
  linarith

/-- **The importance-weighted bounds converge to the logarithm of the mean weight.** For a
σ-finite `p` and a probability measure `q ≪ p` with `dp/dq` and `log (dp/dq)` integrable under
`q`, the importance-weighted bounds `L_k` tend to `log ∫ w dq`. The proposal need not dominate
`p`; when it does, `∫ w dq = p(Z)` (`MeasureTheory.Measure.tendsto_iwElbo`). -/
theorem tendsto_iwElbo_log_integral [SigmaFinite p] (hqp : q ≪ p)
    (hw : Integrable (isWeight p q) q)
    (hlog : Integrable (fun z ↦ Real.log (isWeight p q z)) q) :
    Tendsto (iwElbo p q) atTop (𝓝 (Real.log (∫ z, isWeight p q z ∂q))) := by
  -- From `k = 1` on, the bounds increase, and `log ∫ w dq` is their least upper bound: an upper
  -- bound by Jensen's inequality, and the least one by the lower half.
  have h : IsLUB (iwElbo p q '' Set.Ici 1) (Real.log (∫ z, isWeight p q z ∂q)) := by
    refine ⟨Set.forall_mem_image.2 fun k hk ↦ (iwElbo_def p q k).trans_le ?_,
      fun L hL ↦ log_integral_le_of_forall_iwElbo_le hqp hw hlog fun k hk ↦ hL ⟨k, hk, rfl⟩⟩
    exact TauCeti.integral_log_isEstimator_one_le_log_integral hqp
      (fun i ↦ (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ q) i).hasLaw) hw hlog hk
  exact h.sSup_eq ▸
    Real.tendsto_atTop_csSup_of_monotoneOn_bddAbove_nat_Ici (monotoneOn_iwElbo hqp hlog) h.bddAbove

/-- **The importance-weighted bounds converge to the log-evidence.** For a finite `p` and a
probability measure `q` with `p ≪ q`, `q ≪ p` and `log (dp/dq)` integrable under `q`, the
importance-weighted bounds `L_k` tend to `log p(Z)`. Without `p ≪ q` the limit can be smaller:
for `q = δ₀` and `p = δ₀ + δ₁` on `{0, 1}`, every `L_k` with `k ≥ 1` is `0 < log 2 = log p(Z)`. -/
theorem tendsto_iwElbo [IsFiniteMeasure p] (hpq : p ≪ q) (hqp : q ≪ p)
    (hlog : Integrable (fun z ↦ Real.log (isWeight p q z)) q) :
    Tendsto (iwElbo p q) atTop (𝓝 (Real.log (p.real Set.univ))) := by
  have hw : ∫ z, isWeight p q z ∂q = p.real Set.univ := by
    simpa [isWeight_def] using Measure.integral_toReal_rnDeriv hpq
  simpa only [hw] using tendsto_iwElbo_log_integral hqp (integrable_isWeight p q) hlog

/-- One step of strict increase: `L_k < L_(k+1)` for `k ≥ 1` when the weight is not
`q`-almost everywhere constant. The inequality of `TauCeti.inv_mul_sum_log_isEstimator_swap_le`
is strict (`TauCeti.inv_mul_sum_log_isEstimator_swap_lt`) on the event that the samples `0` and
`k` have different weights, which has positive probability by
`TauCeti.infinitePi_setOf_apply_ne_apply_ne_zero`. -/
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
    exact sub_nonneg.2 (inv_mul_sum_log_isEstimator_swap_le hk fun i _ ↦ hω i)
  · refine pos_iff_ne_zero.2 fun h0 ↦ infinitePi_setOf_apply_ne_apply_ne_zero
      (measurable_isWeight p q) hw (show 0 ≠ k by omega) (measure_mono_null_ae ?_ h0)
    filter_upwards [ae_forall_isWeight_pos hqp hX] with ω hω hne
    exact (sub_pos.2 (inv_mul_sum_log_isEstimator_swap_lt hk (fun i _ ↦ hω i) (by simp) (by simp)
      hne)).ne'

/-- **The importance-weighted bounds increase strictly when the weight is not constant.** For a
σ-finite `p` and a probability measure `q ≪ p` with `log (dp/dq)` integrable under `q`, if the
weight `dp/dq` is not `q`-almost everywhere constant, the importance-weighted bound `L_k` is
strictly increasing in `k ≥ 1`. The proposal need not dominate `p`. -/
theorem strictMonoOn_iwElbo_of_not_ae_eq_const [SigmaFinite p] (hqp : q ≪ p)
    (hlog : Integrable (fun z ↦ Real.log (isWeight p q z)) q)
    (hw : ∀ c, ¬ isWeight p q =ᵐ[q] fun _ ↦ c) :
    StrictMonoOn (iwElbo p q) (Set.Ici 1) :=
  strictMonoOn_of_lt_add_one Set.ordConnected_Ici fun _ _ hn _ ↦
    iwElbo_lt_iwElbo_succ hqp hlog hw hn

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
      have hint : c = p.real Set.univ - (p.singularPart q).real Set.univ := by
        simpa only [c, isWeight_def] using Measure.integral_toReal_rnDeriv' (μ := p) (ν := q)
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
