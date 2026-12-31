/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Prod
public import TauCeti.Statistics.Learning.Rademacher.Bounded
public import TauCeti.Statistics.Samples.EmpiricalMean
import Mathlib.Algebra.Order.BigOperators.Expect
import TauCeti.Data.Real.Supremum
import TauCeti.MeasureTheory.Constructions.Pi.SwapCoords
import TauCeti.MeasureTheory.Integral.Bochner.Basic
import TauCeti.Probability.McDiarmid.Basic

/-!
# The Rademacher bound for pointwise separable classes

Let `f : T → Z → ℝ` be a pointwise separable class (`TauCeti.IsPointwiseSeparable`) of measurable
functions with values in `[a, b]`, for instance a countable one, and let `z` be an i.i.d. sample of
size `n ≥ 1` from a probability measure `P`. The uniform deviation of the empirical means
`P_n f_t = n⁻¹ ∑ i, f t (z i)` from the means `P f_t = ∫ f t ∂P` is controlled by the empirical
Rademacher complexity `R̂(z)` of the class on the sample:

* in expectation, `E sup_t (P_n f_t - P f_t) ≤ 2 E R̂` and `E sup_t (P f_t - P_n f_t) ≤ 2 E R̂`;
* with probability at least `1 - δ`,
  `sup_t |P_n f_t - P f_t| ≤ 2 E R̂ + (b - a) √(log (2 / δ) / (2 n))`;
* with probability at least `1 - δ`,
  `sup_t (P f_t - P_n f_t) ≤ 2 R̂(z) + 3 (b - a) √(log (2 / δ) / (2 n))`.

The expectation bounds are proved by symmetrization. With an independent ghost sample `z'`,
`P f_t` is the mean of `P_n f_t (z')`, so the expected supremum of `P_n f_t (z) - P f_t` is at
most that of `P_n f_t (z) - P_n f_t (z')`. Exchanging `z i` and `z' i` for the indices in any set
preserves the law of the pair (`TauCeti.measurePreserving_swapCoordsEquiv`) and multiplies the
`i`-th summand by `-1`, so the supremum may be averaged over all sign vectors; splitting the
supremum of the sum gives twice the expected complexity. The high-probability bounds follow from
McDiarmid's inequality
(`TauCeti.Probability.measureReal_integral_add_mul_sqrt_lt_le_of_bounded_differences`), since
changing one sample point moves each of the suprema, and the empirical complexity itself
(`TauCeti.abs_toReal_empiricalRademacherComplexity_sub_le`), by at most `(b - a) / n`.

Pointwise separability of the class makes the suprema, and the empirical complexity, measurable
functions of the sample. The bounds in expectation also hold for the empty class, whose suprema are
`0` and whose complexity is `⊥`, of real value `0`.

## Main results

* `TauCeti.IsPointwiseSeparable.empiricalMean_sub_integral`: the deviations `P_n f_t - P f_t` of a
  pointwise separable class with an integrable envelope form a pointwise separable class on the
  samples.
* `TauCeti.IsPointwiseSeparable.integrable_toReal_empiricalRademacherComplexity`: the complexity of
  a pointwise separable class with an integrable envelope is integrable.
* `MeasureTheory.Measure.integral_iSup_empiricalMean_sub_le`,
  `MeasureTheory.Measure.integral_iSup_integral_sub_empiricalMean_le`: the two bounds in
  expectation.
* `MeasureTheory.Measure.measureReal_integral_add_lt_iSup_empiricalMean_sub_le`,
  `MeasureTheory.Measure.measureReal_integral_add_lt_iSup_integral_sub_empiricalMean_le`: the two
  suprema exceed their means by more than `(b - a) √(log (1 / δ) / (2 n))` with probability at
  most `δ`. Combined with the bounds in expectation, these are the one-sided bounds in probability
  with the expected complexity.
* `MeasureTheory.Measure.measureReal_lt_iSup_abs_empiricalMean_sub_le`: the two-sided bound in
  probability, with the expected complexity.
* `MeasureTheory.Measure.measureReal_lt_iSup_integral_sub_empiricalMean_le`: the one-sided bound in
  probability, with the empirical complexity of the sample.

## References

* M. Mohri, A. Rostamizadeh and A. Talwalkar, *Foundations of Machine Learning*, 2nd ed., MIT
  Press, 2018, Thm. 3.3 (p. 31).
* S. Boucheron, G. Lugosi and P. Massart, *Concentration Inequalities*, Oxford University Press,
  2013, Lemma 11.4 (p. 322).
-/

public section

noncomputable section

open MeasureTheory Finset
open scoped BigOperators

namespace TauCeti

variable {T Z : Type*} {n : ℕ}

/-- For a pointwise separable class of `P`-a.e. strongly measurable functions with a `P`-integrable
envelope, the deviations `z ↦ P_n f_t (z) - ∫ f t ∂P` of the empirical means from the means form a
pointwise separable class of functions of the sample. -/
theorem IsPointwiseSeparable.empiricalMean_sub_integral [MeasurableSpace Z] {f : T → Z → ℝ}
    (hsep : IsPointwiseSeparable f) {P : Measure Z} (hf : ∀ t, AEStronglyMeasurable (f t) P)
    {F : Z → ℝ} (hF : Integrable F P) (hfF : ∀ t, ∀ᵐ w ∂P, |f t w| ≤ F w) :
    IsPointwiseSeparable fun t (z : Fin n → Z) ↦ empiricalMean (f t) z - ∫ w, f t w ∂P :=
  hsep.of_forall_tendsto fun s _ h z ↦ (tendsto_empiricalMean fun i ↦ h (z i)).sub
    (tendsto_integral_of_dominated_convergence F (fun j ↦ hf (s j)) hF
      (fun j ↦ by simpa only [Real.norm_eq_abs] using hfF (s j)) (ae_of_all _ h))

/-- For a pointwise separable class of measurable functions with an envelope `F` integrable under
a finite measure `P`, the real value of the empirical Rademacher complexity is integrable under the
law `Measure.pi fun _ ↦ P` of the sample. -/
theorem IsPointwiseSeparable.integrable_toReal_empiricalRademacherComplexity [MeasurableSpace Z]
    {f : T → Z → ℝ} (hsep : IsPointwiseSeparable f) (hf : ∀ t, Measurable (f t)) {P : Measure Z}
    [IsFiniteMeasure P] {F : Z → ℝ} (hF : Integrable F P) (hfF : ∀ᵐ w ∂P, ∀ t, |f t w| ≤ F w) :
    Integrable (fun z : Fin n → Z ↦ (empiricalRademacherComplexity f z).toReal)
      (Measure.pi fun _ ↦ P) := by
  have hFi : Integrable (fun z : Fin n → Z ↦ ∑ i, F (z i)) (Measure.pi fun _ ↦ P) :=
    integrable_finsetSum _ fun i _ ↦ integrable_comp_eval (μ := fun _ : Fin n ↦ P) hF
  refine hFi.abs.mono'
    (hsep.measurable_toReal_empiricalRademacherComplexity hf).aestronglyMeasurable ?_
  filter_upwards [ae_all_iff.2 fun _ : Fin n ↦ Measure.tendsto_eval_ae_ae.eventually hfF] with z hz
  rw [Real.norm_eq_abs]
  exact abs_toReal_empiricalRademacherComplexity_le f z fun t i ↦ (hz i t).trans
    (single_le_sum (f := fun i ↦ F (z i)) (fun i _ ↦ (abs_nonneg _).trans (hz i t)) (mem_univ i))

/-! ### Symmetrization -/

section Symmetrization

/-- Exchanging the sample points `q.1 i` and `q.2 i` for the indices with `σ i = false` turns the
difference of the empirical means over the two samples into a normalized Rademacher sum with the
signs `σ`. -/
private theorem empiricalMean_swapCoords_sub (g : Z → ℝ) (σ : Fin n → Bool)
    (q : (Fin n → Z) × (Fin n → Z)) :
    empiricalMean g (swapCoords σ q).1 - empiricalMean g (swapCoords σ q).2 =
      (n : ℝ)⁻¹ * ∑ i, labelSign (σ i) * (g (q.1 i) - g (q.2 i)) := by
  rw [empiricalMean_def, empiricalMean_def, ← sub_div, ← sum_sub_distrib, div_eq_inv_mul]
  congr 1
  refine sum_congr rfl fun i _ ↦ ?_
  cases h : σ i <;> simp [h, labelSign_true, labelSign_false]

/-- The normalized Rademacher sums of the differences between two samples split into the
Rademacher sums of the class on the first sample and of the negated class on the second, with the
same signs; averaging the suprema over the sign vectors bounds the symmetrized supremum by the sum
of the two empirical Rademacher complexities. -/
private theorem expect_iSup_empiricalMean_swapCoords_sub_le [Nonempty T] {f : T → Z → ℝ} {M : ℝ}
    (hM : ∀ t w, |f t w| ≤ M) (q : (Fin n → Z) × (Fin n → Z)) :
    𝔼 σ : Fin n → Bool,
        ⨆ t, (empiricalMean (f t) (swapCoords σ q).1 - empiricalMean (f t) (swapCoords σ q).2) ≤
      (empiricalRademacherComplexity f q.1).toReal +
        (empiricalRademacherComplexity f q.2).toReal := by
  have hM' : ∀ t w, |-f t w| ≤ M := fun t w ↦ (abs_neg _).trans_le (hM t w)
  rw [empiricalRademacherComplexity_eq_coe f q.1 fun t i ↦ hM t _,
    ← empiricalRademacherComplexity_neg f q.2,
    empiricalRademacherComplexity_eq_coe _ q.2 fun t i ↦ hM' t _, EReal.toReal_coe,
    EReal.toReal_coe, ← expect_add_distrib]
  refine expect_le_expect fun σ _ ↦ ciSup_le fun t ↦ ?_
  rw [empiricalMean_swapCoords_sub]
  refine le_trans (le_of_eq ?_) (add_le_add
    (le_ciSup (bddAbove_range_inv_mul_sum_labelSign_mul f q.1 σ fun t i ↦ hM t _) t)
    (le_ciSup (bddAbove_range_inv_mul_sum_labelSign_mul (fun t w ↦ -f t w) q.2 σ
      fun t i ↦ hM' t _) t))
  simp only [mul_neg, sum_neg_distrib, mul_sub, sum_sub_distrib]
  ring

variable [MeasurableSpace Z]

/-- The supremum over a class bounded by `M` of the gap between the empirical means of two
samples is a measurable function of the pair, bounded by `2 M`. -/
private theorem measurable_iSup_empiricalMean_sub_empiricalMean_and_abs_le [Nonempty T]
    [NeZero n] {f : T → Z → ℝ} (hsep : IsPointwiseSeparable f) (hf : ∀ t, Measurable (f t))
    {M : ℝ} (hM : ∀ t w, |f t w| ≤ M) :
    Measurable (fun q : (Fin n → Z) × (Fin n → Z) ↦
        ⨆ t, (empiricalMean (f t) q.1 - empiricalMean (f t) q.2)) ∧
      ∀ q : (Fin n → Z) × (Fin n → Z),
        |⨆ t, (empiricalMean (f t) q.1 - empiricalMean (f t) q.2)| ≤ 2 * M := by
  have hsep' : IsPointwiseSeparable fun t (q : (Fin n → Z) × (Fin n → Z)) ↦
      empiricalMean (f t) q.1 - empiricalMean (f t) q.2 :=
    hsep.of_forall_tendsto fun _ _ h q ↦
      (tendsto_empiricalMean fun i ↦ h (q.1 i)).sub (tendsto_empiricalMean fun i ↦ h (q.2 i))
  refine ⟨hsep'.measurable_iSup fun t ↦ ((measurable_empiricalMean (hf t)).comp measurable_fst).sub
    ((measurable_empiricalMean (hf t)).comp measurable_snd), fun q ↦ ?_⟩
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM (Classical.arbitrary T) (q.1 0))
  refine Real.abs_iSup_le_of_abs_le (by positivity) fun t ↦ ?_
  linarith [abs_sub (empiricalMean (f t) q.1) (empiricalMean (f t) q.2),
    abs_empiricalMean_le_of_abs_le q.1 fun i ↦ hM t _,
    abs_empiricalMean_le_of_abs_le q.2 fun i ↦ hM t _]

/-- The supremum over a pointwise separable class bounded by `M` of the deviations of the empirical
means from the means is a measurable function of the sample. -/
private theorem measurable_iSup_empiricalMean_sub_integral (P : Measure Z) [IsFiniteMeasure P]
    {f : T → Z → ℝ} (hsep : IsPointwiseSeparable f) (hf : ∀ t, Measurable (f t)) {M : ℝ}
    (hM : ∀ t w, |f t w| ≤ M) :
    Measurable fun z : Fin n → Z ↦ ⨆ t, (empiricalMean (f t) z - ∫ w, f t w ∂P) :=
  (hsep.empiricalMean_sub_integral (fun t ↦ (hf t).aestronglyMeasurable) (integrable_const M)
    fun t ↦ ae_of_all _ (hM t)).measurable_iSup fun t ↦
      (measurable_empiricalMean (hf t)).sub_const _

/-- **The ghost sample.** `P f_t` is the mean of the empirical mean of `f t` over an independent
sample `z'`, so the expected supremum of `P_n f_t (z) - P f_t` is at most the expected supremum of
`P_n f_t (z) - P_n f_t (z')`. -/
private theorem integral_iSup_empiricalMean_sub_le_integral_prod [NeZero n]
    (P : Measure Z) [IsProbabilityMeasure P] {f : T → Z → ℝ} (hsep : IsPointwiseSeparable f)
    (hf : ∀ t, Measurable (f t)) {M : ℝ} (hM : ∀ t w, |f t w| ≤ M) :
    ∫ z, ⨆ t, (empiricalMean (f t) z - ∫ w, f t w ∂P) ∂(Measure.pi fun _ : Fin n ↦ P) ≤
      ∫ q, ⨆ t, (empiricalMean (f t) q.1 - empiricalMean (f t) q.2)
        ∂((Measure.pi fun _ : Fin n ↦ P).prod (Measure.pi fun _ : Fin n ↦ P)) := by
  rcases isEmpty_or_nonempty T with hT | hT
  · simp
  set μ := Measure.pi fun _ : Fin n ↦ P
  obtain ⟨hDm, hDabs⟩ :=
    measurable_iSup_empiricalMean_sub_empiricalMean_and_abs_le (n := n) hsep hf hM
  have hDi := Integrable.of_bound hDm.aestronglyMeasurable (2 * M)
    (ae_of_all (μ.prod μ) fun q ↦ (Real.norm_eq_abs _).trans_le (hDabs q))
  have hfi (t : T) : Integrable (f t) P := Integrable.of_bound (hf t).aestronglyMeasurable M
    (ae_of_all _ fun w ↦ (Real.norm_eq_abs _).trans_le (hM t w))
  obtain ⟨w₀⟩ := nonempty_of_isProbabilityMeasure P
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM (Classical.arbitrary T) w₀)
  rw [integral_prod _ hDi]
  refine integral_mono (Integrable.of_bound
    (measurable_iSup_empiricalMean_sub_integral P hsep hf hM).aestronglyMeasurable (2 * M)
      (ae_of_all _ fun z ↦ (Real.norm_eq_abs _).trans_le (Real.abs_iSup_le_of_abs_le
        (by positivity) fun t ↦ abs_empiricalMean_sub_integral_le (hM t) P z)))
    hDi.integral_prod_left fun z ↦ ciSup_le fun t ↦ ?_
  calc empiricalMean (f t) z - ∫ w, f t w ∂P
      = ∫ z', (empiricalMean (f t) z - empiricalMean (f t) z') ∂μ := by
        rw [integral_sub (integrable_const _) (integrable_empiricalMean P (hfi t)),
          integral_const, integral_empiricalMean P (hfi t)]
        simp
    _ ≤ ∫ z', ⨆ t, (empiricalMean (f t) (z, z').1 - empiricalMean (f t) (z, z').2) ∂μ :=
        integral_mono ((integrable_const _).sub (integrable_empiricalMean P (hfi t)))
          (Integrable.of_bound (hDm.comp measurable_prodMk_left).aestronglyMeasurable (2 * M)
            (ae_of_all _ fun _ ↦ (Real.norm_eq_abs _).trans_le (hDabs _)))
          fun z' ↦ le_ciSup (f := fun t ↦ empiricalMean (f t) z - empiricalMean (f t) z')
            ⟨2 * M, Set.forall_mem_range.2 fun t ↦ (le_abs_self _).trans (by
              linarith [abs_sub (empiricalMean (f t) z) (empiricalMean (f t) z'),
                abs_empiricalMean_le_of_abs_le z fun i ↦ hM t _,
                abs_empiricalMean_le_of_abs_le z' fun i ↦ hM t _])⟩ t

/-- **Exchanging coordinates between two samples.** Exchanging `q.1 i` and `q.2 i` for the
indices in any set preserves the law of a pair of independent samples, so the expected
symmetrized supremum is its average over the sign vectors, which is at most twice the expected
empirical Rademacher complexity. -/
private theorem integral_prod_iSup_empiricalMean_sub_le (P : Measure Z)
    [IsProbabilityMeasure P] {f : T → Z → ℝ} (hsep : IsPointwiseSeparable f)
    (hf : ∀ t, Measurable (f t)) {M : ℝ} (hM : ∀ t w, |f t w| ≤ M) :
    ∫ q, ⨆ t, (empiricalMean (f t) q.1 - empiricalMean (f t) q.2)
        ∂((Measure.pi fun _ : Fin n ↦ P).prod (Measure.pi fun _ : Fin n ↦ P)) ≤
      2 * ∫ z, (empiricalRademacherComplexity f z).toReal ∂(Measure.pi fun _ : Fin n ↦ P) := by
  rcases isEmpty_or_nonempty T with hT | hT
  · simp
  rcases n.eq_zero_or_pos with rfl | hn
  · simp
  have : NeZero n := ⟨hn.ne'⟩
  set μ := Measure.pi fun _ : Fin n ↦ P
  set D : (Fin n → Z) × (Fin n → Z) → ℝ :=
    fun q ↦ ⨆ t, (empiricalMean (f t) q.1 - empiricalMean (f t) q.2)
  obtain ⟨hDm, hDabs⟩ :=
    measurable_iSup_empiricalMean_sub_empiricalMean_and_abs_le (n := n) hsep hf hM
  have hDσi (σ : Fin n → Bool) : Integrable (fun q ↦ D (swapCoords σ q)) (μ.prod μ) :=
    Integrable.of_bound (hDm.comp (measurable_swapCoords σ)).aestronglyMeasurable (2 * M)
      (ae_of_all _ fun _ ↦ (Real.norm_eq_abs _).trans_le (hDabs _))
  have hswap (σ : Fin n → Bool) :
      ∫ q, D (swapCoords σ q) ∂(μ.prod μ) = ∫ q, D q ∂(μ.prod μ) := by
    simpa using (measurePreserving_swapCoordsEquiv (fun _ : Fin n ↦ P) σ).integral_comp' D
  have hRi : Integrable (fun z ↦ (empiricalRademacherComplexity f z).toReal) μ :=
    hsep.integrable_toReal_empiricalRademacherComplexity hf (integrable_const M)
      (ae_of_all _ fun w t ↦ hM t w)
  calc ∫ q, D q ∂(μ.prod μ)
      = ∫ q, 𝔼 σ : Fin n → Bool, D (swapCoords σ q) ∂(μ.prod μ) := by
        rw [integral_expect fun σ _ ↦ hDσi σ]
        simp only [hswap, Fintype.expect_const]
    _ ≤ ∫ q, ((empiricalRademacherComplexity f q.1).toReal +
          (empiricalRademacherComplexity f q.2).toReal) ∂(μ.prod μ) :=
        integral_mono (integrable_expect fun σ _ ↦ hDσi σ)
          ((hRi.comp_fst μ).add (hRi.comp_snd μ)) (expect_iSup_empiricalMean_swapCoords_sub_le hM)
    _ = 2 * ∫ z, (empiricalRademacherComplexity f z).toReal ∂μ := by
        rw [integral_add (hRi.comp_fst μ) (hRi.comp_snd μ),
          integral_fun_fst fun z ↦ (empiricalRademacherComplexity f z).toReal,
          integral_fun_snd fun z ↦ (empiricalRademacherComplexity f z).toReal]
        simp only [probReal_univ, one_smul]
        ring

/-- **Symmetrization.** For a pointwise separable class of measurable functions with values in
`[a, b]` and an i.i.d. sample of size `n ≥ 1` from a probability measure `P`, the expected supremum
of `P_n f_t - P f_t` is at most twice the expected empirical Rademacher complexity. -/
theorem _root_.MeasureTheory.Measure.integral_iSup_empiricalMean_sub_le (P : Measure Z)
    [IsProbabilityMeasure P] {f : T → Z → ℝ} (hsep : IsPointwiseSeparable f)
    (hf : ∀ t, Measurable (f t)) {a b : ℝ} (hab : ∀ t w, f t w ∈ Set.Icc a b) (hn : 0 < n) :
    ∫ z, ⨆ t, (empiricalMean (f t) z - ∫ w, f t w ∂P) ∂(Measure.pi fun _ : Fin n ↦ P) ≤
      2 * ∫ z, (empiricalRademacherComplexity f z).toReal ∂(Measure.pi fun _ : Fin n ↦ P) := by
  have : NeZero n := ⟨hn.ne'⟩
  have hM : ∀ t w, |f t w| ≤ max |a| |b| := fun t w ↦ abs_le_max_abs_abs (hab t w).1 (hab t w).2
  exact (integral_iSup_empiricalMean_sub_le_integral_prod P hsep hf hM).trans
    (integral_prod_iSup_empiricalMean_sub_le P hsep hf hM)

/-- **Symmetrization, lower deviations.** For a pointwise separable class of measurable
functions with values in `[a, b]` and an i.i.d. sample of size `n ≥ 1` from a probability measure
`P`, the expected supremum of `P f_t - P_n f_t` is at most twice the expected empirical Rademacher
complexity. -/
theorem _root_.MeasureTheory.Measure.integral_iSup_integral_sub_empiricalMean_le (P : Measure Z)
    [IsProbabilityMeasure P] {f : T → Z → ℝ} (hsep : IsPointwiseSeparable f)
    (hf : ∀ t, Measurable (f t)) {a b : ℝ} (hab : ∀ t w, f t w ∈ Set.Icc a b) (hn : 0 < n) :
    ∫ z, ⨆ t, (∫ w, f t w ∂P - empiricalMean (f t) z) ∂(Measure.pi fun _ : Fin n ↦ P) ≤
      2 * ∫ z, (empiricalRademacherComplexity f z).toReal ∂(Measure.pi fun _ : Fin n ↦ P) := by
  have h := P.integral_iSup_empiricalMean_sub_le (f := fun t w ↦ -f t w)
    (hsep.comp (fun _ ↦ continuous_neg) id) (fun t ↦ (hf t).neg)
    (a := -b) (b := -a) (fun t w ↦ ⟨neg_le_neg (hab t w).2, neg_le_neg (hab t w).1⟩) hn
  simp only [empiricalRademacherComplexity_neg, integral_neg, empiricalMean_eq_expect,
    expect_neg_distrib, sub_neg_eq_add, neg_add_eq_sub] at h
  simpa only [empiricalMean_eq_expect] using h

/-! ### The bounds in probability -/

/-- **McDiarmid's inequality for the upper deviations.** For a pointwise separable class
with values in `[a, b]`, the supremum of `P_n f_t - P f_t` over an i.i.d. sample of size `n` exceeds
its mean by more than `(b - a) √(log (1 / δ) / (2 n))` with probability at most `δ`: changing one
sample point moves it by at most `(b - a) / n`. -/
theorem _root_.MeasureTheory.Measure.measureReal_integral_add_lt_iSup_empiricalMean_sub_le
    (P : Measure Z) [IsProbabilityMeasure P] {f : T → Z → ℝ}
    (hsep : IsPointwiseSeparable f) (hf : ∀ t, Measurable (f t)) {a b : ℝ}
    (hab : ∀ t w, f t w ∈ Set.Icc a b) (hab' : a ≤ b) {δ : ℝ} (hδ : 0 < δ) :
    (Measure.pi fun _ : Fin n ↦ P).real {z |
      ∫ y, ⨆ t, (empiricalMean (f t) y - ∫ w, f t w ∂P) ∂(Measure.pi fun _ : Fin n ↦ P) +
        (b - a) * √(Real.log (1 / δ) / (2 * n)) <
      ⨆ t, (empiricalMean (f t) z - ∫ w, f t w ∂P)} ≤ δ :=
  Probability.measureReal_integral_add_mul_sqrt_lt_le_of_bounded_differences (fun _ ↦ P)
    (measurable_iSup_empiricalMean_sub_integral P hsep hf fun t w ↦
      abs_le_max_abs_abs (hab t w).1 (hab t w).2)
    (fun _ _ _ hx ↦ Real.abs_iSup_sub_iSup_le_of_abs_le
      (div_nonneg (sub_nonneg.2 hab') n.cast_nonneg) fun t ↦ by
        rw [sub_sub_sub_cancel_right]
        exact abs_empiricalMean_sub_empiricalMean_le (hab t) hx) hδ

/-- **McDiarmid's inequality for the lower deviations.** For a pointwise separable class
with values in `[a, b]`, the supremum of `P f_t - P_n f_t` over an i.i.d. sample of size `n` exceeds
its mean by more than `(b - a) √(log (1 / δ) / (2 n))` with probability at most `δ`: changing one
sample point moves it by at most `(b - a) / n`. With
`MeasureTheory.Measure.integral_iSup_integral_sub_empiricalMean_le`, this is the one-sided bound
in probability with the expected complexity. -/
theorem _root_.MeasureTheory.Measure.measureReal_integral_add_lt_iSup_integral_sub_empiricalMean_le
    (P : Measure Z) [IsProbabilityMeasure P] {f : T → Z → ℝ}
    (hsep : IsPointwiseSeparable f) (hf : ∀ t, Measurable (f t)) {a b : ℝ}
    (hab : ∀ t w, f t w ∈ Set.Icc a b) (hab' : a ≤ b) {δ : ℝ} (hδ : 0 < δ) :
    (Measure.pi fun _ : Fin n ↦ P).real {z |
      ∫ y, ⨆ t, (∫ w, f t w ∂P - empiricalMean (f t) y) ∂(Measure.pi fun _ : Fin n ↦ P) +
        (b - a) * √(Real.log (1 / δ) / (2 * n)) <
      ⨆ t, (∫ w, f t w ∂P - empiricalMean (f t) z)} ≤ δ := by
  have h := P.measureReal_integral_add_lt_iSup_empiricalMean_sub_le (n := n) (f := fun t w ↦ -f t w)
    (hsep.comp (fun _ ↦ continuous_neg) id) (fun t ↦ (hf t).neg)
    (a := -b) (b := -a) (fun t w ↦ ⟨neg_le_neg (hab t w).2, neg_le_neg (hab t w).1⟩)
    (neg_le_neg hab') hδ
  simp only [integral_neg, empiricalMean_eq_expect, expect_neg_distrib, neg_sub_neg] at h
  simpa only [empiricalMean_eq_expect] using h

/-- **The Rademacher bound in probability.** For a nonempty pointwise separable class of measurable
functions with values in `[a, b]`, an i.i.d. sample of size `n ≥ 1` from a probability measure `P`
and `δ > 0`, with probability at least `1 - δ` every member satisfies
`|P_n f_t - P f_t| ≤ 2 E R̂ + (b - a) √(log (2 / δ) / (2 n))`, where `E R̂` is the expected
empirical Rademacher complexity. -/
theorem _root_.MeasureTheory.Measure.measureReal_lt_iSup_abs_empiricalMean_sub_le [Nonempty T]
    (P : Measure Z) [IsProbabilityMeasure P] {f : T → Z → ℝ}
    (hsep : IsPointwiseSeparable f) (hf : ∀ t, Measurable (f t)) {a b : ℝ}
    (hab : ∀ t w, f t w ∈ Set.Icc a b) (hn : 0 < n) {δ : ℝ} (hδ : 0 < δ) :
    (Measure.pi fun _ : Fin n ↦ P).real {z |
      2 * ∫ z', (empiricalRademacherComplexity f z').toReal ∂(Measure.pi fun _ : Fin n ↦ P) +
        (b - a) * √(Real.log (2 / δ) / (2 * n)) <
      ⨆ t, |empiricalMean (f t) z - ∫ w, f t w ∂P|} ≤ δ := by
  have : NeZero n := ⟨hn.ne'⟩
  obtain ⟨w₀⟩ := nonempty_of_isProbabilityMeasure P
  have hab' : a ≤ b := (hab (Classical.arbitrary T) w₀).1.trans (hab _ w₀).2
  have hM : ∀ t w, |f t w| ≤ max |a| |b| := fun t w ↦ abs_le_max_abs_abs (hab t w).1 (hab t w).2
  have hp := P.measureReal_integral_add_lt_iSup_empiricalMean_sub_le (n := n) hsep hf hab hab'
    (half_pos hδ)
  have hm := P.measureReal_integral_add_lt_iSup_integral_sub_empiricalMean_le (n := n) hsep hf hab
    hab' (half_pos hδ)
  have hEp := P.integral_iSup_empiricalMean_sub_le hsep hf hab hn
  have hEm := P.integral_iSup_integral_sub_empiricalMean_le hsep hf hab hn
  rw [one_div_div] at hp hm
  refine (measureReal_mono fun z hz ↦ ?_).trans
    ((measureReal_union_le _ _).trans ((add_le_add hp hm).trans_eq (add_halves δ)))
  -- a large two-sided deviation is a large upper or lower deviation
  rw [Set.mem_ofPred_eq] at hz
  obtain ⟨t, ht⟩ := exists_lt_of_lt_ciSup hz
  have hbdd (s : ℝ) (hs : |s| = 1) : BddAbove (Set.range fun t ↦
      s * (empiricalMean (f t) z - ∫ w, f t w ∂P)) :=
    ⟨2 * max |a| |b|, Set.forall_mem_range.2 fun t ↦ (le_abs_self _).trans (by
      rw [abs_mul, hs, one_mul]; exact abs_empiricalMean_sub_integral_le (hM t) P z)⟩
  rcases le_total 0 (empiricalMean (f t) z - ∫ w, f t w ∂P) with h0 | h0
  · have hle := le_ciSup (hbdd 1 abs_one) t
    simp only [one_mul] at hle
    rw [abs_of_nonneg h0] at ht
    left
    simp only [Set.mem_ofPred_eq]
    linarith
  · have hle := le_ciSup (hbdd (-1) (by simp)) t
    simp only [neg_one_mul, neg_sub] at hle
    rw [abs_of_nonpos h0, neg_sub] at ht
    right
    simp only [Set.mem_ofPred_eq]
    linarith

/-- **The Rademacher bound in probability, with the empirical complexity.** For a nonempty
pointwise separable class of measurable functions with values in `[a, b]`, an i.i.d. sample `z` of
size `n ≥ 1` from a probability measure `P` and `δ > 0`, with probability at least `1 - δ` every
member satisfies `P f_t - P_n f_t ≤ 2 R̂(z) + 3 (b - a) √(log (2 / δ) / (2 n))`, where `R̂(z)` is
the empirical Rademacher complexity of the class on the sample. -/
theorem _root_.MeasureTheory.Measure.measureReal_lt_iSup_integral_sub_empiricalMean_le
    [Nonempty T] (P : Measure Z) [IsProbabilityMeasure P] {f : T → Z → ℝ}
    (hsep : IsPointwiseSeparable f) (hf : ∀ t, Measurable (f t)) {a b : ℝ}
    (hab : ∀ t w, f t w ∈ Set.Icc a b) (hn : 0 < n) {δ : ℝ} (hδ : 0 < δ) :
    (Measure.pi fun _ : Fin n ↦ P).real {z |
      2 * (empiricalRademacherComplexity f z).toReal +
        3 * (b - a) * √(Real.log (2 / δ) / (2 * n)) <
      ⨆ t, (∫ w, f t w ∂P - empiricalMean (f t) z)} ≤ δ := by
  obtain ⟨w₀⟩ := nonempty_of_isProbabilityMeasure P
  have hab' : a ≤ b := (hab (Classical.arbitrary T) w₀).1.trans (hab _ w₀).2
  have hE := P.integral_iSup_integral_sub_empiricalMean_le hsep hf hab hn
  have hm := P.measureReal_integral_add_lt_iSup_integral_sub_empiricalMean_le (n := n) hsep hf hab
    hab' (half_pos hδ)
  -- the lower deviation of the empirical complexity, by McDiarmid's inequality
  have hr := Probability.measureReal_integral_add_mul_sqrt_lt_le_of_bounded_differences
    (fun _ : Fin n ↦ P)
    (f := fun z : Fin n → Z ↦ -(empiricalRademacherComplexity f z).toReal)
    (hsep.measurable_toReal_empiricalRademacherComplexity hf).neg
    (fun i _ _ hx ↦ by
      rw [neg_sub_neg, abs_sub_comm]
      exact abs_toReal_empiricalRademacherComplexity_sub_le hab i hx) (half_pos hδ)
  rw [one_div_div] at hm hr
  refine (measureReal_mono fun z hz ↦ ?_).trans
    ((measureReal_union_le _ _).trans ((add_le_add hm hr).trans_eq (add_halves δ)))
  by_contra hcon
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_lt, integral_neg] at hz hcon
  linarith [hcon.1, hcon.2]

end Symmetrization

end TauCeti
