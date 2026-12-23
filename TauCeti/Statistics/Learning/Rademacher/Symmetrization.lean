/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Prod
public import TauCeti.Statistics.Learning.Rademacher.Basic
public import TauCeti.Statistics.Samples.EmpiricalMean
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Logic.Equiv.Bool
import Mathlib.Topology.Instances.EReal.Lemmas
import TauCeti.Data.Real.Supremum
import TauCeti.MeasureTheory.Constructions.Pi.SwapCoords
import TauCeti.Probability.McDiarmid.Independent

/-!
# The Rademacher bound for countable classes

Let `f : T → Z → ℝ` be a countable class of measurable functions with values in `[a, b]`, and let
`z` be an i.i.d. sample of size `n ≥ 1` from a probability measure `P`. The uniform deviation of
the empirical means `P_n f_t = n⁻¹ ∑ i, f t (z i)` from the means `P f_t = ∫ f t ∂P` is controlled
by the empirical Rademacher complexity `R̂(z)` of the class on the sample:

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
McDiarmid's inequality, since changing one sample point moves each of the suprema, and the
empirical complexity itself, by at most `(b - a) / n`.

Countability of the class makes the suprema, and the empirical complexity, measurable functions
of the sample. The bounds in expectation also hold for the empty class, whose suprema are `0` and
whose complexity is `⊥`, of real value `0`.

## Main results

* `TauCeti.empiricalRademacherComplexity_neg`: negating the class does not change its complexity.
* `TauCeti.empiricalRademacherComplexity_eq_coe`: for a nonempty class bounded on the sample, the
  complexity is the real number `2⁻ⁿ ∑_σ sup_t n⁻¹ ∑ i, σ_i f t (z i)`, with real suprema.
* `TauCeti.measurable_toReal_empiricalRademacherComplexity`: the complexity of a countable bounded
  class of measurable functions is a measurable function of the sample.
* `TauCeti.abs_toReal_empiricalRademacherComplexity_sub_le`: the complexity of a class with values
  in `[a, b]` has bounded differences `(b - a) / n`.
* `TauCeti.integral_iSup_empiricalMean_sub_le`,
  `TauCeti.integral_iSup_integral_sub_empiricalMean_le`: the two bounds in expectation.
* `TauCeti.measureReal_lt_iSup_abs_empiricalMean_sub_le`: the two-sided bound in probability,
  with the expected complexity.
* `TauCeti.measureReal_lt_iSup_integral_sub_empiricalMean_le`: the one-sided bound in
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

namespace TauCeti

variable {T Z : Type*} {n : ℕ}

/-! ### The empirical Rademacher complexity of a bounded class -/

/-- Negating the class does not change its empirical Rademacher complexity: the sign vectors `σ`
and `!σ` have opposite Rademacher sums. -/
@[simp]
theorem empiricalRademacherComplexity_neg (f : T → Z → ℝ) (z : Fin n → Z) :
    empiricalRademacherComplexity (fun t w ↦ -f t w) z = empiricalRademacherComplexity f z := by
  simp only [empiricalRademacherComplexity_def]
  congr 1
  refine Fintype.sum_equiv (Equiv.piCongrRight fun _ ↦ Equiv.boolNot) _ _ fun σ ↦ ?_
  simp [labelSign_not]

/-- A normalized Rademacher sum of a vector bounded by `M` is bounded by `|M|`. -/
private theorem abs_inv_mul_sum_labelSign_mul_le (σ : Fin n → Bool) {x : Fin n → ℝ} {M : ℝ}
    (hx : ∀ i, |x i| ≤ M) : |(n : ℝ)⁻¹ * ∑ i, labelSign (σ i) * x i| ≤ |M| := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  calc |(n : ℝ)⁻¹ * ∑ i, labelSign (σ i) * x i|
      ≤ (n : ℝ)⁻¹ * ∑ _ : Fin n, M := by
        rw [abs_mul, abs_inv, Nat.abs_cast]
        gcongr
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ ↦ ?_)
        rw [abs_mul, abs_labelSign, one_mul]
        exact hx i
    _ = M := by
        rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
          inv_mul_cancel_left₀ (Nat.cast_ne_zero.2 hn.ne')]
    _ ≤ |M| := le_abs_self M

/-- The Rademacher suprema of a class bounded by `M` on the sample are bounded above. -/
private theorem bddAbove_range_inv_mul_sum_labelSign_mul (f : T → Z → ℝ) (z : Fin n → Z)
    (σ : Fin n → Bool) {M : ℝ} (hM : ∀ t i, |f t (z i)| ≤ M) :
    BddAbove (Set.range fun t ↦ (n : ℝ)⁻¹ * ∑ i, labelSign (σ i) * f t (z i)) :=
  ⟨|M|, Set.forall_mem_range.2 fun t ↦
    (le_abs_self _).trans (abs_inv_mul_sum_labelSign_mul_le σ (hM t))⟩

/-- For a nonempty class whose values on the sample are bounded, every supremum in the empirical
Rademacher complexity is finite, and the complexity is the real number
`2⁻ⁿ ∑_σ sup_t n⁻¹ ∑ i, σ_i f t (z i)`, the suprema taken in `ℝ`. -/
theorem empiricalRademacherComplexity_eq_coe [Nonempty T] (f : T → Z → ℝ) (z : Fin n → Z)
    {M : ℝ} (hM : ∀ t i, |f t (z i)| ≤ M) :
    empiricalRademacherComplexity f z = ((((2 : ℝ) ^ n)⁻¹ *
      ∑ σ : Fin n → Bool, ⨆ t, (n : ℝ)⁻¹ * ∑ i, labelSign (σ i) * f t (z i) : ℝ) : EReal) := by
  rw [empiricalRademacherComplexity_def, EReal.coe_mul, EReal.coe_finsetSum]
  congr 1
  refine sum_congr rfl fun σ _ ↦ ?_
  exact (Monotone.map_ciSup_of_continuousAt continuous_coe_real_ereal.continuousAt
    EReal.coe_strictMono.monotone (bddAbove_range_inv_mul_sum_labelSign_mul f z σ hM)).symm

/-- The real value of the empirical Rademacher complexity of a class bounded by `M` is bounded by
`|M|`. -/
private theorem abs_toReal_empiricalRademacherComplexity_le (f : T → Z → ℝ) (z : Fin n → Z)
    {M : ℝ} (hM : ∀ t w, |f t w| ≤ M) : |(empiricalRademacherComplexity f z).toReal| ≤ |M| := by
  rcases isEmpty_or_nonempty T with hT | hT
  · simp
  rw [empiricalRademacherComplexity_eq_coe f z fun t i ↦ hM t (z i), EReal.toReal_coe]
  have hS (σ : Fin n → Bool) :
      |⨆ t, (n : ℝ)⁻¹ * ∑ i, labelSign (σ i) * f t (z i)| ≤ |M| :=
    Real.abs_iSup_le_of_abs_le (abs_nonneg M) fun t ↦
      abs_inv_mul_sum_labelSign_mul_le σ fun i ↦ hM t (z i)
  calc |((2 : ℝ) ^ n)⁻¹ * ∑ σ : Fin n → Bool, ⨆ t, (n : ℝ)⁻¹ * ∑ i, labelSign (σ i) * f t (z i)|
      ≤ ((2 : ℝ) ^ n)⁻¹ * ∑ _ : Fin n → Bool, |M| := by
        rw [abs_mul, abs_of_pos (by positivity)]
        gcongr
        exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun σ _ ↦ hS σ)
    _ = |M| := by
        rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
          nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, inv_mul_cancel_left₀ (by positivity)]

/-- The empirical Rademacher complexity of a countable class of measurable functions, bounded by
`M`, is a measurable function of the sample. -/
theorem measurable_toReal_empiricalRademacherComplexity [MeasurableSpace Z] [Countable T]
    {f : T → Z → ℝ} (hf : ∀ t, Measurable (f t)) {M : ℝ} (hM : ∀ t w, |f t w| ≤ M) :
    Measurable fun z : Fin n → Z ↦ (empiricalRademacherComplexity f z).toReal := by
  rcases isEmpty_or_nonempty T with hT | hT
  · simp
  simp_rw [empiricalRademacherComplexity_eq_coe f _ fun t _ ↦ hM t _, EReal.toReal_coe]
  refine Measurable.const_mul (Finset.measurable_sum _ fun σ _ ↦ Measurable.iSup fun t ↦ ?_) _
  fun_prop

/-- Changing the coordinate `i` of the sample changes each normalized Rademacher sum of a function
with values in `[a, b]` by at most `(b - a) / n`. -/
private theorem abs_inv_mul_sum_labelSign_mul_sub_le {g : Z → ℝ} {a b : ℝ}
    (hg : ∀ w, g w ∈ Set.Icc a b) (σ : Fin n → Bool) {i : Fin n} {x x' : Fin n → Z}
    (hx : ∀ l, l ≠ i → x l = x' l) :
    |(n : ℝ)⁻¹ * ∑ l, labelSign (σ l) * g (x l) - (n : ℝ)⁻¹ * ∑ l, labelSign (σ l) * g (x' l)| ≤
      (b - a) / n := by
  rw [← mul_sub, ← sum_sub_distrib, sum_eq_single i (fun l _ hl ↦ by rw [hx l hl, sub_self])
    (fun h ↦ absurd (mem_univ i) h), ← mul_sub, abs_mul, abs_mul, abs_labelSign, one_mul,
    abs_inv, Nat.abs_cast, inv_mul_eq_div]
  gcongr
  exact abs_sub_le_iff.2 ⟨by linarith [(hg (x i)).2, (hg (x' i)).1],
    by linarith [(hg (x i)).1, (hg (x' i)).2]⟩

/-- **Bounded differences of the empirical Rademacher complexity.** For a class with values in
`[a, b]`, changing one point of the sample changes the empirical Rademacher complexity by at most
`(b - a) / n`. -/
theorem abs_toReal_empiricalRademacherComplexity_sub_le [Nonempty T] {f : T → Z → ℝ} {a b : ℝ}
    (hf : ∀ t w, f t w ∈ Set.Icc a b) (i : Fin n) {x x' : Fin n → Z}
    (hx : ∀ l, l ≠ i → x l = x' l) :
    |(empiricalRademacherComplexity f x).toReal - (empiricalRademacherComplexity f x').toReal| ≤
      (b - a) / n := by
  have hM : ∀ t w, |f t w| ≤ max |a| |b| := fun t w ↦ abs_le_max_abs_abs (hf t w).1 (hf t w).2
  have hc : 0 ≤ (b - a) / n := div_nonneg (sub_nonneg.2 ((hf (Classical.arbitrary T) (x i)).1.trans
    (hf (Classical.arbitrary T) (x i)).2)) n.cast_nonneg
  rw [empiricalRademacherComplexity_eq_coe f x fun t l ↦ hM t (x l),
    empiricalRademacherComplexity_eq_coe f x' fun t l ↦ hM t (x' l), EReal.toReal_coe,
    EReal.toReal_coe, ← mul_sub, ← sum_sub_distrib, abs_mul, abs_of_pos (by positivity)]
  calc ((2 : ℝ) ^ n)⁻¹ * |∑ σ : Fin n → Bool, ((⨆ t, (n : ℝ)⁻¹ * ∑ l, labelSign (σ l) * f t (x l)) -
        ⨆ t, (n : ℝ)⁻¹ * ∑ l, labelSign (σ l) * f t (x' l))|
      ≤ ((2 : ℝ) ^ n)⁻¹ * ∑ _ : Fin n → Bool, (b - a) / n := by
        gcongr
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun σ _ ↦ ?_)
        exact Real.abs_iSup_sub_iSup_le_of_abs_le hc fun t ↦
          abs_inv_mul_sum_labelSign_mul_sub_le (hf t) σ hx
    _ = (b - a) / n := by
        rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
          nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, inv_mul_cancel_left₀ (by positivity)]

/-! ### Symmetrization -/

section Symmetrization

/-- The empirical mean of a function bounded by `M` is bounded by `M`, on a nonempty sample. -/
private theorem abs_empiricalMean_le_of_abs_le [NeZero n] {g : Z → ℝ} {M : ℝ}
    (hg : ∀ w, |g w| ≤ M) (z : Fin n → Z) : |empiricalMean g z| ≤ M := by
  rw [empiricalMean_eq_expect]
  exact (abs_expect_le _ _).trans (expect_le univ_nonempty fun i _ ↦ hg (z i))

/-- Changing the coordinate `i` of the sample changes the empirical mean of a function with values
in `[a, b]` by at most `(b - a) / n`. -/
private theorem abs_empiricalMean_sub_empiricalMean_le {g : Z → ℝ} {a b : ℝ}
    (hg : ∀ w, g w ∈ Set.Icc a b) {i : Fin n} {x x' : Fin n → Z}
    (hx : ∀ l, l ≠ i → x l = x' l) :
    |empiricalMean g x - empiricalMean g x'| ≤ (b - a) / n := by
  simpa [empiricalMean_def, div_eq_inv_mul, labelSign_true] using
    abs_inv_mul_sum_labelSign_mul_sub_le hg (fun _ ↦ true) hx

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
Rademacher sums of the two samples, with the signs `σ` and `!σ`; averaging the suprema over the
sign vectors bounds the symmetrized supremum by the sum of the two empirical Rademacher
complexities. -/
private theorem inv_two_pow_mul_sum_iSup_swapCoords_le [Nonempty T] {f : T → Z → ℝ} {M : ℝ}
    (hM : ∀ t w, |f t w| ≤ M) (q : (Fin n → Z) × (Fin n → Z)) :
    ((2 : ℝ) ^ n)⁻¹ * ∑ σ : Fin n → Bool,
        ⨆ t, (empiricalMean (f t) (swapCoords σ q).1 - empiricalMean (f t) (swapCoords σ q).2) ≤
      (empiricalRademacherComplexity f q.1).toReal +
        (empiricalRademacherComplexity f q.2).toReal := by
  set S : (Fin n → Bool) → (Fin n → Z) → ℝ :=
    fun σ z ↦ ⨆ t, (n : ℝ)⁻¹ * ∑ i, labelSign (σ i) * f t (z i)
  rw [empiricalRademacherComplexity_eq_coe f q.1 fun t i ↦ hM t _,
    empiricalRademacherComplexity_eq_coe f q.2 fun t i ↦ hM t _, EReal.toReal_coe,
    EReal.toReal_coe, ← mul_add]
  gcongr
  calc ∑ σ : Fin n → Bool,
        ⨆ t, (empiricalMean (f t) (swapCoords σ q).1 - empiricalMean (f t) (swapCoords σ q).2)
      ≤ ∑ σ : Fin n → Bool, (S σ q.1 + S (fun i ↦ !σ i) q.2) := sum_le_sum fun σ _ ↦ by
        refine ciSup_le fun t ↦ ?_
        rw [empiricalMean_swapCoords_sub]
        refine le_trans (le_of_eq ?_) (add_le_add
          (le_ciSup (bddAbove_range_inv_mul_sum_labelSign_mul f q.1 σ fun t i ↦ hM t _) t)
          (le_ciSup (bddAbove_range_inv_mul_sum_labelSign_mul f q.2 (fun i ↦ !σ i)
            fun t i ↦ hM t _) t))
        simp only [labelSign_not, neg_mul, sum_neg_distrib, mul_sub, sum_sub_distrib]
        ring
    _ = ∑ σ, S σ q.1 + ∑ σ, S σ q.2 := by
        rw [sum_add_distrib]
        congr 1
        exact Fintype.sum_equiv (Equiv.piCongrRight fun _ ↦ Equiv.boolNot) _ _ fun σ ↦ rfl

variable [MeasurableSpace Z]

/-- The supremum over a class bounded by `M` of the gap between the empirical means of two
samples is a measurable function of the pair, bounded by `2 M`. -/
private theorem measurable_iSup_empiricalMean_sub_empiricalMean_and_abs_le [Countable T]
    [Nonempty T] [NeZero n] {f : T → Z → ℝ} (hf : ∀ t, Measurable (f t)) {M : ℝ}
    (hM : ∀ t w, |f t w| ≤ M) :
    Measurable (fun q : (Fin n → Z) × (Fin n → Z) ↦
        ⨆ t, (empiricalMean (f t) q.1 - empiricalMean (f t) q.2)) ∧
      ∀ q : (Fin n → Z) × (Fin n → Z),
        |⨆ t, (empiricalMean (f t) q.1 - empiricalMean (f t) q.2)| ≤ 2 * M := by
  refine ⟨Measurable.iSup fun t ↦ ((measurable_empiricalMean (hf t)).comp measurable_fst).sub
    ((measurable_empiricalMean (hf t)).comp measurable_snd), fun q ↦ ?_⟩
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM (Classical.arbitrary T) (q.1 0))
  refine Real.abs_iSup_le_of_abs_le (by positivity) fun t ↦ ?_
  linarith [abs_sub (empiricalMean (f t) q.1) (empiricalMean (f t) q.2),
    abs_empiricalMean_le_of_abs_le (hM t) q.1, abs_empiricalMean_le_of_abs_le (hM t) q.2]

/-- The gap between the empirical mean of a function bounded by `M` and its mean under a
probability measure is bounded by `2 M`. -/
private theorem abs_empiricalMean_sub_integral_le [NeZero n] (P : Measure Z)
    [IsProbabilityMeasure P] {g : Z → ℝ} {M : ℝ} (hg : ∀ w, |g w| ≤ M) (z : Fin n → Z) :
    |empiricalMean g z - ∫ w, g w ∂P| ≤ 2 * M := by
  have hP : |∫ w, g w ∂P| ≤ M := by
    simpa using norm_integral_le_of_norm_le_const (μ := P)
      (ae_of_all _ fun w ↦ (Real.norm_eq_abs _).trans_le (hg w))
  linarith [abs_sub (empiricalMean g z) (∫ w, g w ∂P), abs_empiricalMean_le_of_abs_le hg z]

/-- **The ghost sample.** `P f_t` is the mean of the empirical mean of `f t` over an independent
sample `z'`, so the expected supremum of `P_n f_t (z) - P f_t` is at most the expected supremum of
`P_n f_t (z) - P_n f_t (z')`. -/
private theorem integral_iSup_empiricalMean_sub_le_integral_prod [Countable T] [Nonempty T]
    [NeZero n] (P : Measure Z) [IsProbabilityMeasure P] {f : T → Z → ℝ}
    (hf : ∀ t, Measurable (f t)) {M : ℝ} (hM : ∀ t w, |f t w| ≤ M) :
    ∫ z, ⨆ t, (empiricalMean (f t) z - ∫ w, f t w ∂P) ∂(Measure.pi fun _ : Fin n ↦ P) ≤
      ∫ q, ⨆ t, (empiricalMean (f t) q.1 - empiricalMean (f t) q.2)
        ∂((Measure.pi fun _ : Fin n ↦ P).prod (Measure.pi fun _ : Fin n ↦ P)) := by
  set μ := Measure.pi fun _ : Fin n ↦ P
  obtain ⟨hDm, hDabs⟩ := measurable_iSup_empiricalMean_sub_empiricalMean_and_abs_le (n := n) hf hM
  have hDi := Integrable.of_bound hDm.aestronglyMeasurable (2 * M)
    (ae_of_all (μ.prod μ) fun q ↦ (Real.norm_eq_abs _).trans_le (hDabs q))
  have hfi (t : T) : Integrable (f t) P := Integrable.of_bound (hf t).aestronglyMeasurable M
    (ae_of_all _ fun w ↦ (Real.norm_eq_abs _).trans_le (hM t w))
  obtain ⟨w₀⟩ := nonempty_of_isProbabilityMeasure P
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM (Classical.arbitrary T) w₀)
  rw [integral_prod _ hDi]
  refine integral_mono (Integrable.of_bound (Measurable.iSup fun t ↦
    (measurable_empiricalMean (hf t)).sub_const _).aestronglyMeasurable (2 * M)
      (ae_of_all _ fun z ↦ (Real.norm_eq_abs _).trans_le (Real.abs_iSup_le_of_abs_le
        (by positivity) fun t ↦ abs_empiricalMean_sub_integral_le P (hM t) z)))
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
                abs_empiricalMean_le_of_abs_le (hM t) z,
                abs_empiricalMean_le_of_abs_le (hM t) z'])⟩ t

/-- **Exchanging coordinates between two samples.** Exchanging `q.1 i` and `q.2 i` for the
indices in any set preserves the law of a pair of independent samples, so the expected
symmetrized supremum is its average over the sign vectors, which is at most twice the expected
empirical Rademacher complexity. -/
private theorem integral_prod_iSup_empiricalMean_sub_le [Countable T] [Nonempty T] [NeZero n]
    (P : Measure Z) [IsProbabilityMeasure P] {f : T → Z → ℝ} (hf : ∀ t, Measurable (f t))
    {M : ℝ} (hM : ∀ t w, |f t w| ≤ M) :
    ∫ q, ⨆ t, (empiricalMean (f t) q.1 - empiricalMean (f t) q.2)
        ∂((Measure.pi fun _ : Fin n ↦ P).prod (Measure.pi fun _ : Fin n ↦ P)) ≤
      2 * ∫ z, (empiricalRademacherComplexity f z).toReal ∂(Measure.pi fun _ : Fin n ↦ P) := by
  set μ := Measure.pi fun _ : Fin n ↦ P
  set D : (Fin n → Z) × (Fin n → Z) → ℝ :=
    fun q ↦ ⨆ t, (empiricalMean (f t) q.1 - empiricalMean (f t) q.2)
  obtain ⟨hDm, hDabs⟩ := measurable_iSup_empiricalMean_sub_empiricalMean_and_abs_le (n := n) hf hM
  have hDσi (σ : Fin n → Bool) : Integrable (fun q ↦ D (swapCoords σ q)) (μ.prod μ) :=
    Integrable.of_bound (hDm.comp (measurable_swapCoords σ)).aestronglyMeasurable (2 * M)
      (ae_of_all _ fun _ ↦ (Real.norm_eq_abs _).trans_le (hDabs _))
  have hswap (σ : Fin n → Bool) :
      ∫ q, D (swapCoords σ q) ∂(μ.prod μ) = ∫ q, D q ∂(μ.prod μ) := by
    simpa using (measurePreserving_swapCoordsEquiv (fun _ : Fin n ↦ P) σ).integral_comp' D
  have hRi : Integrable (fun z ↦ (empiricalRademacherComplexity f z).toReal) μ :=
    Integrable.of_bound (measurable_toReal_empiricalRademacherComplexity hf hM).aestronglyMeasurable
      |M| (ae_of_all _ fun z ↦ abs_toReal_empiricalRademacherComplexity_le f z hM)
  calc ∫ q, D q ∂(μ.prod μ)
      = ∫ q, ((2 : ℝ) ^ n)⁻¹ * ∑ σ : Fin n → Bool, D (swapCoords σ q) ∂(μ.prod μ) := by
        rw [integral_const_mul, integral_finsetSum _ fun σ _ ↦ hDσi σ]
        simp only [hswap, sum_const, card_univ, Fintype.card_fun, Fintype.card_bool,
          Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
        rw [inv_mul_cancel_left₀ (by positivity)]
    _ ≤ ∫ q, ((empiricalRademacherComplexity f q.1).toReal +
          (empiricalRademacherComplexity f q.2).toReal) ∂(μ.prod μ) :=
        integral_mono ((integrable_finsetSum _ fun σ _ ↦ hDσi σ).const_mul _)
          ((hRi.comp_fst μ).add (hRi.comp_snd μ)) (inv_two_pow_mul_sum_iSup_swapCoords_le hM)
    _ = 2 * ∫ z, (empiricalRademacherComplexity f z).toReal ∂μ := by
        rw [integral_add (hRi.comp_fst μ) (hRi.comp_snd μ),
          integral_fun_fst fun z ↦ (empiricalRademacherComplexity f z).toReal,
          integral_fun_snd fun z ↦ (empiricalRademacherComplexity f z).toReal]
        simp only [probReal_univ, one_smul]
        ring

/-- **Symmetrization.** For a countable class of measurable functions with values in `[a, b]` and
an i.i.d. sample of size `n ≥ 1` from a probability measure `P`, the expected supremum of
`P_n f_t - P f_t` is at most twice the expected empirical Rademacher complexity. -/
theorem integral_iSup_empiricalMean_sub_le [Countable T] (P : Measure Z) [IsProbabilityMeasure P]
    {f : T → Z → ℝ} (hf : ∀ t, Measurable (f t)) {a b : ℝ} (hab : ∀ t w, f t w ∈ Set.Icc a b)
    (hn : 0 < n) :
    ∫ z, ⨆ t, (empiricalMean (f t) z - ∫ w, f t w ∂P) ∂(Measure.pi fun _ : Fin n ↦ P) ≤
      2 * ∫ z, (empiricalRademacherComplexity f z).toReal ∂(Measure.pi fun _ : Fin n ↦ P) := by
  rcases isEmpty_or_nonempty T with hT | hT
  · simp
  have : NeZero n := ⟨hn.ne'⟩
  have hM : ∀ t w, |f t w| ≤ max |a| |b| := fun t w ↦ abs_le_max_abs_abs (hab t w).1 (hab t w).2
  exact (integral_iSup_empiricalMean_sub_le_integral_prod P hf hM).trans
    (integral_prod_iSup_empiricalMean_sub_le P hf hM)

/-- **Symmetrization, lower deviations.** For a countable class of measurable functions with
values in `[a, b]` and an i.i.d. sample of size `n ≥ 1` from a probability measure `P`, the
expected supremum of `P f_t - P_n f_t` is at most twice the expected empirical Rademacher
complexity. -/
theorem integral_iSup_integral_sub_empiricalMean_le [Countable T] (P : Measure Z)
    [IsProbabilityMeasure P] {f : T → Z → ℝ} (hf : ∀ t, Measurable (f t)) {a b : ℝ}
    (hab : ∀ t w, f t w ∈ Set.Icc a b) (hn : 0 < n) :
    ∫ z, ⨆ t, (∫ w, f t w ∂P - empiricalMean (f t) z) ∂(Measure.pi fun _ : Fin n ↦ P) ≤
      2 * ∫ z, (empiricalRademacherComplexity f z).toReal ∂(Measure.pi fun _ : Fin n ↦ P) := by
  have h := integral_iSup_empiricalMean_sub_le P (f := fun t w ↦ -f t w) (fun t ↦ (hf t).neg)
    (a := -b) (b := -a) (fun t w ↦ ⟨neg_le_neg (hab t w).2, neg_le_neg (hab t w).1⟩) hn
  simp only [empiricalRademacherComplexity_neg, integral_neg, empiricalMean_eq_expect,
    expect_neg_distrib, sub_neg_eq_add, neg_add_eq_sub] at h
  simpa only [empiricalMean_eq_expect] using h

/-! ### The bounds in probability -/

/-- McDiarmid's upper tail for a function of an i.i.d. sample of size `n` whose coordinate
oscillations are at most `d / n`: it exceeds its mean by more than `d √(log (1 / δ) / (2 n))`
with probability at most `δ`. -/
private theorem measureReal_integral_add_lt_le (P : Measure Z) [IsProbabilityMeasure P]
    {F : (Fin n → Z) → ℝ} (hF : Measurable F) {d : ℝ} (hd : 0 ≤ d)
    (hbd : ∀ i (x x' : Fin n → Z), (∀ l, l ≠ i → x l = x' l) → |F x - F x'| ≤ d / n)
    {δ : ℝ} (hδ : 0 < δ) :
    (Measure.pi fun _ : Fin n ↦ P).real {z | ∫ y, F y ∂(Measure.pi fun _ : Fin n ↦ P) +
      d * √(Real.log (1 / δ) / (2 * n)) < F z} ≤ δ := by
  set μ := Measure.pi fun _ : Fin n ↦ P
  set t := d * √(Real.log (1 / δ) / (2 * n))
  have ht : 0 ≤ t := by positivity
  rcases le_or_gt 1 δ with hδ1 | hδ1
  · exact measureReal_le_one.trans hδ1
  rcases eq_or_ne (d / n) 0 with hc | hc
  · -- no oscillation: `F` is constant
    have hconst (z : Fin n → Z) : F z = ∫ y, F y ∂μ :=
      μ.eq_integral_of_bounded_differences_of_sum_sq_eq_zero (fun y ↦ y) F (fun _ ↦ d / n) hbd
        (by simp [hc]) z
    have hempty : {z | ∫ y, F y ∂μ + t < F z} = ∅ :=
      Set.eq_empty_of_forall_notMem fun z hz ↦ by
        rw [Set.mem_ofPred_eq, ← hconst z] at hz
        linarith
    rw [hempty, measureReal_empty]
    exact hδ.le
  have hn : (0 : ℝ) < n := by
    rcases (Nat.cast_nonneg n : (0 : ℝ) ≤ n).eq_or_lt with h | h
    · exact absurd (by rw [← h, div_zero]) hc
    · exact h
  have hd' : 0 < d := hd.lt_of_ne fun h ↦ hc (by rw [← h, zero_div])
  have hL : 0 ≤ Real.log (1 / δ) := Real.log_nonneg (by rw [le_div_iff₀ hδ]; linarith)
  have htail := (Probability.hasSubgaussianMGF_of_bounded_differences (fun _ : Fin n ↦ P) F hF
    (fun _ ↦ d / n) hbd).measure_ge_le ht
  have hv : ((∑ _ : Fin n, (d / n).toNNReal ^ 2 / 4 : NNReal) : ℝ) = d ^ 2 / (4 * n) := by
    push_cast [Real.coe_toNNReal _ (div_nonneg hd hn.le)]
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  have hexp : -t ^ 2 / (2 * ((∑ _ : Fin n, (d / n).toNNReal ^ 2 / 4 : NNReal) : ℝ)) =
      -Real.log (1 / δ) := by
    rw [hv, mul_pow, Real.sq_sqrt (by positivity)]
    field_simp
    ring
  rw [hexp, Real.exp_neg, Real.exp_log (by positivity), one_div, inv_inv] at htail
  refine (measureReal_mono fun z hz ↦ ?_).trans htail
  simp only [Set.mem_ofPred_eq] at hz ⊢
  linarith

/-- McDiarmid's inequality for the supremum of `P f_t - P_n f_t` over a countable class with values
in `[a, b]`: changing one sample point moves it by at most `(b - a) / n`. -/
private theorem measureReal_integral_add_lt_iSup_integral_sub_empiricalMean_le [Countable T]
    (P : Measure Z) [IsProbabilityMeasure P] {f : T → Z → ℝ} (hf : ∀ t, Measurable (f t))
    {a b : ℝ} (hab : ∀ t w, f t w ∈ Set.Icc a b) (hab' : a ≤ b) {δ : ℝ} (hδ : 0 < δ) :
    (Measure.pi fun _ : Fin n ↦ P).real {z |
      ∫ y, ⨆ t, (∫ w, f t w ∂P - empiricalMean (f t) y) ∂(Measure.pi fun _ : Fin n ↦ P) +
        (b - a) * √(Real.log (1 / δ) / (2 * n)) <
      ⨆ t, (∫ w, f t w ∂P - empiricalMean (f t) z)} ≤ δ :=
  measureReal_integral_add_lt_le P
    (Measurable.iSup fun t ↦ (measurable_empiricalMean (hf t)).const_sub _) (sub_nonneg.2 hab')
    (fun _ _ _ hx ↦ Real.abs_iSup_sub_iSup_le_of_abs_le
      (div_nonneg (sub_nonneg.2 hab') n.cast_nonneg) fun t ↦ by
        rw [sub_sub_sub_cancel_left, abs_sub_comm]
        exact abs_empiricalMean_sub_empiricalMean_le (hab t) hx) hδ

/-- **The Rademacher bound in probability.** For a countable nonempty class of measurable functions
with values in `[a, b]`, an i.i.d. sample of size `n ≥ 1` from a probability measure `P` and
`δ > 0`, with probability at least `1 - δ` every member satisfies
`|P_n f_t - P f_t| ≤ 2 E R̂ + (b - a) √(log (2 / δ) / (2 n))`, where `E R̂` is the expected
empirical Rademacher complexity. -/
theorem measureReal_lt_iSup_abs_empiricalMean_sub_le [Countable T] [Nonempty T] (P : Measure Z)
    [IsProbabilityMeasure P] {f : T → Z → ℝ} (hf : ∀ t, Measurable (f t)) {a b : ℝ}
    (hab : ∀ t w, f t w ∈ Set.Icc a b) (hn : 0 < n) {δ : ℝ} (hδ : 0 < δ) :
    (Measure.pi fun _ : Fin n ↦ P).real {z |
      2 * ∫ z', (empiricalRademacherComplexity f z').toReal ∂(Measure.pi fun _ : Fin n ↦ P) +
        (b - a) * √(Real.log (2 / δ) / (2 * n)) <
      ⨆ t, |empiricalMean (f t) z - ∫ w, f t w ∂P|} ≤ δ := by
  have : NeZero n := ⟨hn.ne'⟩
  obtain ⟨w₀⟩ := nonempty_of_isProbabilityMeasure P
  have hab' : a ≤ b := (hab (Classical.arbitrary T) w₀).1.trans (hab _ w₀).2
  have hM : ∀ t w, |f t w| ≤ max |a| |b| := fun t w ↦ abs_le_max_abs_abs (hab t w).1 (hab t w).2
  -- the upper deviations, by McDiarmid's inequality
  have hp := measureReal_integral_add_lt_le P
    (F := fun z : Fin n → Z ↦ ⨆ t, (empiricalMean (f t) z - ∫ w, f t w ∂P))
    (Measurable.iSup fun t ↦ (measurable_empiricalMean (hf t)).sub_const _) (sub_nonneg.2 hab')
    (fun _ _ _ hx ↦ Real.abs_iSup_sub_iSup_le_of_abs_le
      (div_nonneg (sub_nonneg.2 hab') n.cast_nonneg) fun t ↦ by
        rw [sub_sub_sub_cancel_right]
        exact abs_empiricalMean_sub_empiricalMean_le (hab t) hx) (half_pos hδ)
  have hm := measureReal_integral_add_lt_iSup_integral_sub_empiricalMean_le (n := n) P hf hab hab'
    (half_pos hδ)
  have hEp := integral_iSup_empiricalMean_sub_le P hf hab hn
  have hEm := integral_iSup_integral_sub_empiricalMean_le P hf hab hn
  rw [one_div_div] at hp hm
  refine (measureReal_mono fun z hz ↦ ?_).trans
    ((measureReal_union_le _ _).trans ((add_le_add hp hm).trans_eq (add_halves δ)))
  -- a large two-sided deviation is a large upper or lower deviation
  rw [Set.mem_ofPred_eq] at hz
  obtain ⟨t, ht⟩ := exists_lt_of_lt_ciSup hz
  have hbdd (s : ℝ) (hs : |s| = 1) : BddAbove (Set.range fun t ↦
      s * (empiricalMean (f t) z - ∫ w, f t w ∂P)) :=
    ⟨2 * max |a| |b|, Set.forall_mem_range.2 fun t ↦ (le_abs_self _).trans (by
      rw [abs_mul, hs, one_mul]; exact abs_empiricalMean_sub_integral_le P (hM t) z)⟩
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

/-- **The Rademacher bound in probability, with the empirical complexity.** For a countable
nonempty class of measurable functions with values in `[a, b]`, an i.i.d. sample `z` of size
`n ≥ 1` from a probability measure `P` and `δ > 0`, with probability at least `1 - δ` every member
satisfies `P f_t - P_n f_t ≤ 2 R̂(z) + 3 (b - a) √(log (2 / δ) / (2 n))`, where `R̂(z)` is the
empirical Rademacher complexity of the class on the sample. -/
theorem measureReal_lt_iSup_integral_sub_empiricalMean_le [Countable T] [Nonempty T]
    (P : Measure Z) [IsProbabilityMeasure P] {f : T → Z → ℝ} (hf : ∀ t, Measurable (f t))
    {a b : ℝ} (hab : ∀ t w, f t w ∈ Set.Icc a b) (hn : 0 < n) {δ : ℝ} (hδ : 0 < δ) :
    (Measure.pi fun _ : Fin n ↦ P).real {z |
      2 * (empiricalRademacherComplexity f z).toReal +
        3 * (b - a) * √(Real.log (2 / δ) / (2 * n)) <
      ⨆ t, (∫ w, f t w ∂P - empiricalMean (f t) z)} ≤ δ := by
  obtain ⟨w₀⟩ := nonempty_of_isProbabilityMeasure P
  have hab' : a ≤ b := (hab (Classical.arbitrary T) w₀).1.trans (hab _ w₀).2
  have hM : ∀ t w, |f t w| ≤ max |a| |b| := fun t w ↦ abs_le_max_abs_abs (hab t w).1 (hab t w).2
  have hE := integral_iSup_integral_sub_empiricalMean_le P hf hab hn
  have hm := measureReal_integral_add_lt_iSup_integral_sub_empiricalMean_le (n := n) P hf hab hab'
    (half_pos hδ)
  -- the lower deviation of the empirical complexity, by McDiarmid's inequality
  have hr := measureReal_integral_add_lt_le P
    (F := fun z : Fin n → Z ↦ -(empiricalRademacherComplexity f z).toReal)
    (measurable_toReal_empiricalRademacherComplexity hf hM).neg (sub_nonneg.2 hab')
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
