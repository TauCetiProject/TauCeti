/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Bernoulli
public import TauCeti.Data.Fin.Tuple.Rank
import TauCeti.Algebra.BigOperators.Intervals
import TauCeti.Probability.Distributions.Bernoulli.Basic
import TauCeti.Probability.Distributions.OrderStatistic.Ranks

/-!
# The Wilcoxon signed-rank statistic

For a sample `x : Fin n → ℝ`, the *Wilcoxon signed-rank statistic* `W⁺ = signedRankStatistic x`
is the sum of the absolute ranks `TauCeti.absRank x i` of the positive observations. For an
i.i.d. sample from a symmetric law with null singletons, the signs of the observations are fair
coin flips independent of the absolute ranks (`MeasureTheory.Measure.measure_signs_absRank_eq`),
so `W⁺` has the law of `∑ j, (j + 1) B j` for independent Bernoulli variables `B j ∈ {0, 1}`
with success probability `1/2`. Hence `E W⁺ = n(n + 1)/4` and `Var W⁺ = n(n + 1)(2n + 1)/24`.

Van der Vaart's signed rank statistic `∑ i, absRank x i · sign (x i)` is `2 W⁺ - n(n + 1)/2`
when no observation vanishes and the absolute values `|x i|` are distinct, hence almost surely
under the null hypothesis; it has null mean `0`.

## Main definitions

* `TauCeti.signedRankStatistic x`: the Wilcoxon signed-rank statistic `W⁺`.

## Main results

* `TauCeti.signedRankStatistic_eq_card`: `W⁺ = #{(i, j) | 0 < x j, |x i| ≤ x j}`.
* `TauCeti.signedRankStatistic_eq_sum_perm_symm`: on a sample with signs `b` and absolute ranks
  `σ + 1`, `W⁺ = ∑ j, (j + 1) 1_{b (σ⁻¹ j)}`.
* `MeasureTheory.Measure.map_signedRankStatistic_pi`: the null law of `W⁺`.
* `MeasureTheory.Measure.integral_variance_signedRankStatistic`: the null mean and variance of `W⁺`.

## References

* M. Hollander, D. A. Wolfe and E. Chicken, *Nonparametric Statistical Methods*, 3rd ed.,
  Wiley, 2014, Section 3.1, (3.7)–(3.8), pp. 41–42.
* A. W. van der Vaart, *Asymptotic Statistics*, Cambridge University Press, 1998, Section 13.1.
-/

public section

open MeasureTheory ProbabilityTheory Finset TauCeti.Probability
open scoped ENNReal

namespace TauCeti

variable {n : ℕ}

/-- The Wilcoxon signed-rank statistic `W⁺ = ∑_{i : 0 < x i} absRank x i`. -/
noncomputable def signedRankStatistic (x : Fin n → ℝ) : ℝ :=
  ∑ i, if 0 < x i then (absRank x i : ℝ) else 0

/-- The defining formula of the Wilcoxon signed-rank statistic. -/
theorem signedRankStatistic_def (x : Fin n → ℝ) :
    signedRankStatistic x = ∑ i, if 0 < x i then (absRank x i : ℝ) else 0 :=
  (rfl)

/-- The Wilcoxon signed-rank statistic is the number of ordered pairs `(i, j)` with `0 < x j` and
`|x i| ≤ x j`. -/
theorem signedRankStatistic_eq_card (x : Fin n → ℝ) :
    signedRankStatistic x = #{p : Fin n × Fin n | 0 < x p.2 ∧ |x p.1| ≤ x p.2} := by
  rw [signedRankStatistic_def, card_filter, Fintype.sum_prod_type_right, Nat.cast_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  split_ifs with h
  · simp [absRank_def, h, abs_of_pos h]
  · simp [h]

/-- The Wilcoxon signed-rank statistic is measurable. -/
@[fun_prop]
theorem measurable_signedRankStatistic : Measurable (signedRankStatistic (n := n)) :=
  Finset.measurable_sum _ fun i _ ↦ Measurable.ite
    (measurableSet_lt measurable_const (measurable_pi_apply i))
    (measurable_from_nat.comp (measurable_absRank i)) measurable_const

/-- On a sample with signs `b` and absolute ranks `σ + 1`, the Wilcoxon signed-rank statistic is
`∑ j, (j + 1) 1_{b (σ⁻¹ j)}`: the absolute rank `j + 1` counts when the observation of that
absolute rank is positive. -/
theorem signedRankStatistic_eq_sum_perm_symm {x : Fin n → ℝ} {b : Fin n → Bool}
    {σ : Equiv.Perm (Fin n)} (hb : ∀ i, decide (0 < x i) = b i)
    (hσ : ∀ i, absRank x i = (σ i : ℕ) + 1) :
    signedRankStatistic x = ∑ j : Fin n, ((j : ℕ) + 1 : ℝ) * if b (σ.symm j) then 1 else 0 := by
  rw [signedRankStatistic_def,
    ← Equiv.sum_comp σ (fun j ↦ ((j : ℕ) + 1 : ℝ) * if b (σ.symm j) then 1 else 0)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Equiv.symm_apply_apply, ← hb i, hσ i]
  by_cases h : 0 < x i <;> simp [h]

/-- The sum `∑ j, (j + 1) 1_{c j}` over a vector of signs `c`, the value of the Wilcoxon
signed-rank statistic in terms of the signs listed by absolute rank. -/
private noncomputable abbrev rankSum (c : Fin n → Bool) : ℝ :=
  ∑ j : Fin n, ((j : ℕ) + 1 : ℝ) * if c j then 1 else 0

/-- The fair coin on `Bool`. -/
private noncomputable abbrev fairCoin : Measure Bool :=
  bernoulliMeasure true false unitInterval.half

/-- Pushing the fair coin forward by the indicator `if b then 1 else 0` gives the fair Bernoulli
law on `{0, 1}`. -/
private theorem map_fairCoin_indicator :
    fairCoin.map (fun b : Bool ↦ if b then (1 : ℝ) else 0) =
      bernoulliMeasure (1 : ℝ) 0 unitInterval.half := by
  simp only [fairCoin, map_bernoulliMeasure, ite_true, Bool.false_eq_true, ite_false]

open scoped Classical in
/-- Summing the cell probability `(2ⁿ n!)⁻¹` over the sign vectors `b` and permutations `σ` with
`rankSum (b ∘ σ⁻¹) ∈ S` gives `2⁻ⁿ #{c | rankSum c ∈ S}`. -/
private theorem sum_perm_sum_ite_rankSum (S : Set ℝ) :
    (∑ σ : Equiv.Perm (Fin n), ∑ b : Fin n → Bool,
        if rankSum (b ∘ σ.symm) ∈ S then ((2 ^ n * n.factorial : ℕ) : ℝ≥0∞)⁻¹ else 0) =
      #(univ.filter fun c : Fin n → Bool ↦ rankSum c ∈ S) * ((2 : ℝ≥0∞) ^ n)⁻¹ := by
  -- Relabelling the signs by the permutation turns every inner sum into the same sum.
  have hrel (σ : Equiv.Perm (Fin n)) : (∑ b : Fin n → Bool,
      if rankSum (b ∘ σ.symm) ∈ S then ((2 ^ n * n.factorial : ℕ) : ℝ≥0∞)⁻¹ else 0) =
      ∑ c : Fin n → Bool, if rankSum c ∈ S then ((2 ^ n * n.factorial : ℕ) : ℝ≥0∞)⁻¹ else 0 :=
    Equiv.sum_comp (σ.arrowCongr (Equiv.refl Bool)) fun c ↦
      if rankSum c ∈ S then ((2 ^ n * n.factorial : ℕ) : ℝ≥0∞)⁻¹ else 0
  -- The `n!` permutations contribute equally, and `n! (2ⁿ n!)⁻¹ = (2ⁿ)⁻¹`.
  have hc : (n.factorial : ℝ≥0∞) * ((2 ^ n * n.factorial : ℕ) : ℝ≥0∞)⁻¹ =
      ((2 : ℝ≥0∞) ^ n)⁻¹ := by
    push_cast
    rw [ENNReal.mul_inv (by simp) (by simp), mul_comm ((2 : ℝ≥0∞) ^ n)⁻¹,
      ENNReal.mul_inv_cancel_left (by simp [Nat.factorial_ne_zero]) (by simp)]
  simp only [hrel, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    Finset.sum_ite, nsmul_eq_mul, mul_zero, add_zero]
  rw [mul_left_comm, hc]

open scoped Classical in
/-- Under a symmetric law with null singletons, the Wilcoxon signed-rank statistic lies in `S`
with probability `2⁻ⁿ #{c | rankSum c ∈ S}`. -/
private theorem _root_.MeasureTheory.Measure.measure_signedRankStatistic_preimage
    (P : Measure ℝ) [IsProbabilityMeasure P] [NullSingletonClass P] (hsymm : P.map Neg.neg = P)
    {S : Set ℝ} (hS : MeasurableSet S) :
    (Measure.pi fun _ : Fin n ↦ P) (signedRankStatistic ⁻¹' S) =
      #(univ.filter fun c : Fin n → Bool ↦ rankSum c ∈ S) * ((2 : ℝ≥0∞) ^ n)⁻¹ := by
  set μ := Measure.pi fun _ : Fin n ↦ P
  let E : (Fin n → Bool) × Equiv.Perm (Fin n) → Set (Fin n → ℝ) := fun p ↦
    {x | (∀ i, decide (0 < x i) = p.1 i) ∧ ∀ i, absRank x i = (p.2 i : ℕ) + 1}
  have hE (p) : MeasurableSet (E p) := measurableSet_signs_absRank p.1 p.2
  have hdisj : Set.PairwiseDisjoint (↑(univ : Finset ((Fin n → Bool) × Equiv.Perm (Fin n)))) E := by
    intro p _ q _ hpq
    refine Set.disjoint_left.2 fun x hp hq ↦ hpq (Prod.ext (funext fun i ↦ ?_) (Equiv.ext ?_))
    · rw [← hp.1 i, hq.1 i]
    · intro i
      exact Fin.ext (by have := (hp.2 i).symm.trans (hq.2 i); omega)
  have hcover : μ (⋃ p ∈ (univ : Finset _), E p)ᶜ = 0 := by
    refine ae_iff.1 ?_
    filter_upwards [P.ae_exists_perm_absRank_eq (n := n)] with x ⟨σ, hσ⟩
    exact Set.mem_biUnion (x := (fun i ↦ decide (0 < x i), σ)) (mem_univ _) ⟨fun _ ↦ rfl, hσ⟩
  have hcell (p : (Fin n → Bool) × Equiv.Perm (Fin n)) : μ (signedRankStatistic ⁻¹' S ∩ E p) =
      if rankSum (p.1 ∘ p.2.symm) ∈ S then ((2 ^ n * n.factorial : ℕ) : ℝ≥0∞)⁻¹ else 0 := by
    have hval (x) (hx : x ∈ E p) : signedRankStatistic x = rankSum (p.1 ∘ p.2.symm) :=
      signedRankStatistic_eq_sum_perm_symm hx.1 hx.2
    split_ifs with h
    · rw [Set.inter_eq_right.2 fun x hx ↦ by simpa [hval x hx] using h]
      exact P.measure_signs_absRank_eq hsymm p.1 p.2
    · -- Off the event `rankSum (p.1 ∘ p.2.symm) ∈ S`, the cell misses the preimage.
      rw [show signedRankStatistic ⁻¹' S ∩ E p = ∅ from
        Set.eq_empty_iff_forall_notMem.2 fun x hx ↦ h (by simpa [hval x hx.2] using hx.1)]
      exact measure_empty
  rw [← measure_inter_conull hcover, Set.inter_iUnion₂, measure_biUnion_finset
      (hdisj.mono fun p ↦ Set.inter_subset_right)
      fun p _ ↦ (measurable_signedRankStatistic hS).inter (hE p),
    Finset.sum_congr rfl fun p _ ↦ hcell p, Fintype.sum_prod_type_right]
  exact sum_perm_sum_ite_rankSum S

/-- The law of `∑ j, (j + 1) B j` for independent fair Bernoulli variables, as the law of
`rankSum` under the uniform law on sign vectors. -/
private theorem map_sum_pi_bernoulliMeasure_half :
    (Measure.pi fun _ : Fin n ↦ bernoulliMeasure (1 : ℝ) 0 unitInterval.half).map
        (fun b ↦ ∑ j : Fin n, ((j : ℕ) + 1 : ℝ) * b j) =
      (Measure.pi fun _ : Fin n ↦ fairCoin).map rankSum := by
  have h := Measure.pi_map_pi (μ := fun _ : Fin n ↦ fairCoin)
    (f := fun _ (b : Bool) ↦ if b then (1 : ℝ) else 0)
    fun _ ↦ (measurable_of_finite _).aemeasurable
  simp only [map_fairCoin_indicator] at h
  rw [← h, Measure.map_map (by fun_prop) (measurable_of_finite _)]
  -- the weighted sum composed with the coordinatewise indicator is `rankSum`, by the definition
  -- of the abbreviation `rankSum`
  congr 1

open scoped Classical in
/-- The uniform law on sign vectors gives `rankSum` a value in `S` with probability
`2⁻ⁿ #{c | rankSum c ∈ S}`. -/
private theorem map_rankSum_apply {S : Set ℝ} (hS : MeasurableSet S) :
    (Measure.pi fun _ : Fin n ↦ fairCoin).map rankSum S =
      #(univ.filter fun c : Fin n → Bool ↦ rankSum c ∈ S) * ((2 : ℝ≥0∞) ^ n)⁻¹ := by
  have hpre : rankSum ⁻¹' S =
      (↑(univ.filter fun c : Fin n → Bool ↦ rankSum c ∈ S) : Set (Fin n → Bool)) :=
    (Finset.coe_filter_univ fun c : Fin n → Bool ↦ rankSum c ∈ S).symm
  rw [Measure.map_apply (measurable_of_finite _) hS, hpre, ← sum_measure_singleton, ← nsmul_eq_mul,
    ← Finset.sum_const]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [Measure.pi_singleton]
  simp [ENNReal.inv_pow]

/-- Under a symmetric law with null singletons, the Wilcoxon signed-rank statistic has the law of
`rankSum` under the uniform law on sign vectors. -/
private theorem _root_.MeasureTheory.Measure.map_signedRankStatistic_pi_eq_map_rankSum
    (P : Measure ℝ) [IsProbabilityMeasure P] [NullSingletonClass P] (hsymm : P.map Neg.neg = P) :
    (Measure.pi fun _ : Fin n ↦ P).map signedRankStatistic =
      (Measure.pi fun _ : Fin n ↦ fairCoin).map rankSum := by
  ext S hS
  rw [Measure.map_apply measurable_signedRankStatistic hS,
    P.measure_signedRankStatistic_preimage hsymm hS, map_rankSum_apply hS]

/-- **The null law of the Wilcoxon signed-rank statistic**: under a symmetric law with null
singletons, `W⁺` has the law of `∑ j, (j + 1) B j` for independent Bernoulli variables
`B j ∈ {0, 1}` with success probability `1/2`. -/
theorem _root_.MeasureTheory.Measure.map_signedRankStatistic_pi (P : Measure ℝ)
    [IsProbabilityMeasure P] [NullSingletonClass P] (hsymm : P.map Neg.neg = P) :
    (Measure.pi fun _ : Fin n ↦ P).map signedRankStatistic =
      (Measure.pi fun _ : Fin n ↦
          bernoulliMeasure (1 : ℝ) 0 ⟨1 / 2, by norm_num, by norm_num⟩).map
        fun b ↦ ∑ j : Fin n, ((j : ℕ) + 1 : ℝ) * b j := by
  -- the literal parameter is Mathlib's `unitInterval.half`, as `unitInterval.coe_half` states
  have hhalf : (⟨1 / 2, by norm_num, by norm_num⟩ : unitInterval) = unitInterval.half :=
    Subtype.ext unitInterval.coe_half.symm
  rw [hhalf, map_sum_pi_bernoulliMeasure_half]
  exact P.map_signedRankStatistic_pi_eq_map_rankSum hsymm

/-- Under the uniform law on sign vectors, `rankSum` has mean `n(n + 1)/4` and variance
`n(n + 1)(2n + 1)/24`. -/
private theorem integral_variance_rankSum :
    ∫ c, rankSum c ∂(Measure.pi fun _ : Fin n ↦ fairCoin) = n * (n + 1) / 4 ∧
      Var[rankSum; Measure.pi fun _ : Fin n ↦ fairCoin] = n * (n + 1) * (2 * n + 1) / 24 := by
  -- `∑_{j < n} (j + 1) = n(n + 1)/2` and `∑_{j < n} (j + 1)² = n(n + 1)(2n + 1)/6`.
  -- These are Gauss's sum and the sum of squares below `n + 1`, with the zero term removed.
  have hs : ∑ j : Fin n, ((j : ℕ) + 1 : ℝ) = n * (n + 1) / 2 ∧
      ∑ j : Fin n, ((j : ℕ) + 1 : ℝ) ^ 2 = n * (n + 1) * (2 * n + 1) / 6 := by
    have h1 := sum_range_natCast_mul_two (R := ℝ) (n + 1)
    have h2 := sum_range_natCast_sq_mul_six (R := ℝ) (n + 1)
    rw [sum_range_succ'] at h1 h2
    push_cast at h1 h2
    rw [Fin.sum_univ_eq_sum_range (fun j ↦ ((j : ℝ) + 1)),
      Fin.sum_univ_eq_sum_range (fun j ↦ ((j : ℝ) + 1) ^ 2)]
    constructor <;> linarith
  let B : Bool → ℝ := fun b ↦ if b then 1 else 0
  have hB : HasLaw B (bernoulliMeasure (1 : ℝ) 0 unitInterval.half) fairCoin :=
    ⟨(measurable_of_finite _).aemeasurable, map_fairCoin_indicator⟩
  have hsum : rankSum = ∑ j : Fin n, fun c : Fin n → Bool ↦ ((j : ℕ) + 1 : ℝ) * B (c j) :=
    (Finset.sum_fn _ _).symm
  constructor
  · rw [integral_finsetSum _ fun j _ ↦ Integrable.of_finite]
    have hcoord (j : Fin n) : ∫ c : Fin n → Bool, (if c j then (1 : ℝ) else 0)
        ∂(Measure.pi fun _ ↦ fairCoin) = ∫ b, B b ∂fairCoin :=
      integral_comp_eval (μ := fun _ : Fin n ↦ fairCoin) (f := B) Integrable.of_finite.1
    simp_rw [integral_const_mul, hcoord, integral_of_hasLaw_bernoulliMeasure hB,
      ← Finset.sum_mul, hs.1]
    norm_num
    ring
  · rw [hsum, variance_sum_pi (X := fun (j : Fin n) (b : Bool) ↦ ((j : ℕ) + 1 : ℝ) * B b)
      fun _ ↦ MemLp.of_discrete]
    simp_rw [variance_const_mul, variance_of_hasLaw_bernoulliMeasure hB, ← Finset.sum_mul, hs.2]
    norm_num
    ring

/-- **The null mean and variance of the Wilcoxon signed-rank statistic**: under a symmetric law
with null singletons, `E W⁺ = n(n + 1)/4` and `Var W⁺ = n(n + 1)(2n + 1)/24`. -/
theorem _root_.MeasureTheory.Measure.integral_variance_signedRankStatistic (P : Measure ℝ)
    [IsProbabilityMeasure P] [NullSingletonClass P] (hsymm : P.map Neg.neg = P) :
    ∫ x, signedRankStatistic x ∂(Measure.pi fun _ : Fin n ↦ P) = n * (n + 1) / 4 ∧
      Var[signedRankStatistic; Measure.pi fun _ : Fin n ↦ P] =
        n * (n + 1) * (2 * n + 1) / 24 := by
  have h : IdentDistrib signedRankStatistic rankSum (Measure.pi fun _ : Fin n ↦ P)
      (Measure.pi fun _ : Fin n ↦ fairCoin) :=
    ⟨measurable_signedRankStatistic.aemeasurable, (measurable_of_finite _).aemeasurable,
      P.map_signedRankStatistic_pi_eq_map_rankSum hsymm⟩
  exact ⟨h.integral_eq.trans integral_variance_rankSum.1,
    h.variance_eq.trans integral_variance_rankSum.2⟩

end TauCeti
