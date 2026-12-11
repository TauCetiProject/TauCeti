/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.Moments.Variance
public import TauCeti.Data.Fin.Tuple.Rank
import TauCeti.MeasureTheory.Constructions.BorelSpace.Order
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

* `TauCeti.signedRankStatistic_eq_sum_perm_symm`: on a sample with signs `b` and absolute ranks
  `σ + 1`, `W⁺ = ∑ j, (j + 1) 1_{b (σ⁻¹ j)}`.
* `TauCeti.map_signedRankStatistic_pi`: the null law of `W⁺`.
* `TauCeti.integral_variance_signedRankStatistic`: the null mean and variance of `W⁺`.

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

/-- The point `1/2` of the unit interval, the success probability of a fair coin. -/
private noncomputable abbrev half : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩

/-- The fair coin on `Bool`. -/
private noncomputable abbrev fairCoin : Measure Bool := bernoulliMeasure true false half

/-- Pushing the fair coin forward by the indicator `if b then 1 else 0` gives the fair Bernoulli
law on `{0, 1}`. -/
private theorem map_fairCoin_indicator :
    fairCoin.map (fun b : Bool ↦ if b then (1 : ℝ) else 0) = bernoulliMeasure (1 : ℝ) 0 half := by
  simp only [fairCoin, map_bernoulliMeasure, ite_true, Bool.false_eq_true, ite_false]

open scoped Classical in
/-- Under a symmetric law with null singletons, the Wilcoxon signed-rank statistic lies in `S`
with probability `2⁻ⁿ #{c | rankSum c ∈ S}`. -/
private theorem measure_signedRankStatistic_preimage (P : Measure ℝ) [IsProbabilityMeasure P]
    [NullSingletonClass P] (hsymm : P.map Neg.neg = P) {S : Set ℝ} (hS : MeasurableSet S) :
    (Measure.pi fun _ : Fin n ↦ P) (signedRankStatistic ⁻¹' S) =
      #(univ.filter fun c : Fin n → Bool ↦ rankSum c ∈ S) * ((2 : ℝ≥0∞) ^ n)⁻¹ := by
  set μ := Measure.pi fun _ : Fin n ↦ P
  let E : (Fin n → Bool) × Equiv.Perm (Fin n) → Set (Fin n → ℝ) := fun p ↦
    {x | (∀ i, decide (0 < x i) = p.1 i) ∧ ∀ i, absRank x i = (p.2 i : ℕ) + 1}
  have hE (p) : MeasurableSet (E p) := by
    refine measurableSet_setOfPred.2 (Measurable.and ?_ (Measurable.forall fun i ↦ ?_))
    · simpa only [funext_iff] using
        (measurable_pi_decide_pos (α := ℝ) (ι := Fin n)).eq measurable_const
    · exact (measurable_absRank i).eq measurable_const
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
  -- Relabelling the signs by the permutation turns every inner sum into the same sum.
  have hrel (σ : Equiv.Perm (Fin n)) : (∑ b : Fin n → Bool,
      if rankSum (b ∘ σ.symm) ∈ S then ((2 ^ n * n.factorial : ℕ) : ℝ≥0∞)⁻¹ else 0) =
      ∑ c : Fin n → Bool, if rankSum c ∈ S then ((2 ^ n * n.factorial : ℕ) : ℝ≥0∞)⁻¹ else 0 :=
    Fintype.sum_equiv (σ.arrowCongr (Equiv.refl Bool)) _ _ fun b ↦ by
      have h : σ.arrowCongr (Equiv.refl Bool) b = b ∘ σ.symm := by
        funext i
        simp only [Equiv.arrowCongr_apply, Equiv.refl_apply, Function.comp_apply]
      rw [h]
  -- The `n!` permutations contribute equally, and `n! (2ⁿ n!)⁻¹ = (2ⁿ)⁻¹`.
  have hc : (n.factorial : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ n * n.factorial)⁻¹ = ((2 : ℝ≥0∞) ^ n)⁻¹ := by
    rw [ENNReal.mul_inv (by simp) (by simp), mul_comm ((2 : ℝ≥0∞) ^ n)⁻¹,
      ENNReal.mul_inv_cancel_left (by simp [Nat.factorial_ne_zero]) (by simp)]
  simp only [hrel, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    Finset.sum_ite, nsmul_eq_mul]
  push_cast
  rw [mul_zero, add_zero, mul_left_comm, hc]

/-- The law of `∑ j, (j + 1) B j` for independent fair Bernoulli variables, as the law of
`rankSum` under the uniform law on sign vectors. -/
private theorem map_sum_pi_bernoulliMeasure_half :
    (Measure.pi fun _ : Fin n ↦ bernoulliMeasure (1 : ℝ) 0 half).map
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
      (↑(univ.filter fun c : Fin n → Bool ↦ rankSum c ∈ S) : Set (Fin n → Bool)) := by
    ext
    simp
  rw [Measure.map_apply (measurable_of_finite _) hS, hpre, ← sum_measure_singleton, ← nsmul_eq_mul,
    ← Finset.sum_const]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [Measure.pi_singleton, ENNReal.inv_pow,
    show ((2 : ℝ≥0∞)⁻¹) ^ n = ∏ _i : Fin n, (2 : ℝ≥0∞)⁻¹ by simp]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  have h2 : ENNReal.ofReal (1 / 2) = 2⁻¹ := by
    rw [one_div, ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]
  cases c j
  · simp only [MeasurableSpace.measurableSet_top, Set.mem_singleton_iff, Bool.true_eq_false,
      not_false_eq_true, bernoulliMeasure_apply_of_notMem_of_mem]
    rw [← ENNReal.ofReal_coe_nnreal]
    norm_num [h2]
  · simp only [MeasurableSpace.measurableSet_top, Set.mem_singleton_iff, Bool.false_eq_true,
      not_false_eq_true, bernoulliMeasure_apply_of_mem_of_notMem, unitInterval.toNNReal_mk]
    rw [← ENNReal.ofReal_coe_nnreal]
    norm_num [h2]

/-- **The null law of the Wilcoxon signed-rank statistic**: under a symmetric law with null
singletons, `W⁺` has the law of `∑ j, (j + 1) B j` for independent Bernoulli variables
`B j ∈ {0, 1}` with success probability `1/2`. -/
theorem map_signedRankStatistic_pi (P : Measure ℝ) [IsProbabilityMeasure P]
    [NullSingletonClass P] (hsymm : P.map Neg.neg = P) :
    (Measure.pi fun _ : Fin n ↦ P).map signedRankStatistic =
      (Measure.pi fun _ : Fin n ↦
          bernoulliMeasure (1 : ℝ) 0 ⟨1 / 2, by norm_num, by norm_num⟩).map
        fun b ↦ ∑ j : Fin n, ((j : ℕ) + 1 : ℝ) * b j := by
  ext S hS
  rw [Measure.map_apply measurable_signedRankStatistic hS,
    measure_signedRankStatistic_preimage P hsymm hS, map_sum_pi_bernoulliMeasure_half,
    map_rankSum_apply hS]

/-- Under the uniform law on sign vectors, `rankSum` has mean `n(n + 1)/4` and variance
`n(n + 1)(2n + 1)/24`. -/
private theorem integral_variance_rankSum :
    ∫ c, rankSum c ∂(Measure.pi fun _ : Fin n ↦ fairCoin) = n * (n + 1) / 4 ∧
      Var[rankSum; Measure.pi fun _ : Fin n ↦ fairCoin] = n * (n + 1) * (2 * n + 1) / 24 := by
  -- `∑_{j < n} (j + 1) = n(n + 1)/2` and `∑_{j < n} (j + 1)² = n(n + 1)(2n + 1)/6`.
  have hs : ∑ j : Fin n, ((j : ℕ) + 1 : ℝ) = n * (n + 1) / 2 ∧
      ∑ j : Fin n, ((j : ℕ) + 1 : ℝ) ^ 2 = n * (n + 1) * (2 * n + 1) / 6 := by
    rw [Fin.sum_univ_eq_sum_range (fun j ↦ ((j : ℝ) + 1)),
      Fin.sum_univ_eq_sum_range (fun j ↦ ((j : ℝ) + 1) ^ 2)]
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ, ih.1, ih.2]
      push_cast
      constructor <;> ring
  set ν := Measure.pi fun _ : Fin n ↦ fairCoin
  -- The coordinates `1_{c j}` are independent fair Bernoulli variables under `ν`.
  let B : Fin n → (Fin n → Bool) → ℝ := fun j c ↦ if c j then 1 else 0
  have hB (j : Fin n) : HasLaw (B j) (bernoulliMeasure (1 : ℝ) 0 half) ν := by
    have h2 := (hasLaw_map (P := fairCoin) (X := fun b : Bool ↦ if b then (1 : ℝ) else 0)
      (measurable_of_finite _).aemeasurable).comp
        (measurePreserving_eval (fun _ : Fin n ↦ fairCoin) j).hasLaw
    rwa [map_fairCoin_indicator] at h2
  have hind : iIndepFun B ν := iIndepFun_pi (X := fun _ (b : Bool) ↦ if b then (1 : ℝ) else 0)
    fun _ ↦ (measurable_of_finite _).aemeasurable
  have hsum : rankSum = ∑ j : Fin n, fun c ↦ ((j : ℕ) + 1 : ℝ) * B j c := by
    ext c
    simp [B, rankSum]
  constructor
  · rw [hsum]
    simp only [Finset.sum_apply]
    rw [integral_finsetSum _ fun j _ ↦ Integrable.of_finite]
    simp_rw [integral_const_mul, integral_of_hasLaw_bernoulliMeasure (hB _), ← Finset.sum_mul,
      hs.1]
    norm_num
    ring
  · rw [hsum, IndepFun.variance_sum (X := fun (j : Fin n) c ↦ ((j : ℕ) + 1 : ℝ) * B j c)
        (fun j _ ↦ (memLp_two_iff_integrable_sq
          (measurable_of_finite _).aestronglyMeasurable).2 Integrable.of_finite)
      fun i _ j _ hij ↦ (hind.indepFun hij).comp (measurable_const_mul _) (measurable_const_mul _)]
    simp_rw [variance_const_mul, variance_of_hasLaw_bernoulliMeasure (hB _), ← Finset.sum_mul,
      hs.2]
    norm_num
    ring

/-- **The null mean and variance of the Wilcoxon signed-rank statistic**: under a symmetric law
with null singletons, `E W⁺ = n(n + 1)/4` and `Var W⁺ = n(n + 1)(2n + 1)/24`. -/
theorem integral_variance_signedRankStatistic (P : Measure ℝ) [IsProbabilityMeasure P]
    [NullSingletonClass P] (hsymm : P.map Neg.neg = P) :
    ∫ x, signedRankStatistic x ∂(Measure.pi fun _ : Fin n ↦ P) = n * (n + 1) / 4 ∧
      Var[signedRankStatistic; Measure.pi fun _ : Fin n ↦ P] =
        n * (n + 1) * (2 * n + 1) / 24 := by
  have hlaw := map_signedRankStatistic_pi (n := n) P hsymm
  rw [map_sum_pi_bernoulliMeasure_half] at hlaw
  have hW := measurable_signedRankStatistic (n := n)
  have hR : Measurable (rankSum (n := n)) := measurable_of_finite _
  have e1 : ∫ x, signedRankStatistic x ∂(Measure.pi fun _ : Fin n ↦ P) =
      ∫ c, rankSum c ∂(Measure.pi fun _ : Fin n ↦ fairCoin) :=
    (integral_map hW.aemeasurable aestronglyMeasurable_id).symm.trans (by
      rw [hlaw, integral_map hR.aemeasurable aestronglyMeasurable_id]
      simp only [id_eq])
  have e2 : Var[signedRankStatistic; Measure.pi fun _ : Fin n ↦ P] =
      Var[rankSum; Measure.pi fun _ : Fin n ↦ fairCoin] := by
    rw [← Function.id_comp signedRankStatistic, ← variance_map aemeasurable_id hW.aemeasurable,
      hlaw, variance_map aemeasurable_id hR.aemeasurable, Function.id_comp]
  exact ⟨e1.trans integral_variance_rankSum.1, e2.trans integral_variance_rankSum.2⟩

end TauCeti
