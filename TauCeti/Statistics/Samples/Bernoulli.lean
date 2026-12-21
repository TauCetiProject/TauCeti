/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.Bernoulli.Basic
public import TauCeti.Statistics.Sufficiency.Factorization
public import TauCeti.Statistics.Completeness.Basic
import TauCeti.Probability.Distributions.PoissonBinomial.Count
import TauCeti.RingTheory.Polynomial.Bernstein.Interval
import Mathlib.Probability.Kernel.Composition.Lemmas

/-!
# The number of successes in Bernoulli trials

In a sample of independent Bernoulli trials with a common success probability, the number
of successes is sufficient. For a sample of size `n`, it is complete as soon as
there are at least `n + 1` distinct success probabilities.

The likelihood on Boolean samples factors through the count even at the deterministic
endpoints. Relabelling the two outcomes transports the common conditional kernel.
For distinct outcomes the expectation of a function of the count is a polynomial in
the success probability, with the function values as its Bernstein coefficients.
-/

public section

open MeasureTheory ProbabilityTheory Finset
open scoped unitInterval ENat

namespace TauCeti

/-- The density of a Bernoulli sample relative to counting measure, expressed in terms
of the number of successes. This includes the empty sample and probabilities zero and one. -/
theorem hasDensity_pi_bernoulliMeasure {ι : Type*} [Fintype ι] (p : I) :
    HasDensity (Measure.pi fun _ : ι ↦ Ber(true, false, p)) Measure.count
      (fun x ↦ (p : ℝ) ^ #{i | x i = true} *
        (1 - p : ℝ) ^ (Fintype.card ι - #{i | x i = true})) := by
  let P := Measure.pi fun _ : ι ↦ Ber(true, false, p)
  have hmass (x : ι → Bool) : P.real {x} =
      (p : ℝ) ^ #{i | x i = true} * (1 - p : ℝ) ^ (Fintype.card ι - #{i | x i = true}) := by
    rw [Probability.measureReal_pi_bernoulliMeasure_singleton, prod_ite, prod_const, prod_const]
    have h := card_filter_add_card_filter_not (s := univ) (fun i ↦ x i = true)
    rw [card_univ] at h
    rw [← h, Nat.add_sub_cancel_left]
  refine ⟨measurable_of_countable _, ae_of_all _ fun x ↦ ?_, ?_⟩
  · dsimp only
    rw [← hmass]
    exact measureReal_nonneg
  · have he (x : ι → Bool) : ENNReal.ofReal (P.real {x}) = P {x} := ofReal_measureReal
    simp_rw [← hmass, he, count_withDensity, Measure.sum_smul_dirac]
    rfl

variable {Θ ι α : Type*} [Fintype ι] [MeasurableSpace α]

private theorem map_pi_bernoulliMeasure (a b : α) (q : I) :
    (Measure.pi fun _ : ι ↦ Ber(true, false, q)).map (fun x i ↦ if x i then a else b) =
      Measure.pi fun _ ↦ Ber(a, b, q) :=
  (measurePreserving_pi _ _ (f := fun _ (c : Bool) ↦ if c then a else b)
    fun _ ↦ ⟨measurable_of_countable _, by rw [map_bernoulliMeasure]; rfl⟩).map_eq

private theorem pi_bernoulliMeasure_self (a : α) (q : I) :
    (Measure.pi fun _ : ι ↦ Ber(a, a, q)) = Measure.dirac (fun _ ↦ a) := by
  simpa [Measure.map_const] using (map_pi_bernoulliMeasure (ι := ι) a a q).symm

private theorem measurable_success_count [DecidableEq α] {a : α} (ha : MeasurableSet {a}) :
    Measurable (fun x : ι → α ↦ #{i | x i = a}) := by
  have he (x : ι → α) : #{i | x i = a} = ∑ i, if x i = a then 1 else 0 := by simp
  simp_rw [he]
  exact Finset.measurable_fun_sum _ fun i _ ↦ Measurable.ite
    ((measurable_pi_apply (X := fun _ : ι ↦ α) i) ha)
      measurable_const measurable_const

/-- The success count is sufficient for any family of Bernoulli success probabilities. -/
theorem isSufficientStatistic_card_filter_pi_bernoulliMeasure [DecidableEq α]
    (a b : α) (ha : MeasurableSet {a}) (p : Θ → I) :
    IsSufficientStatistic (fun θ ↦ Measure.pi fun _ : ι ↦ Ber(a, b, p θ))
      (fun x ↦ #{i | x i = a}) := by
  have hm := measurable_success_count (ι := ι) ha
  by_cases hab : a = b
  · subst b
    refine isSufficientStatistic_def.mpr
      ⟨hm, Kernel.const ℕ (Measure.dirac (fun _ ↦ a)), inferInstance, fun θ ↦ ?_⟩
    rw [pi_bernoulliMeasure_self, Measure.map_dirac' (hm.prodMk measurable_id'),
      Measure.map_dirac' hm, Measure.dirac_compProd]
    simp only [filter_true, card_univ, Kernel.const_apply]
    exact (Measure.map_dirac' (measurable_const.prodMk measurable_id') _).symm
  -- Factor once on the full model so the same kernel works for every parameterization.
  have h :
      IsSufficientStatistic (fun p : I ↦ Measure.pi fun _ : ι ↦ Ber(true, false, p))
        (fun x ↦ #{i | x i = true}) := by
    refine isSufficientStatistic_of_exists_factorization _ Measure.count _
      (fun p ↦ hasDensity_pi_bernoulliMeasure p) _ (measurable_of_countable _)
      (fun p k ↦ (p : ℝ) ^ k * (1 - p : ℝ) ^ (Fintype.card ι - k)) (fun _ ↦ 1)
      (fun p ↦ ⟨measurable_of_countable _, fun k ↦ ?_⟩) measurable_const
      (fun p ↦ ae_of_all _ fun x ↦ by simp)
    exact mul_nonneg (pow_nonneg p.property.1 _) (pow_nonneg (sub_nonneg.mpr p.property.2) _)
  obtain ⟨ht, K, hK, hdis⟩ := isSufficientStatistic_def.mp h
  let f (x : ι → Bool) := fun i ↦ if x i then a else b
  have hf : Measurable f := measurable_of_countable _
  have he : (fun x : ι → α ↦ #{i | x i = a}) ∘ f = fun x ↦ #{i | x i = true} := by
    funext x
    simp [f, Ne.symm hab]
  refine isSufficientStatistic_def.mpr ⟨hm, K.map f, Kernel.IsMarkovKernel.map K hf, fun θ ↦ ?_⟩
  rw [← map_pi_bernoulliMeasure a b, Measure.map_map hm hf, he, Measure.compProd_map hf, ← hdis,
    Measure.map_map (measurable_id.prodMap hf) (ht.prodMk measurable_id'),
    Measure.map_map (hm.prodMk measurable_id') hf]
  congr 1
  funext x
  exact Prod.ext (congrFun he x) rfl

variable {p : Θ → I}

open _root_.Polynomial TauCeti.Polynomial in
private theorem eq_zero_of_integral_binomial_eq_zero {n : ℕ} {g : ℕ → ℝ}
    (hcard : (n : ℕ∞) < (Set.range p).encard)
    (hg : ∀ θ, ∫ k, g k ∂binomial n (p θ) = 0) {k : ℕ} (hk : k ≤ n) : g k = 0 := by
  let P := ∑ i : Fin (n + 1), C (g i) * bernsteinBasis n (0 : ℝ) 1 i
  have hdeg : P.natDegree ≤ n :=
    natDegree_sum_le_of_forall_le _ _ fun i _ ↦
      (natDegree_C_mul_le _ _).trans (natDegree_bernsteinBasis_le _ _ _ _)
  obtain ⟨f, hf, hinj⟩ := (Set.le_encard_iff_exists_fin_injective (Set.range p) (n + 1)).mp
    (by simpa using Order.add_one_le_of_lt hcard)
  have hzero : P = 0 := by
    refine eq_zero_of_natDegree_lt_card_of_eval_eq_zero P
      (Subtype.val_injective.comp hinj) (fun i ↦ ?_) (by simpa using Nat.lt_succ_of_le hdeg)
    obtain ⟨θ, hθ⟩ := hf i
    rw [Function.comp_apply, ← hθ]
    have h := hg θ
    rw [integral_binomial, ← Nat.range_succ_eq_Iic, ← Fin.sum_univ_eq_sum_range] at h
    simpa [P, eval_finsetSum, bernsteinBasis_def, smul_eq_mul, mul_comm] using h
  have he := (existsUnique_eq_sum_bernsteinBasis (zero_ne_one : (0 : ℝ) ≠ 1) n
    (f := 0) (by simp)).unique (y₁ := fun i ↦ g i) (y₂ := fun _ ↦ 0) hzero.symm (by simp)
  exact congrFun he ⟨k, Nat.lt_succ_of_le hk⟩

/-- For one Bernoulli observation, two distinct success probabilities already give
completeness of the identity statistic. -/
theorem isCompleteStatistic_id_bernoulliMeasure (a b : α) (hne : (Set.range p).Nontrivial) :
    IsCompleteStatistic (fun θ ↦ Ber(a, b, p θ)) id := by
  rw [isCompleteStatistic_iff]
  intro g hgm hg θ
  have hcard : ((1 : ℕ) : ℕ∞) < (Set.range p).encard := by
    simpa using Set.one_lt_encard_iff_nontrivial.mpr hne
  have hc (k : Θ) : ∫ n, (if n = 0 then g b else g a) ∂binomial 1 (p k) = 0 := by
    have hmean : ∫ t, id t ∂(Ber(a, b, p k).map g) = 0 := by
      rw [integral_map hgm.aemeasurable measurable_id.aestronglyMeasurable]
      exact (hg k).2
    simpa only [binomial_one_eq_bernoulliMeasure, map_bernoulliMeasure' a b hgm,
      integral_bernoulliMeasure, id_eq, Nat.one_ne_zero, ↓reduceIte] using hmean
  have ha : g a = 0 := eq_zero_of_integral_binomial_eq_zero hcard hc (k := 1) le_rfl
  have hb : g b = 0 := eq_zero_of_integral_binomial_eq_zero hcard hc (k := 0) (Nat.zero_le 1)
  rw [bernoulliMeasure_def, ae_add_measure_iff]
  constructor <;> apply Measure.ae_smul_measure <;>
    apply (ae_dirac_iff (hgm (measurableSet_singleton 0))).mpr <;> simp [ha, hb]

/-- The success count is complete if the family contains more distinct success probabilities
than there are trials. The parameterization need not be injective. -/
theorem isCompleteStatistic_card_filter_pi_bernoulliMeasure [DecidableEq α] (a b : α)
    (ha : MeasurableSet {a}) (hcard : (Fintype.card ι : ℕ∞) < (Set.range p).encard) :
    IsCompleteStatistic (fun θ ↦ Measure.pi fun _ : ι ↦ Ber(a, b, p θ))
      (fun x ↦ #{i | x i = a}) := by
  rw [isCompleteStatistic_iff]
  intro g hg hzero θ
  by_cases hab : a = b
  · subst b
    have hm := hg.comp (measurable_success_count (ι := ι) ha)
    rw [pi_bernoulliMeasure_self]
    apply (ae_dirac_iff (hm (measurableSet_singleton 0))).mpr
    have h := (hzero θ).2
    rw [pi_bernoulliMeasure_self] at h
    exact (integral_dirac' _ _ hm.stronglyMeasurable).symm.trans h
  refine ae_of_all _ fun x ↦ eq_zero_of_integral_binomial_eq_zero hcard (fun j ↦ ?_)
    ((card_filter_le _ _).trans_eq card_univ)
  have hlaw := Probability.hasLaw_card_filter_mem_pi (fun _ : ι ↦ Ber(a, b, p j))
    (s := fun _ ↦ {a}) (fun _ ↦ ha.nullMeasurableSet)
  have hm := hlaw.map_eq
  simp only [bernoulliMeasure_real_apply_of_mem_of_notMem _ ha (Set.mem_singleton a)
    (Ne.symm hab), Subtype.coe_eta,
    Probability.poissonBinomialMeasure_const] at hm
  rw [← hm, integral_map hlaw.aemeasurable hg.aestronglyMeasurable]
  exact (hzero j).2

end TauCeti
