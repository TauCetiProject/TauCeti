/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Statistics.HighDimensional.MultipleTesting.Basic
public import TauCeti.Statistics.HighDimensional.MultipleTesting.StepUp

/-!
# False discovery rate of the Benjamini–Hochberg procedure

The Benjamini–Hochberg procedure at level `α` is the step-up procedure with `β(k) = k`: for p-values
`p₁, …, pₘ` it rejects those that are at most `α K / m`, where `K` is the largest `k` such that at
least `k` of the p-values are at most `α k / m`. Its false discovery rate is the mean of the false
discovery proportion `|R ∩ I₀| / max(|R|, 1)`, where `R` is the rejection set and `I₀` the set of
true null hypotheses, of cardinality `m₀`.

If the null p-values are valid and the p-values are weakly positively regression dependent on `I₀`,
then the false discovery rate is at most `α m₀ / m`. If each null p-value is uniform on `[0, 1]` and
independent of the family of all the others, it is equal to `α m₀ / m`.

## Main statements

* `TauCeti.bh_fdr_le`: the bound under weak positive regression dependence. By
  `TauCeti.isWPRD_of_isPRDS` and `TauCeti.isPRDS_of_indepFun` it applies to positively regression
  dependent p-values, and to null p-values that are independent of the others.
* `TauCeti.bh_fdr_eq`: the exact value for independent uniform null p-values.

## Implementation notes

Both proofs write the false discovery rate as
`∑ i ∈ I₀, ∑ k, k⁻¹ μ(pᵢ ≤ α k / m, K = k)`, `1 ≤ k ≤ m`. For the bound, `μ(pᵢ ≤ α k / m) ≤ α k / m`
and the conditional probabilities `μ(K ≤ k | pᵢ ≤ u)`, which are nondecreasing in `u`, give a
telescoping sum. For the equality, `K` is replaced by the count with `pᵢ` set to `0`, which is
independent of `pᵢ` and at least `1`.

## References

* C. Giraud, *Introduction to High-Dimensional Statistics*, 2nd ed., CRC Press, 2021, Theorem 10.5.
* T. Dickhaus, *Simultaneous Statistical Inference*, Springer, 2014, Theorem 5.3.

The proof of the equality is adapted from B. Braams, `lean-CKSD`,
`CKSD/Nonparametric/HighDimensional/FalseDiscoveryRate.lean`,
<https://github.com/bjbraams/lean-CKSD>, which proves the inequality for independent p-values.
-/

public section

open Finset MeasureTheory ProbabilityTheory

namespace TauCeti

variable {m : ℕ} {α : ℝ}

/-- The Benjamini–Hochberg false discovery proportion as a sum over the null hypotheses and the
possible values of the step-up count. -/
private theorem falseDiscoveryProportion_bh_eq_sum (hα : 0 ≤ α) (I₀ : Finset (Fin m))
    (x : Fin m → ℝ) :
    falseDiscoveryProportion I₀ (stepUpRejections (fun k ↦ (k : ℝ)) α x) =
      ∑ i ∈ I₀, ∑ k ∈ range m, {y : Fin m → ℝ | y i ≤ α * (k + 1 : ℕ) / m ∧
        stepUpCount (fun k ↦ (k : ℝ)) α y = k + 1}.indicator (fun _ ↦ ((k + 1 : ℕ) : ℝ)⁻¹) x := by
  have hle := stepUpCount_le (fun k ↦ (k : ℝ)) α x
  rw [falseDiscoveryProportion_def, card_stepUpRejections (β := fun k ↦ (k : ℝ)) Nat.mono_cast hα,
    inter_comm,
    ← filter_mem_eq_inter, card_filter, Nat.cast_sum, sum_div]
  refine sum_congr rfl fun i _ ↦ ?_
  simp only [Set.indicator_apply, Set.mem_ofPred_eq, mem_stepUpRejections]
  obtain ⟨K, hK⟩ : ∃ K, stepUpCount (fun k ↦ (k : ℝ)) α x = K := ⟨_, rfl⟩
  simp only [hK] at hle ⊢
  rcases K with _ | n
  · simp
  · rw [sum_eq_single_of_mem n (mem_range.2 hle) fun k _ hk ↦ by simp [hk.symm]]
    have h1 : (1 : ℝ) ≤ (n + 1 : ℕ) := by exact_mod_cast Nat.succ_pos n
    rw [max_eq_left h1]
    simp only [ne_eq, Nat.succ_ne_zero, not_false_eq_true, true_and, and_true, Nat.cast_ite,
      Nat.cast_one, Nat.cast_zero, ite_div, one_div, zero_div]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {p : Ω → Fin m → ℝ} {I₀ : Finset (Fin m)}

/-- The Benjamini–Hochberg false discovery rate as a sum of probabilities. -/
private theorem integral_falseDiscoveryProportion_bh_eq_sum [IsFiniteMeasure μ]
    (hp : AEMeasurable p μ) (hα : 0 ≤ α) :
    ∫ ω, falseDiscoveryProportion I₀ (stepUpRejections (fun k ↦ (k : ℝ)) α (p ω)) ∂μ =
      ∑ i ∈ I₀, ∑ k ∈ range m, ((k + 1 : ℕ) : ℝ)⁻¹ * μ.real {ω | p ω i ≤ α * (k + 1 : ℕ) / m ∧
        stepUpCount (fun k ↦ (k : ℝ)) α (p ω) = k + 1} := by
  have hS (i : Fin m) (k : ℕ) : NullMeasurableSet {ω | p ω i ≤ α * (k + 1 : ℕ) / m ∧
      stepUpCount (fun k ↦ (k : ℝ)) α (p ω) = k + 1} μ :=
    hp.nullMeasurableSet_preimage ((measurableSet_le (measurable_pi_apply i) measurable_const).inter
      (measurableSet_eq_fun (measurable_stepUpCount _ α) measurable_const))
  have hint (i : Fin m) (k : ℕ) : Integrable ({ω | p ω i ≤ α * (k + 1 : ℕ) / m ∧
      stepUpCount (fun k ↦ (k : ℝ)) α (p ω) = k + 1}.indicator fun _ ↦ ((k + 1 : ℕ) : ℝ)⁻¹) μ :=
    (integrable_const _).indicator₀ (hS i k)
  calc _ = ∫ ω, ∑ i ∈ I₀, ∑ k ∈ range m, {ω | p ω i ≤ α * (k + 1 : ℕ) / m ∧
        stepUpCount (fun k ↦ (k : ℝ)) α (p ω) = k + 1}.indicator
          (fun _ ↦ ((k + 1 : ℕ) : ℝ)⁻¹) ω ∂μ :=
      integral_congr_ae (.of_forall fun ω ↦ falseDiscoveryProportion_bh_eq_sum hα I₀ (p ω))
    _ = _ := by
      rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun k _ ↦ hint i k]
      refine sum_congr rfl fun i _ ↦ ?_
      rw [integral_finsetSum _ fun k _ ↦ hint i k]
      refine sum_congr rfl fun k _ ↦ ?_
      rw [integral_indicator₀ (hS i k), setIntegral_const, smul_eq_mul, mul_comm]

/-- **The Benjamini–Hochberg procedure controls the false discovery rate** under weak positive
regression dependence. If the p-values `p i`, `i ∈ I₀`, of the true null hypotheses are valid and
the vector `p` of all `m` p-values is weakly positively regression dependent on `I₀`, then for every
`α ≥ 0` the false discovery rate at level `α` is at most `α |I₀| / m`. For `m = 0` both sides are
`0`. -/
theorem bh_fdr_le [IsZeroOrProbabilityMeasure μ] (hp : AEMeasurable p μ) (hα : 0 ≤ α)
    (hvalid : ∀ i ∈ I₀, IsValidPValue μ (fun ω ↦ p ω i)) (hW : IsWPRD μ p I₀) :
    ∫ ω, falseDiscoveryProportion I₀ (stepUpRejections (fun k ↦ (k : ℝ)) α (p ω)) ∂μ ≤
      α * #I₀ / m := by
  rw [integral_falseDiscoveryProportion_bh_eq_sum hp hα]
  refine (sum_le_card_nsmul I₀ _ (α / m) fun i hi ↦ ?_).trans_eq
    (by rw [nsmul_eq_mul, mul_div_assoc', mul_comm])
  -- `c k` is the threshold and `f k u` the conditional probability of `K ≤ k` given `p i ≤ u`.
  let K : (Fin m → ℝ) → ℕ := stepUpCount (fun k ↦ (k : ℝ)) α
  let c : ℕ → ℝ := fun k ↦ α * k / m
  let f : ℕ → ℝ → ℝ := fun k u ↦
    μ.real ({ω | p ω ∈ {x | K x ≤ k}} ∩ {ω | p ω i ≤ u}) / μ.real {ω | p ω i ≤ u}
  have hD (k : ℕ) : MeasurableSet {x | K x ≤ k} :=
    measurableSet_le (measurable_stepUpCount _ α) measurable_const
  have hmono (k : ℕ) : f k (c k) ≤ f k (c (k + 1)) := by
    have hc : c k ≤ c (k + 1) := by simp only [c]; gcongr; simp
    rcases (measureReal_nonneg (μ := μ) (s := {ω | p ω i ≤ c k})).eq_or_lt with h0 | h0
    · simp only [f, ← h0, div_zero]
      positivity
    · exact isWPRD_iff.1 hW i hi _ (hD k) (fun _ _ h ↦ (stepUpCount_antitone _ α h).trans) h0
        (h0.trans_le (measureReal_mono fun ω hω ↦ hω.trans hc)) hc
  have hterm (k : ℕ) : ((k + 1 : ℕ) : ℝ)⁻¹ * μ.real {ω | p ω i ≤ c (k + 1) ∧ K (p ω) = k + 1} ≤
      α / m * (f (k + 1) (c (k + 1)) - f k (c (k + 1))) := by
    set A := {ω | p ω i ≤ c (k + 1)}
    -- The event `K = k + 1` is the difference of `K ≤ k + 1` and `K ≤ k`.
    have hdiff : μ.real {ω | p ω i ≤ c (k + 1) ∧ K (p ω) = k + 1} =
        μ.real ({ω | p ω ∈ {x | K x ≤ k + 1}} ∩ A) - μ.real ({ω | p ω ∈ {x | K x ≤ k}} ∩ A) := by
      rw [← measureReal_inter_add_sdiff₀ (s := {ω | p ω ∈ {x | K x ≤ k + 1}} ∩ A)
        (hp.nullMeasurableSet_preimage (hD k)), eq_sub_iff_add_eq, add_comm]
      congr 2 <;> ext ω <;> simp [A] <;> grind
    have hA : μ.real A ≤ α / m * (k + 1 : ℕ) :=
      ((hvalid i hi).measureReal_le (by positivity)).trans_eq (by ring)
    rw [hdiff, ← sub_div, ← mul_div_assoc]
    rcases (measureReal_nonneg (μ := μ) (s := A)).eq_or_lt with h0 | h0
    · rw [← h0, div_zero, measureReal_mono_null Set.inter_subset_right h0.symm,
        measureReal_mono_null Set.inter_subset_right h0.symm, sub_zero, mul_zero]
    · have hd := hdiff ▸ measureReal_nonneg (μ := μ)
        (s := {ω | p ω i ≤ c (k + 1) ∧ K (p ω) = k + 1})
      rw [le_div_iff₀ h0, mul_right_comm]
      gcongr
      rwa [inv_mul_le_iff₀ (by positivity), mul_comm]
  -- Telescoping: each conditional probability increases with the threshold.
  have htel (n : ℕ) : ∑ k ∈ range n, (f (k + 1) (c (k + 1)) - f k (c (k + 1))) ≤ f n (c n) := by
    induction n with
    | zero => simpa using (by positivity : 0 ≤ f 0 (c 0))
    | succ n ih => rw [sum_range_succ]; linarith [hmono n]
  calc _ ≤ ∑ k ∈ range m, α / m * (f (k + 1) (c (k + 1)) - f k (c (k + 1))) :=
      sum_le_sum fun k _ ↦ hterm k
    _ ≤ α / m := by
      rw [← mul_sum]
      exact mul_le_of_le_one_right (by positivity) ((htel m).trans (div_le_one_of_le₀
        (measureReal_mono Set.inter_subset_right) measureReal_nonneg))

/-- If `x i` is at most the threshold `α k / m`, then the step-up count is `k` if and only if it is
`k` after replacing `x i` by `0`. -/
private theorem stepUpCount_update_zero_eq_iff (hα : 0 ≤ α) {x : Fin m → ℝ} {i : Fin m} {k : ℕ}
    (hx : x i ≤ α * k / m) : stepUpCount (fun k ↦ (k : ℝ)) α (Function.update x i 0) = k ↔
      stepUpCount (fun k ↦ (k : ℝ)) α x = k := by
  -- For `j ≥ k` the numbers of p-values at most `α j / m` agree.
  have hcard {j : ℕ} (hj : k ≤ j) : #{l | Function.update x i 0 l ≤ α * j / m} =
      #{l | x l ≤ α * j / m} := by
    congr 1
    refine filter_congr fun l _ ↦ ?_
    rcases eq_or_ne l i with rfl | hl
    · have h : x l ≤ α * j / m := hx.trans (by gcongr)
      simp only [Function.update_self, h, iff_true]
      positivity
    · rw [Function.update_of_ne hl]
  have hle : stepUpCount (fun k ↦ (k : ℝ)) α (Function.update x i 0) ≤ k ↔
      stepUpCount (fun k ↦ (k : ℝ)) α x ≤ k := by
    simp only [stepUpCount_le_iff]
    exact forall₂_congr fun j hj ↦ by rw [hcard hj.le]
  constructor <;> intro h
  · refine (hle.1 h.le).antisymm (le_stepUpCount _ α x ?_)
    have h1 := stepUpCount_le_card_filter (fun k ↦ (k : ℝ)) α (Function.update x i 0)
    rwa [h, hcard le_rfl] at h1
  · refine (hle.2 h.le).antisymm (le_stepUpCount _ α _ ?_)
    have h1 := stepUpCount_le_card_filter (fun k ↦ (k : ℝ)) α x
    rwa [h, ← hcard le_rfl] at h1

/-- If some p-value is at most `0`, then the step-up count is at least `1`. -/
private theorem one_le_stepUpCount_of_nonpos (hα : 0 ≤ α) {x : Fin m → ℝ} {i : Fin m}
    (hx : x i ≤ 0) : 1 ≤ stepUpCount (fun k ↦ (k : ℝ)) α x :=
  le_stepUpCount _ α x (card_pos.2 ⟨i, by simpa using hx.trans (by positivity)⟩)

/-- The contribution of one uniform p-value that is independent of the others to the false discovery
rate is `α / m`. -/
private theorem sum_inv_mul_measureReal_bh_eq [IsProbabilityMeasure μ] (hp : AEMeasurable p μ)
    (hα : α ∈ Set.Icc (0 : ℝ) 1) {i : Fin m}
    (hunif : ∀ t ∈ Set.Icc (0 : ℝ) 1, μ.real {ω | p ω i ≤ t} = t)
    (hind : IndepFun (fun ω ↦ p ω i) (fun ω (j : {j // j ≠ i}) ↦ p ω j) μ) :
    ∑ k ∈ range m, ((k + 1 : ℕ) : ℝ)⁻¹ * μ.real {ω | p ω i ≤ α * (k + 1 : ℕ) / m ∧
      stepUpCount (fun k ↦ (k : ℝ)) α (p ω) = k + 1} = α / m := by
  have hm : 0 < (m : ℝ) := Nat.cast_pos.2 i.pos
  -- The count with `p i` replaced by `0` is a function `G` of the other p-values.
  let ext0 : ({j // j ≠ i} → ℝ) → Fin m → ℝ := fun y j ↦ if h : j ≠ i then y ⟨j, h⟩ else 0
  have hext : Measurable ext0 := Measurable.of_eval fun j ↦ by
    by_cases h : j = i
    · simp [ext0, h]
    · simpa [ext0, h] using measurable_pi_apply (⟨j, h⟩ : {j // j ≠ i})
  have hupd (ω : Ω) : ext0 (fun j ↦ p ω j) = Function.update (p ω) i 0 := by
    ext j
    by_cases h : j = i <;> simp [ext0, h]
  let G : ({j // j ≠ i} → ℝ) → ℕ := fun y ↦ stepUpCount (fun k ↦ (k : ℝ)) α (ext0 y)
  have hG : Measurable G := (measurable_stepUpCount _ α).comp hext
  let N : Ω → ℕ := fun ω ↦ G fun j ↦ p ω j
  have hN : AEMeasurable N μ := hG.comp_aemeasurable
    (aemeasurable_pi_iff.2 fun j ↦ aemeasurable_pi_iff.1 hp j)
  have hterm : ∀ k ∈ range m, ((k + 1 : ℕ) : ℝ)⁻¹ * μ.real {ω | p ω i ≤ α * (k + 1 : ℕ) / m ∧
      stepUpCount (fun k ↦ (k : ℝ)) α (p ω) = k + 1} = α / m * μ.real (N ⁻¹' {k + 1}) := by
    intro k hk
    have hkm : ((k + 1 : ℕ) : ℝ) ≤ m := Nat.cast_le.2 (mem_range.1 hk)
    have hset : {ω | p ω i ≤ α * (k + 1 : ℕ) / m ∧
        stepUpCount (fun k ↦ (k : ℝ)) α (p ω) = k + 1} =
        (fun ω ↦ p ω i) ⁻¹' Set.Iic (α * (k + 1 : ℕ) / m) ∩
          (fun ω (j : {j // j ≠ i}) ↦ p ω j) ⁻¹' (G ⁻¹' {k + 1}) := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage, Set.mem_Iic,
        Set.mem_singleton_iff, G, hupd]
      exact and_congr_right fun h ↦ (stepUpCount_update_zero_eq_iff hα.1 h).symm
    have hc : α * (k + 1 : ℕ) / m ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨by have := hα.1; positivity, (div_le_one hm).2 (by nlinarith [hα.1, hα.2])⟩
    have hu : μ.real ((fun ω ↦ p ω i) ⁻¹' Set.Iic (α * (k + 1 : ℕ) / m)) = α * (k + 1 : ℕ) / m :=
      hunif _ hc
    rw [hset, measureReal_def, hind.measure_inter_preimage_eq_mul _ _ measurableSet_Iic
      (hG (measurableSet_singleton _)), ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def,
      hu, ← mul_assoc]
    congr 1
    field_simp
  rw [sum_congr rfl hterm, ← mul_sum]
  -- That count lies between `1` and `m`.
  have hN1 (ω : Ω) : ∃ k ∈ range m, N ω = k + 1 := by
    have h1 : 1 ≤ N ω := one_le_stepUpCount_of_nonpos hα.1 (i := i) (by simp [ext0])
    have h2 : N ω ≤ m := stepUpCount_le _ α _
    exact ⟨N ω - 1, mem_range.2 (by omega), by omega⟩
  have huniv : ⋃ k ∈ range m, N ⁻¹' {k + 1} = Set.univ :=
    Set.eq_univ_of_forall fun ω ↦ by simpa using hN1 ω
  have hsum : ∑ k ∈ range m, μ.real (N ⁻¹' {k + 1}) = 1 := by
    rw [← measureReal_biUnion_finset₀ (fun k _ l _ hkl ↦ ?_)
      fun k _ ↦ hN.nullMeasurableSet_preimage (measurableSet_singleton _)]
    · rw [huniv, probReal_univ]
    · exact (Disjoint.preimage N (by simpa using hkl)).aedisjoint
  rw [hsum, mul_one]

/-- **Exact false discovery rate of the Benjamini–Hochberg procedure.** If each p-value `p i`,
`i ∈ I₀`, of a true null hypothesis is uniform on `[0, 1]`, that is `μ {p i ≤ t} = t` for
`t ∈ [0, 1]`, and independent of the family of all the other p-values, then for `α ∈ [0, 1]` the
false discovery rate at level `α` is `α |I₀| / m`. For `m = 0` both sides are `0`. -/
theorem bh_fdr_eq (hp : AEMeasurable p μ) (hα : α ∈ Set.Icc (0 : ℝ) 1)
    (hunif : ∀ i ∈ I₀, ∀ t ∈ Set.Icc (0 : ℝ) 1, μ.real {ω | p ω i ≤ t} = t)
    (hind : ∀ i ∈ I₀, IndepFun (fun ω ↦ p ω i) (fun ω (j : {j // j ≠ i}) ↦ p ω j) μ) :
    ∫ ω, falseDiscoveryProportion I₀ (stepUpRejections (fun k ↦ (k : ℝ)) α (p ω)) ∂μ =
      α * #I₀ / m := by
  rcases I₀.eq_empty_or_nonempty with rfl | ⟨i₀, hi₀⟩
  · simp [falseDiscoveryProportion_def]
  -- Uniformity and independence of one null p-value force the total mass to be `1`.
  have hμ : IsProbabilityMeasure μ := by
    have h1 := hunif i₀ hi₀ 1 (by simp)
    have h2 : μ {ω | p ω i₀ ≤ 1} = 1 := (ENNReal.toReal_eq_one_iff _).1 h1
    have h3 := (hind i₀ hi₀).measure_inter_preimage_eq_mul (Set.Iic 1) Set.univ measurableSet_Iic
      .univ
    rw [Set.preimage_univ, Set.inter_univ] at h3
    exact ⟨by simpa [Set.preimage, h2] using h3.symm⟩
  rw [integral_falseDiscoveryProportion_bh_eq_sum hp hα.1]
  rw [sum_congr rfl fun i hi ↦ sum_inv_mul_measureReal_bh_eq hp hα (hunif i hi) (hind i hi),
    sum_const, nsmul_eq_mul, mul_div_assoc', mul_comm]

end TauCeti
