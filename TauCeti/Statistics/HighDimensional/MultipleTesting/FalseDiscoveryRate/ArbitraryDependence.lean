/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Statistics.HighDimensional.MultipleTesting.Basic
public import TauCeti.Statistics.HighDimensional.MultipleTesting.StepUp
import TauCeti.Algebra.BigOperators.Field
import TauCeti.MeasureTheory.Integral.Bochner.ExceptionalSet

/-!
# The false discovery rate of step-up procedures under arbitrary dependence

We test `m` hypotheses with random p-values `p : Ω → Fin m → ℝ`, of which those in `I₀` are true
nulls with valid p-values. Nothing is assumed on the joint law of the p-values. The false discovery
rate of a procedure is the expectation of its false discovery proportion.

## Main results

* `TauCeti.stepUp_fdr_le`: for `α ≥ 0` and `β` nonnegative and nondecreasing on `{1, …, m}`, the
  step-up procedure with thresholds `α β(k) / m` has false discovery rate at most
  `α (|I₀| / m) (∑_{1 ≤ j < m} β(j) / (j (j + 1)) + β(m) / m)`.
* `TauCeti.stepUp_natCast_fdr_le`: the Benjamini–Hochberg procedure, `β(k) = k`, has false discovery
  rate at most `α (|I₀| / m) H_m` with `H_m = ∑_{1 ≤ j ≤ m} 1 / j`.
* `TauCeti.by_fdr_le`: the Benjamini–Yekutieli procedure, `β(k) = k / H_m`, has false discovery rate
  at most `α |I₀| / m`.

## Implementation notes

The p-values need not be measurable. If they are, the false discovery proportion is a bounded random
variable and the integrals below are its expectation. If it is not almost everywhere strongly
measurable, its Bochner integral is `0` by convention and the bounds are trivial.

## References

* C. Giraud, *Introduction to High-Dimensional Statistics*, 2nd ed., CRC Press, 2021, §10.2
  (Thm 10.2, p. 209, and Cor 10.3, p. 211).
* T. Dickhaus, *Simultaneous Statistical Inference*, Springer, 2014, Thm 5.5 (p. 81).
-/

public section

open MeasureTheory Finset

namespace TauCeti

variable {m : ℕ}

/-! ### The weights of the summation by parts -/

/-- The weights `1 / (j (j + 1))` for `j < m` and `1 / m` for `j = m`, whose sum over `k ≤ j ≤ m`
is `1 / k`. -/
private noncomputable def stepUpWeight (m j : ℕ) : ℝ :=
  if j < m then ((j : ℝ) * (j + 1))⁻¹ else (m : ℝ)⁻¹

private theorem stepUpWeight_nonneg (m j : ℕ) : 0 ≤ stepUpWeight m j := by
  unfold stepUpWeight
  split_ifs <;> positivity

/-- A weighted sum over `k ≤ j ≤ m`, with the last term split off. -/
private theorem sum_stepUpWeight_mul (g : ℕ → ℝ) {k : ℕ} (hk : k ≤ m) :
    ∑ j ∈ Icc k m, stepUpWeight m j * g j = ∑ j ∈ Ico k m, g j / (j * (j + 1)) + g m / m := by
  rw [← Ico_add_one_right_eq_Icc, sum_Ico_succ_top hk]
  congr 1
  · refine sum_congr rfl fun j hj ↦ ?_
    rw [stepUpWeight, ite_eq_left (mem_Ico.1 hj).2, div_eq_inv_mul]
  · rw [stepUpWeight, ite_eq_right (lt_irrefl m), div_eq_inv_mul]

/-- The weights sum to `1 / k` over `k ≤ j ≤ m`, for `1 ≤ k`. -/
private theorem sum_stepUpWeight {k : ℕ} (hk : 1 ≤ k) (hkm : k ≤ m) :
    ∑ j ∈ Icc k m, stepUpWeight m j = (k : ℝ)⁻¹ := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hk
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' (hk.trans hkm)
  have hsum : ∑ j ∈ Ico (k + 1) (n + 1), (1 : ℝ) / (j * (j + 1)) =
      ((k : ℝ) + 1)⁻¹ - ((n : ℝ) + 1)⁻¹ := by
    rw [← sum_Ico_inv_add_one_mul_add_two (Nat.le_of_succ_le_succ hkm), ← sum_Ico_add']
    refine sum_congr rfl fun j _ ↦ ?_
    rw [one_div, Nat.cast_add_one, add_assoc, one_add_one_eq_two]
  have h := sum_stepUpWeight_mul (fun _ ↦ 1) hkm
  rw [hsum] at h
  simpa using h

/-! ### The general step-up bound -/

/-- The false discovery proportion of a step-up procedure is at most the sum, over the true nulls
`i` and over `1 ≤ j ≤ m`, of the weights at `j` for which `x i ≤ α β(j) / m`. -/
private theorem falseDiscoveryProportion_stepUpRejections_le (I₀ : Finset (Fin m)) {α : ℝ}
    (hα : 0 ≤ α) {β : ℕ → ℝ} (hβ : MonotoneOn β (Set.Icc 1 m)) (x : Fin m → ℝ) :
    falseDiscoveryProportion I₀ (stepUpRejections β α x) ≤
      ∑ a ∈ I₀ ×ˢ Icc 1 m, if x a.1 ≤ α * β a.2 / m then stepUpWeight m a.2 else 0 := by
  have hw (i j) : 0 ≤ if x i ≤ α * β j / m then stepUpWeight m j else 0 := by
    split_ifs
    exacts [stepUpWeight_nonneg m j, le_rfl]
  rcases Nat.eq_zero_or_pos (stepUpCount β α x) with h0 | hK
  · rw [(stepUpRejections_eq_empty_iff β α x).2 h0, falseDiscoveryProportion_empty]
    exact sum_nonneg fun a _ ↦ hw a.1 a.2
  set K := stepUpCount β α x
  have hKm : K ≤ m := stepUpCount_le β α x
  have hR : K ≤ #(stepUpRejections β α x) := by
    rw [stepUpRejections_def, ite_eq_right hK.ne']
    exact stepUpCount_le_card_filter β α x
  rw [sum_product]
  calc falseDiscoveryProportion I₀ (stepUpRejections β α x)
    _ ≤ #(stepUpRejections β α x ∩ I₀) / (K : ℝ) := by
        rw [falseDiscoveryProportion_def]
        gcongr
        exact le_max_of_le_left (mod_cast hR)
    _ = ∑ i ∈ I₀, if i ∈ stepUpRejections β α x then (K : ℝ)⁻¹ else 0 := by
        rw [← sum_filter, sum_const, nsmul_eq_mul, div_eq_mul_inv, filter_mem_eq_inter, inter_comm]
    _ ≤ _ := sum_le_sum fun i _ ↦ ?_
  split_ifs with hi
  swap
  · exact sum_nonneg fun j _ ↦ hw i j
  -- A rejected `i` has `x i ≤ α β(K) / m ≤ α β(j) / m` for `K ≤ j ≤ m`.
  rw [← sum_stepUpWeight hK hKm]
  refine (sum_le_sum fun j hj ↦ ?_).trans
    (sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_left hK) fun j _ _ ↦ hw i j)
  have hj' := mem_Icc.1 hj
  rw [ite_eq_left ((mem_stepUpRejections.1 hi).2.trans ?_)]
  gcongr
  exact hβ ⟨hK, hKm⟩ ⟨Nat.le_trans hK hj'.1, hj'.2⟩ hj'.1

variable {Ω : Type*} [MeasurableSpace Ω]

/-- **The false discovery rate of a step-up procedure under arbitrary dependence.** For `α ≥ 0` and
`β` nondecreasing on `{1, …, m}` with `β(1) ≥ 0`, the step-up procedure with thresholds `α β(k) / m`
has false discovery rate at most
`α (|I₀| / m) (∑_{1 ≤ j < m} β(j) / (j (j + 1)) + β(m) / m)`, whatever the joint law of the
p-values, provided those of the true nulls `I₀` are valid. -/
theorem stepUp_fdr_le {μ : Measure Ω} [IsZeroOrProbabilityMeasure μ] {p : Ω → Fin m → ℝ}
    {I₀ : Finset (Fin m)} {α : ℝ} (hα : 0 ≤ α) {β : ℕ → ℝ} (hβ : MonotoneOn β (Set.Icc 1 m))
    (hβ1 : 0 ≤ β 1) (hvalid : ∀ i ∈ I₀, IsValidPValue μ (fun ω ↦ p ω i)) :
    ∫ ω, falseDiscoveryProportion I₀ (stepUpRejections β α (p ω)) ∂μ ≤
      α * #I₀ / m * (∑ j ∈ Ico 1 m, β j / (j * (j + 1)) + β m / m) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [eq_empty_of_isEmpty (stepUpRejections _ _ _)]
  calc ∫ ω, falseDiscoveryProportion I₀ (stepUpRejections β α (p ω)) ∂μ
    _ ≤ ∑ a ∈ I₀ ×ˢ Icc 1 m,
          stepUpWeight m a.2 * μ.real {ω | p ω a.1 ≤ α * β a.2 / m} := by
        refine integral_le_sum_mul_measureReal (fun a _ ↦ stepUpWeight_nonneg m a.2)
          (fun a _ ↦ measure_ne_top _ _) (.of_forall fun ω ↦ ?_)
        simpa only [Set.indicator_apply, Set.mem_ofPred_eq] using
          falseDiscoveryProportion_stepUpRejections_le I₀ hα hβ (p ω)
    _ ≤ ∑ a ∈ I₀ ×ˢ Icc 1 m, stepUpWeight m a.2 * (α * β a.2 / m) := by
        refine sum_le_sum fun a ha ↦ ?_
        obtain ⟨hi, hj⟩ := mem_product.1 ha
        have hj' := mem_Icc.1 hj
        have hβj : 0 ≤ β a.2 := hβ1.trans (hβ ⟨le_rfl, hm⟩ hj' hj'.1)
        exact mul_le_mul_of_nonneg_left ((hvalid a.1 hi).measureReal_le (by positivity))
          (stepUpWeight_nonneg m a.2)
    _ = α * #I₀ / m * ∑ j ∈ Icc 1 m, stepUpWeight m j * β j := by
        simp only [sum_product]
        rw [sum_const, nsmul_eq_mul, mul_sum, mul_sum]
        exact sum_congr rfl fun j _ ↦ by ring
    _ = _ := by rw [sum_stepUpWeight_mul β hm]

/-! ### The Benjamini–Hochberg and Benjamini–Yekutieli procedures -/

/-- **The Benjamini–Hochberg procedure under arbitrary dependence.** For `α ≥ 0` the step-up
procedure with thresholds `α k / m` has false discovery rate at most
`α (|I₀| / m) ∑_{1 ≤ j ≤ m} 1 / j`, whatever the joint law of the p-values, provided those of the
true nulls `I₀` are valid. -/
theorem stepUp_natCast_fdr_le {μ : Measure Ω} [IsZeroOrProbabilityMeasure μ] {p : Ω → Fin m → ℝ}
    {I₀ : Finset (Fin m)} {α : ℝ} (hα : 0 ≤ α)
    (hvalid : ∀ i ∈ I₀, IsValidPValue μ (fun ω ↦ p ω i)) :
    ∫ ω, falseDiscoveryProportion I₀ (stepUpRejections (fun k ↦ (k : ℝ)) α (p ω)) ∂μ ≤
      α * #I₀ / m * ∑ j ∈ Icc 1 m, (j : ℝ)⁻¹ := by
  refine (stepUp_fdr_le hα (Nat.mono_cast.monotoneOn _) (Nat.cast_nonneg 1) hvalid).trans_eq ?_
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  congr 1
  -- Both sides are `1 + ∑_{1 ≤ j < m} 1 / (j + 1)`.
  have hm' : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hm.ne'
  rw [← add_sum_Ioc_eq_sum_Icc (f := fun j : ℕ ↦ (j : ℝ)⁻¹) hm, ← Ico_add_one_add_one_eq_Ioc,
    ← sum_Ico_add', div_self hm', Nat.cast_one, inv_one, add_comm]
  congr 1
  refine sum_congr rfl fun j hj ↦ ?_
  have hj0 : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.one_le_iff_ne_zero.1 (mem_Ico.1 hj).1)
  rw [Nat.cast_add_one, div_mul_cancel_left₀ hj0]

/-- **The Benjamini–Yekutieli procedure controls the false discovery rate.** For `α ≥ 0` the step-up
procedure with thresholds `α k / (m H_m)`, where `H_m = ∑_{1 ≤ j ≤ m} 1 / j`, has false discovery
rate at most `α |I₀| / m`, whatever the joint law of the p-values, provided those of the true nulls
`I₀` are valid. -/
theorem by_fdr_le {μ : Measure Ω} [IsZeroOrProbabilityMeasure μ] {p : Ω → Fin m → ℝ}
    {I₀ : Finset (Fin m)} {α : ℝ} (hα : 0 ≤ α)
    (hvalid : ∀ i ∈ I₀, IsValidPValue μ (fun ω ↦ p ω i)) :
    ∫ ω, falseDiscoveryProportion I₀
        (stepUpRejections (fun k ↦ k / ∑ j ∈ Icc 1 m, (j : ℝ)⁻¹) α (p ω)) ∂μ ≤
      α * #I₀ / m := by
  -- This is the Benjamini–Hochberg procedure at the level `α / H_m`.
  simp only [stepUpRejections_div_const]
  refine (stepUp_natCast_fdr_le (div_nonneg hα (sum_nonneg fun j _ ↦ by positivity))
    hvalid).trans_eq ?_
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  have hH : ∑ j ∈ Icc 1 m, (j : ℝ)⁻¹ ≠ 0 :=
    (sum_pos (fun j hj ↦ inv_pos.2 (Nat.cast_pos.2 (mem_Icc.1 hj).1)) (nonempty_Icc.2 hm)).ne'
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_mul_eq_mul_div, mul_div_cancel_right₀ _ hH]

end TauCeti
