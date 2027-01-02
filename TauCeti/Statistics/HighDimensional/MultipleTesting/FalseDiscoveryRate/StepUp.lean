/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Statistics.HighDimensional.MultipleTesting.Basic
public import TauCeti.Statistics.HighDimensional.MultipleTesting.StepUp

/-!
# False discovery proportion and rate of step-up procedures

For nondecreasing thresholds, partition the contribution of each true null hypothesis by the
positive values of the step-up count. Integrating gives the false discovery rate as a finite
sum of joint probabilities weighted by the reciprocal count.
-/

public section

open Finset MeasureTheory

namespace TauCeti

variable {m : ℕ} {β : ℕ → ℝ} {α : ℝ}

/-- For nondecreasing `β` and `0 ≤ α`, the step-up false discovery proportion is a sum over
the true null hypotheses and the positive values of the step-up count. -/
theorem falseDiscoveryProportion_stepUpRejections_eq_sum (hβ : Monotone β)
    (hα : 0 ≤ α) (I₀ : Finset (Fin m))
    (x : Fin m → ℝ) :
    falseDiscoveryProportion I₀ (stepUpRejections β α x) =
      ∑ i ∈ I₀, ∑ k ∈ range m, {y : Fin m → ℝ | y i ≤ α * β (k + 1) / m ∧
        stepUpCount β α y = k + 1}.indicator (fun _ ↦ ((k + 1 : ℕ) : ℝ)⁻¹) x := by
  have hle := stepUpCount_le β α x
  rw [falseDiscoveryProportion_def, card_stepUpRejections hβ hα,
    inter_comm, ← filter_mem_eq_inter, card_filter, Nat.cast_sum, sum_div]
  refine sum_congr rfl fun i _ ↦ ?_
  simp only [Set.indicator_apply, Set.mem_ofPred_eq, mem_stepUpRejections]
  obtain ⟨K, hK⟩ : ∃ K, stepUpCount β α x = K := ⟨_, rfl⟩
  simp only [hK] at hle ⊢
  rcases K with _ | n
  · simp
  · rw [sum_eq_single_of_mem n (mem_range.2 hle) fun k _ hk ↦ by simp [hk.symm]]
    have h1 : (1 : ℝ) ≤ (n + 1 : ℕ) := by exact_mod_cast Nat.succ_pos n
    rw [max_eq_left h1]
    simp only [ne_eq, Nat.succ_ne_zero, not_false_eq_true, true_and, and_true, Nat.cast_ite,
      Nat.cast_one, Nat.cast_zero, ite_div, one_div, zero_div]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {p : Ω → Fin m → ℝ} {I₀ : Finset (Fin m)}

/-- For nondecreasing `β` and `0 ≤ α`, the step-up false discovery rate of an almost everywhere
measurable family of p-values under a finite measure is a weighted sum of joint event measures. -/
theorem integral_falseDiscoveryProportion_stepUpRejections_eq_sum [IsFiniteMeasure μ]
    (hβ : Monotone β) (hp : AEMeasurable p μ) (hα : 0 ≤ α) :
    ∫ ω, falseDiscoveryProportion I₀ (stepUpRejections β α (p ω)) ∂μ =
      ∑ i ∈ I₀, ∑ k ∈ range m, ((k + 1 : ℕ) : ℝ)⁻¹ * μ.real {ω | p ω i ≤ α * β (k + 1) / m ∧
        stepUpCount β α (p ω) = k + 1} := by
  have hS (i : Fin m) (k : ℕ) : NullMeasurableSet {ω | p ω i ≤ α * β (k + 1) / m ∧
      stepUpCount β α (p ω) = k + 1} μ :=
    hp.nullMeasurableSet_preimage ((measurableSet_le (measurable_pi_apply i) measurable_const).inter
      (measurableSet_eq_fun (measurable_stepUpCount _ α) measurable_const))
  have hint (i : Fin m) (k : ℕ) : Integrable ({ω | p ω i ≤ α * β (k + 1) / m ∧
      stepUpCount β α (p ω) = k + 1}.indicator fun _ ↦ ((k + 1 : ℕ) : ℝ)⁻¹) μ :=
    (integrable_const _).indicator₀ (hS i k)
  calc _ = ∫ ω, ∑ i ∈ I₀, ∑ k ∈ range m, {ω | p ω i ≤ α * β (k + 1) / m ∧
        stepUpCount β α (p ω) = k + 1}.indicator
          (fun _ ↦ ((k + 1 : ℕ) : ℝ)⁻¹) ω ∂μ :=
      integral_congr_ae (.of_forall fun ω ↦ by
        simpa only [← Set.indicator_comp_right, Set.preimage_ofPred_eq, Function.comp_def] using
          falseDiscoveryProportion_stepUpRejections_eq_sum hβ hα I₀ (p ω))
    _ = _ := by
      rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun k _ ↦ hint i k]
      refine sum_congr rfl fun i _ ↦ ?_
      rw [integral_finsetSum _ fun k _ ↦ hint i k]
      refine sum_congr rfl fun k _ ↦ ?_
      rw [integral_indicator₀ (hS i k), setIntegral_const, smul_eq_mul, mul_comm]

end TauCeti
