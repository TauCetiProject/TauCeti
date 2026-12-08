/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Statistics.ExponentialFamily.Basic
public import TauCeti.Statistics.Experiments.Tests

import TauCeti.Statistics.Testing.NeymanPearson.Basic

/-!
# The generalized Neyman–Pearson lemma in one-parameter exponential families

Let `P_η = exponentialFamilyMeasure ν T η` be a one-parameter exponential family with a real
statistic `T` and a reference measure `ν`, and let `ζ₁`, `ζ₂` lie in the natural parameter space.
For `ν ≠ 0` and `θ` in the natural parameter space, relative to `P_θ`
the densities of `P_{ζ₁}` and `P_{ζ₂}` are multiples of `e^{(ζ₁ - θ) T}` and `e^{(ζ₂ - θ) T}`,
so the generalized Neyman–Pearson lemma (`TauCeti.integral_le_of_generalized_neyman_pearson`)
with two side conditions becomes a comparison for tests with the threshold
`K₁ e^{(ζ₁ - θ) T} + K₂ e^{(ζ₂ - θ) T}`. These are the optimality and level steps of two-sided
tests in exponential families. For `ν = 0`, or `θ` outside the natural parameter space,
`P_θ = 0`; the comparisons treat these zero-measure cases separately.

## Main results

* `TauCeti.integral_le_of_exponentialFamily_neyman_pearson`: a test `φ` rejecting where
  `K₁ e^{(ζ₁ - θ) T} + K₂ e^{(ζ₂ - θ) T} < 1` and accepting where it exceeds `1` has at least the
  power at `θ` of every test `ψ` with `Kᵢ E_{ζᵢ} ψ ≤ Kᵢ E_{ζᵢ} φ`.
* `TauCeti.integral_le_size_of_exponentialFamily_neyman_pearson`: a test of size `α` at `ζ₁` and
  `ζ₂` accepting where the threshold is below `1` and rejecting where it exceeds `1` has power at
  most `α` at `θ`.

The proofs are adapted from B. Braams, `lean-CKSD` (<https://github.com/bjbraams/lean-CKSD>), file
`CKSD/Inference/Testing.lean` (`integral_le_of_exp_threshold`,
`integral_le_of_exp_threshold_flip`), there for a structure of regular scalar exponential families.

## References

* E. L. Lehmann and J. P. Romano, *Testing Statistical Hypotheses*, 3rd ed., Springer, 2005,
  Theorem 3.6.1 and §3.7.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set
open scoped RealInnerProductSpace

namespace TauCeti

variable {X : Type*} [MeasurableSpace X] {ν : Measure X} {T : X → ℝ}

/-- **Generalized Neyman–Pearson comparison in a one-parameter exponential family.**
Let `ζ₁` and `ζ₂` belong to the natural parameter space, and let `φ` and `ψ` be statistical
tests. The target parameter `θ` is unrestricted. If `φ` rejects where
`K₁ e^{(ζ₁ - θ) T} + K₂ e^{(ζ₂ - θ) T} < 1` and accepts where it exceeds `1`, and
`ψ` satisfies the side conditions `Kᵢ E_{ζᵢ} ψ ≤ Kᵢ E_{ζᵢ} φ`, then `E_θ ψ ≤ E_θ φ`. -/
theorem integral_le_of_exponentialFamily_neyman_pearson {θ ζ₁ ζ₂ : ℝ}
    (hζ₁ : ζ₁ ∈ naturalParameterSpace ν T)
    (hζ₂ : ζ₂ ∈ naturalParameterSpace ν T) (K₁ K₂ : ℝ) {φ ψ : X → ℝ}
    (hφ : IsStatisticalTest φ) (hψ : IsStatisticalTest ψ)
    (hthr : ∀ x, (K₁ * exp ((ζ₁ - θ) * T x) + K₂ * exp ((ζ₂ - θ) * T x) < 1 → φ x = 1) ∧
      (1 < K₁ * exp ((ζ₁ - θ) * T x) + K₂ * exp ((ζ₂ - θ) * T x) → φ x = 0))
    (h₁ : K₁ * ∫ x, ψ x ∂exponentialFamilyMeasure ν T ζ₁ ≤
      K₁ * ∫ x, φ x ∂exponentialFamilyMeasure ν T ζ₁)
    (h₂ : K₂ * ∫ x, ψ x ∂exponentialFamilyMeasure ν T ζ₂ ≤
      K₂ * ∫ x, φ x ∂exponentialFamilyMeasure ν T ζ₂) :
    ∫ x, ψ x ∂exponentialFamilyMeasure ν T θ ≤ ∫ x, φ x ∂exponentialFamilyMeasure ν T θ := by
  -- For `ν = 0`, or `θ` outside the natural parameter space, `P_θ = 0`.
  rcases eq_zero_or_neZero ν with rfl | _
  · simp
  by_cases hθ : θ ∈ naturalParameterSpace ν T
  swap
  · simp only [exponentialFamilyMeasure_of_notMem_naturalParameterSpace hθ,
      integral_zero_measure, le_refl]
  set f : ℝ → X → ℝ := fun s x ↦ exp ⟪s, T x⟫
  set Z : ℝ → ℝ := fun s ↦ ∫ y, f s y ∂ν
  have hZθ : 0 < Z θ := integral_exp_pos (mem_naturalParameterSpace.mp hθ)
  have hZζ₁ : 0 < Z ζ₁ := integral_exp_pos (mem_naturalParameterSpace.mp hζ₁)
  have hZζ₂ : 0 < Z ζ₂ := integral_exp_pos (mem_naturalParameterSpace.mp hζ₂)
  have hint (s : ℝ) (g : X → ℝ) :
      ∫ x, g x ∂exponentialFamilyMeasure ν T s = (∫ x, g x * f s x ∂ν) / Z s := by
    simpa only [f, Z, mul_comm] using (integral_exponentialFamilyMeasure_eq_div g
      (ν := ν) (T := T) (η := s))
  have hch (ζ : ℝ) (x : X) : f ζ x = f θ x * exp ((ζ - θ) * T x) := by
    simp only [f, Real.inner_apply]
    rw [← exp_add]
    congr 1
    ring
  have hf (i : Fin 2) : Integrable (![f ζ₁, f ζ₂] i) ν := by
    fin_cases i
    exacts [mem_naturalParameterSpace.mp hζ₁, mem_naturalParameterSpace.mp hζ₂]
  rw [hint θ ψ, hint θ φ]
  apply (div_le_div_iff_of_pos_right hZθ).2
  refine integral_le_of_generalized_neyman_pearson (ι := Fin 2) ν (f θ) ![f ζ₁, f ζ₂]
    ![K₁, K₂] (mem_naturalParameterSpace.mp hθ) hf
    φ ψ (fun i ↦ hφ.integrable_mul (hf i)) hψ (ae_of_all _ fun x ↦ ?_) ?_
  · simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, hch ζ₁,
      hch ζ₂]
    rw [mul_left_comm K₁, mul_left_comm K₂, ← mul_add]
    have hpos : 0 < f θ x := exp_pos _
    exact ⟨fun h ↦ (hthr x).1 ((mul_lt_iff_lt_one_right hpos).1 h),
      fun h ↦ (hthr x).2 ((lt_mul_iff_one_lt_right hpos).1 h)⟩
  · rw [hint ζ₁ ψ, hint ζ₁ φ] at h₁
    rw [hint ζ₂ ψ, hint ζ₂ φ] at h₂
    have e₁ : K₁ * ∫ x, ψ x * f ζ₁ x ∂ν ≤ K₁ * ∫ x, φ x * f ζ₁ x ∂ν :=
      (div_le_div_iff_of_pos_right hZζ₁).1 (by simpa only [mul_div_assoc] using h₁)
    have e₂ : K₂ * ∫ x, ψ x * f ζ₂ x ∂ν ≤ K₂ * ∫ x, φ x * f ζ₂ x ∂ν :=
      (div_le_div_iff_of_pos_right hZζ₂).1 (by simpa only [mul_div_assoc] using h₂)
    simpa only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] using add_le_add e₁ e₂

/-- The flipped comparison: let `ζ₁` and `ζ₂` belong to the natural parameter space and let
`φ` be a statistical test. The target parameter `θ` is unrestricted. If `φ` has size `α` at
`ζ₁` and `ζ₂`, accepts where
`K₁ e^{(ζ₁ - θ) T} + K₂ e^{(ζ₂ - θ) T} < 1` and rejects where it exceeds `1`, then
`E_θ φ ≤ α`: this is `integral_le_of_exponentialFamily_neyman_pearson` for `1 - φ` against
the constant test `1 - α`. -/
theorem integral_le_size_of_exponentialFamily_neyman_pearson {θ ζ₁ ζ₂ : ℝ}
    (hζ₁ : ζ₁ ∈ naturalParameterSpace ν T)
    (hζ₂ : ζ₂ ∈ naturalParameterSpace ν T) (K₁ K₂ : ℝ) {α : ℝ}
    {φ : X → ℝ} (hφ : IsStatisticalTest φ)
    (h₁ : ∫ x, φ x ∂exponentialFamilyMeasure ν T ζ₁ = α)
    (h₂ : ∫ x, φ x ∂exponentialFamilyMeasure ν T ζ₂ = α)
    (hthr : ∀ x, (K₁ * exp ((ζ₁ - θ) * T x) + K₂ * exp ((ζ₂ - θ) * T x) < 1 → φ x = 0) ∧
      (1 < K₁ * exp ((ζ₁ - θ) * T x) + K₂ * exp ((ζ₂ - θ) * T x) → φ x = 1)) :
    ∫ x, φ x ∂exponentialFamilyMeasure ν T θ ≤ α := by
  rcases eq_zero_or_neZero ν with rfl | _
  · simp only [exponentialFamilyMeasure_zero_measure, integral_zero_measure] at h₁ ⊢
    exact h₁.le
  have := isProbabilityMeasure_exponentialFamilyMeasure hζ₁
  have hα : α ∈ Icc (0 : ℝ) 1 := h₁ ▸ hφ.integral_mem_Icc _
  have hconst : IsStatisticalTest (fun _ : X ↦ 1 - α) :=
    IsStatisticalTest.const ⟨by linarith [hα.2], by linarith [hα.1]⟩
  have hside (ζ : ℝ) (hζ : ζ ∈ naturalParameterSpace ν T)
      (hζα : ∫ x, φ x ∂exponentialFamilyMeasure ν T ζ = α) (K : ℝ) :
      K * ∫ x, (1 - α) ∂exponentialFamilyMeasure ν T ζ ≤
        K * ∫ x, (1 - φ x) ∂exponentialFamilyMeasure ν T ζ := by
    have := isProbabilityMeasure_exponentialFamilyMeasure hζ
    rw [hφ.integral_one_sub, hζα, integral_const, probReal_univ, one_smul]
  by_cases hθ : θ ∈ naturalParameterSpace ν T
  swap
  · rw [exponentialFamilyMeasure_of_notMem_naturalParameterSpace hθ, integral_zero_measure]
    exact hα.1
  have key := integral_le_of_exponentialFamily_neyman_pearson hζ₁ hζ₂ K₁ K₂ hφ.one_sub hconst
    (fun x ↦ ⟨fun h ↦ by rw [(hthr x).1 h, sub_zero], fun h ↦ by rw [(hthr x).2 h, sub_self]⟩)
    (hside ζ₁ hζ₁ h₁ _) (hside ζ₂ hζ₂ h₂ _)
  have := isProbabilityMeasure_exponentialFamilyMeasure hθ
  rw [hφ.integral_one_sub, integral_const, probReal_univ, one_smul] at key
  linarith

end TauCeti
