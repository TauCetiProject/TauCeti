/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Statistics.ExponentialFamily.Basic
public import TauCeti.Statistics.Experiments.Tests

import TauCeti.Statistics.Testing.NeymanPearson

/-!
# The generalized Neyman–Pearson lemma in one-parameter exponential families

Let `P_η = exponentialFamilyMeasure ν T η` be a one-parameter exponential family with a real
statistic `T` and a reference measure `ν`, and let `ζ₁`, `ζ₂` lie in the natural parameter space
(for `θ` outside it, or `ν = 0`, `P_θ = 0` and the comparisons are trivial). Relative to `P_θ`
the densities of `P_{ζ₁}` and `P_{ζ₂}` are multiples of `e^{(ζ₁ - θ) T}` and `e^{(ζ₂ - θ) T}`,
so the generalized Neyman–Pearson lemma (`TauCeti.integral_le_of_generalized_neyman_pearson`)
with two side conditions becomes a comparison for tests with the threshold
`K₁ e^{(ζ₁ - θ) T} + K₂ e^{(ζ₂ - θ) T}`. These are the optimality and level steps of two-sided
tests in exponential families.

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

/-- **Generalized Neyman–Pearson comparison in a one-parameter exponential family.** If `φ`
rejects where `K₁ e^{(ζ₁ - θ) T} + K₂ e^{(ζ₂ - θ) T} < 1` and accepts where it exceeds `1`, and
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
  · rw [mem_naturalParameterSpace] at hθ
    simp only [exponentialFamilyMeasure_def, tilted_of_not_integrable hθ, integral_zero_measure,
      le_refl]
  set p : ℝ → X → ℝ := fun s x ↦ exp ⟪s, T x⟫ / ∫ y, exp ⟪s, T y⟫ ∂ν with hp
  set Z : ℝ → ℝ := fun s ↦ ∫ y, exp ⟪s, T y⟫ ∂ν with hZ
  -- Change of reference parameter for the densities.
  have hch (ζ : ℝ) (hζ : ζ ∈ naturalParameterSpace ν T) (K : ℝ) (x : X) :
      K * (Z ζ / Z θ) * p ζ x = p θ x * (K * exp ((ζ - θ) * T x)) := by
    have hZζ := (integral_exp_pos (mem_naturalParameterSpace.mp hζ)).ne'
    have hZθ := (integral_exp_pos (mem_naturalParameterSpace.mp hθ)).ne'
    simp only [hp, hZ]
    rw [show ⟪ζ, T x⟫ = ⟪θ, T x⟫ + (ζ - θ) * T x by simp only [Real.inner_apply]; ring, exp_add]
    field_simp
  rw [integral_exponentialFamilyMeasure_eq_integral_mul,
    integral_exponentialFamilyMeasure_eq_integral_mul]
  have hf (i : Fin 2) : Integrable (![p ζ₁, p ζ₂] i) ν := by
    fin_cases i
    exacts [integrable_exp_inner_div_integral ν T ζ₁, integrable_exp_inner_div_integral ν T ζ₂]
  refine integral_le_of_generalized_neyman_pearson (ι := Fin 2) ν (p θ) ![p ζ₁, p ζ₂]
    ![K₁ * (Z ζ₁ / Z θ), K₂ * (Z ζ₂ / Z θ)] (integrable_exp_inner_div_integral ν T θ) hf
    φ ψ (fun i ↦ hφ.integrable_mul (hf i)) hψ (ae_of_all _ fun x ↦ ?_) ?_
  · simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, hch ζ₁ hζ₁,
      hch ζ₂ hζ₂, ← mul_add]
    have hpos : 0 < p θ x :=
      div_pos (exp_pos _) (integral_exp_pos (mem_naturalParameterSpace.mp hθ))
    exact ⟨fun h ↦ (hthr x).1 (by simpa using (mul_lt_iff_lt_one_right hpos).1 h),
      fun h ↦ (hthr x).2 (by simpa using (lt_mul_iff_one_lt_right hpos).1 h)⟩
  · have hZ₁ : 0 ≤ Z ζ₁ / Z θ :=
      div_nonneg (integral_exp_pos (mem_naturalParameterSpace.mp hζ₁)).le
        (integral_exp_pos (mem_naturalParameterSpace.mp hθ)).le
    have hZ₂ : 0 ≤ Z ζ₂ / Z θ :=
      div_nonneg (integral_exp_pos (mem_naturalParameterSpace.mp hζ₂)).le
        (integral_exp_pos (mem_naturalParameterSpace.mp hθ)).le
    rw [integral_exponentialFamilyMeasure_eq_integral_mul,
      integral_exponentialFamilyMeasure_eq_integral_mul] at h₁ h₂
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    have e₁ := mul_le_mul_of_nonneg_right h₁ hZ₁
    have e₂ := mul_le_mul_of_nonneg_right h₂ hZ₂
    linarith

/-- The flipped comparison: if `φ` has size `α` at `ζ₁` and `ζ₂`, accepts where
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
  · rw [mem_naturalParameterSpace] at hθ
    rw [exponentialFamilyMeasure_def, tilted_of_not_integrable hθ, integral_zero_measure]
    exact hα.1
  have key := integral_le_of_exponentialFamily_neyman_pearson hζ₁ hζ₂ K₁ K₂ hφ.one_sub hconst
    (fun x ↦ ⟨fun h ↦ by rw [(hthr x).1 h, sub_zero], fun h ↦ by rw [(hthr x).2 h, sub_self]⟩)
    (hside ζ₁ hζ₁ h₁ _) (hside ζ₂ hζ₂ h₂ _)
  have := isProbabilityMeasure_exponentialFamilyMeasure hθ
  rw [hφ.integral_one_sub, integral_const, probReal_univ, one_smul] at key
  linarith

end TauCeti
