/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import TauCeti.Statistics.Learning.Rademacher.Basic
import TauCeti.Analysis.Normed.Module.RademacherSum.Basic

/-!
# Rademacher complexity of linear classes

A class of functions `u ↦ ⟪w t, φ u⟫` on a real inner product space, with weights `w t` of norm
at most `B` and a feature map `φ`, has empirical Rademacher complexity at most
`(B / n) √(∑ i, ‖φ (z i)‖ ^ 2)` on a sample `z` of size `n`, and at most `B r / √n` when the
features of the sample have norm at most `r`.

## Main results

* `TauCeti.expect_norm_sum_labelSign_smul_le`: in a real inner product space the average over
  the sign vectors `σ : ι → Bool` of `‖∑ i, σ_i y i‖` is at most `√(∑ i, ‖y i‖ ^ 2)`.
* `TauCeti.empiricalRademacherComplexity_inner_le`,
  `TauCeti.empiricalRademacherComplexity_inner_le_of_norm_le`: the two bounds for a linear class.

## References

* M. Mohri, A. Rostamizadeh and A. Talwalkar, *Foundations of Machine Learning*, 2nd ed., MIT
  Press, 2018, Thm. 6.12 (p. 118).
-/

public section

noncomputable section

open Finset
open scoped BigOperators RealInnerProductSpace

namespace TauCeti

/-! ### Rademacher sums in an inner product space -/

/-- In a real inner product space the average over the sign vectors `σ : ι → Bool` of the norm
of the signed sum `∑ i, σ_i y i` is at most `√(∑ i, ‖y i‖ ^ 2)`: the first Rademacher moment is
at most the second, which is the `ℓ²` norm of the family. -/
theorem expect_norm_sum_labelSign_smul_le {ι H : Type*} [Fintype ι] [DecidableEq ι]
    [SeminormedAddCommGroup H] [InnerProductSpace ℝ H] (y : ι → H) :
    𝔼 σ : ι → Bool, ‖∑ i, labelSign (σ i) • y i‖ ≤ √(∑ i, ‖y i‖ ^ 2) := by
  have h : 𝔼 σ : ι → Bool, ‖∑ i, labelSign (σ i) • y i‖ = rademacherMoment 1 y := by
    rw [rademacherMoment_one, ← expect_comp_labelUnit]
    simp only [labelUnit_smul]
  rw [h]
  calc rademacherMoment 1 y ≤ rademacherMoment 2 y :=
        rademacherMoment_mono_exponent one_pos one_le_two y
    _ = √(∑ i, ‖y i‖ ^ 2) := by
        rw [rademacherMoment_two, rademacherSecondMoment_eq_norm_toLp_two ℝ,
          PiLp.norm_eq_of_L2]

/-! ### Linear classes -/

section Linear

variable {T Z H : Type*} [SeminormedAddCommGroup H] [InnerProductSpace ℝ H] {n : ℕ} {B : ℝ}

/-- **Rademacher complexity of a linear class.** The class of the functions `u ↦ ⟪w t, φ u⟫`,
for weights `w t` of norm at most `B` in a real inner product space and a feature map `φ`, has
empirical Rademacher complexity at most `(B / n) √(∑ i, ‖φ (z i)‖ ^ 2)` on a sample `z` of size
`n`. For `n = 0` the bound is `0`, and for the empty class the complexity is `⊥`. -/
theorem empiricalRademacherComplexity_inner_le (w : T → H) (hw : ∀ t, ‖w t‖ ≤ B) (φ : Z → H)
    (z : Fin n → Z) :
    empiricalRademacherComplexity (fun t u ↦ ⟪w t, φ u⟫) z ≤
      ((B / n * √(∑ i, ‖φ (z i)‖ ^ 2) : ℝ) : EReal) := by
  cases isEmpty_or_nonempty T with
  | inl _ => simp
  | inr _ =>
    have hB : 0 ≤ B := (norm_nonneg _).trans (hw (Classical.arbitrary T))
    have hsup (σ : Fin n → Bool) :
        ⨆ t, (((n : ℝ)⁻¹ * ∑ i, labelSign (σ i) * ⟪w t, φ (z i)⟫ : ℝ) : EReal) ≤
          (((n : ℝ)⁻¹ * (B * ‖∑ i, labelSign (σ i) • φ (z i)‖) : ℝ) : EReal) :=
      iSup_le fun t ↦ EReal.coe_le_coe_iff.2 <| by
        have hsum : ∑ i, labelSign (σ i) * ⟪w t, φ (z i)⟫ =
            ⟪w t, ∑ i, labelSign (σ i) • φ (z i)⟫ := by
          rw [inner_sum]
          exact Finset.sum_congr rfl fun i _ ↦ (real_inner_smul_right _ _ _).symm
        rw [hsum]
        gcongr
        exact (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hw t) (norm_nonneg _))
    rw [empiricalRademacherComplexity_def]
    refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun σ _ ↦ hsup σ)
      (EReal.coe_nonneg.2 (by positivity))).trans ?_
    rw [← EReal.coe_finsetSum, ← EReal.coe_mul, EReal.coe_le_coe_iff]
    calc ((2 : ℝ) ^ n)⁻¹ * ∑ σ : Fin n → Bool, (n : ℝ)⁻¹ * (B * ‖∑ i, labelSign (σ i) • φ (z i)‖)
        = B / n * 𝔼 σ : Fin n → Bool, ‖∑ i, labelSign (σ i) • φ (z i)‖ := by
          rw [Fintype.expect_eq_sum_div_card, ← Finset.mul_sum, ← Finset.mul_sum]
          simp
          ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (expect_norm_sum_labelSign_smul_le _) (by positivity)

/-- A linear class with weights of norm at most `B` has empirical Rademacher complexity at most
`B r / √n` on a sample of size `n` whose features have norm at most `r`. For `n = 0` the bound
is `0`. -/
theorem empiricalRademacherComplexity_inner_le_of_norm_le (w : T → H) (hw : ∀ t, ‖w t‖ ≤ B)
    (φ : Z → H) (z : Fin n → Z) {r : ℝ} (hφ : ∀ i, ‖φ (z i)‖ ≤ r) :
    empiricalRademacherComplexity (fun t u ↦ ⟪w t, φ u⟫) z ≤ ((B * r / √n : ℝ) : EReal) := by
  cases isEmpty_or_nonempty T with
  | inl _ => simp
  | inr _ =>
    have hB : 0 ≤ B := (norm_nonneg _).trans (hw (Classical.arbitrary T))
    rcases n with _ | n
    · simp
    have hr : 0 ≤ r := (norm_nonneg _).trans (hφ 0)
    refine (empiricalRademacherComplexity_inner_le w hw φ z).trans (EReal.coe_le_coe_iff.2 ?_)
    have hn : (0 : ℝ) < (n + 1 : ℕ) := by positivity
    calc B / (n + 1 : ℕ) * √(∑ i, ‖φ (z i)‖ ^ 2)
        ≤ B / (n + 1 : ℕ) * √((n + 1 : ℕ) * r ^ 2) := by
          gcongr
          calc ∑ i, ‖φ (z i)‖ ^ 2 ≤ ∑ _i : Fin (n + 1), r ^ 2 :=
                Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hφ i) 2
            _ = (n + 1 : ℕ) * r ^ 2 := by simp
      _ = B * r / √(n + 1 : ℕ) := by
          rw [Real.sqrt_mul hn.le, Real.sqrt_sq hr]
          nth_rewrite 1 [← Real.mul_self_sqrt hn.le]
          field_simp

end Linear

end TauCeti
