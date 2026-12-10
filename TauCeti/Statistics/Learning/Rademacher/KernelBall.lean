/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Reproducing
public import TauCeti.Statistics.Learning.Rademacher.Basic
import TauCeti.Analysis.Normed.Module.RademacherSum.Basic

/-!
# Rademacher complexity of linear classes and of kernel balls

A class of functions `u ↦ ⟪w t, φ u⟫` on a real inner product space, with weights `w t` of norm
at most `B` and a feature map `φ`, has empirical Rademacher complexity at most
`(B / n) √(∑ i, ‖φ (z i)‖ ^ 2)` on a sample `z` of size `n`, and at most `B r / √n` when the
features of the sample have norm at most `r`. By the reproducing property, the ball of radius
`B` of a reproducing kernel Hilbert space of real functions is such a class, with feature map
`x ↦ K(·, x)`, so its complexity is at most `(B / n) √(∑ i, ‖K(x i, x i)‖)`.

## Main results

* `TauCeti.expect_norm_sum_labelSign_smul_le`: in a real inner product space the average over
  the sign vectors `σ : ι → Bool` of `‖∑ i, σ_i y i‖` is at most `√(∑ i, ‖y i‖ ^ 2)`.
* `TauCeti.empiricalRademacherComplexity_inner_le`,
  `TauCeti.empiricalRademacherComplexity_inner_le_of_norm_le`: the two bounds for a linear class.
* `TauCeti.empiricalRademacherComplexity_closedBall_le`: the two bounds for the ball of radius
  `B` of a reproducing kernel Hilbert space.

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

/-! ### Kernel balls -/

open Metric in
/-- **Rademacher complexity of a kernel ball.** The ball of radius `B` of a reproducing kernel
Hilbert space `H` of real functions on `X`, with kernel `K`, has empirical Rademacher complexity
at most `(B / n) √(∑ i, ‖K(x i, x i)‖)` on a sample `x` of size `n`, and at most `B r / √n` when
`‖K(x i, x i)‖ ≤ r ^ 2` on the sample with `r ≥ 0`. For `B < 0` the ball is empty and the
complexity is `⊥`. -/
theorem empiricalRademacherComplexity_closedBall_le {X H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H X ℝ] {n : ℕ} (B : ℝ) (x : Fin n → X) :
    empiricalRademacherComplexity (fun (h : closedBall (0 : H) B) (w : X) ↦ (h : H) w) x ≤
        ((B / n * √(∑ i, ‖RKHS.kernel H (x i) (x i)‖) : ℝ) : EReal) ∧
      ∀ r : ℝ, 0 ≤ r → (∀ i, ‖RKHS.kernel H (x i) (x i)‖ ≤ r ^ 2) →
        empiricalRademacherComplexity (fun (h : closedBall (0 : H) B) (w : X) ↦ (h : H) w)
          x ≤ ((B * r / √n : ℝ) : EReal) := by
  rcases lt_or_ge B 0 with hB | hB
  · have : IsEmpty (closedBall (0 : H) B) := Set.isEmpty_coe_sort.2 (closedBall_eq_empty.2 hB)
    simp
  have hclass : (fun (h : closedBall (0 : H) B) (w : X) ↦ (h : H) w) =
      fun (h : closedBall (0 : H) B) (w : X) ↦ ⟪(h : H), RKHS.kerFun H w 1⟫ := by
    funext h w
    simp [RKHS.inner_kerFun]
  have hw (h : closedBall (0 : H) B) : ‖(h : H)‖ ≤ B := mem_closedBall_zero_iff.1 h.property
  have hker (u : X) : ‖RKHS.kerFun H u (1 : ℝ)‖ ≤ √‖RKHS.kernel H u u‖ := by
    rw [← RKHS.norm_kerFun_eq_sqrt_norm_kernel]
    exact ((RKHS.kerFun H u).le_opNorm 1).trans_eq (by rw [norm_one, mul_one])
  rw [hclass]
  refine ⟨(empiricalRademacherComplexity_inner_le _ hw _ x).trans
    (EReal.coe_le_coe_iff.2 ?_), fun r hr hK ↦
      empiricalRademacherComplexity_inner_le_of_norm_le _ hw _ x fun i ↦ (hker (x i)).trans
        (Real.sqrt_le_iff.2 ⟨hr, hK i⟩)⟩
  gcongr with i
  exact (pow_le_pow_left₀ (norm_nonneg _) (hker (x i)) 2).trans_eq (Real.sq_sqrt (norm_nonneg _))

end TauCeti
