/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Statistics.Learning.SupportVectorMachine.Basic
public import Mathlib.Order.Fin.Tuple
import Mathlib.Algebra.BigOperators.Fin

/-!
# The Jaakkola–Haussler leave-one-out inequality for kernel support vector machines

Let `H` be a real reproducing-kernel Hilbert space of functions on `X`, with scalar kernel
`K(x, y) = RKHS.kernel H x y 1`, and let `S` be a labelled sample with points `xᵢ` and labels
`yᵢ = ±1`. Holding the weight `C` of each sample point fixed, the support vector machine minimizes
`cObjective H C S h = ‖h‖² / 2 + C ∑ᵢ max(0, 1 - yᵢ h(xᵢ))`. For a sample of size `n`, `λ ≠ 0`
and `C = (2λn)⁻¹` this is `svmObjective H λ S` divided by `2λ`. The fixed weight per point matters
when a point is deleted: the machine retrained on the remaining points keeps the weight `C`.

The dual of `cObjective H C S` is `kernelDual H S` on the box `[0, C]ⁿ`, for every `C`; a dual
maximizer `α` on the box determines the unique minimizer, the kernel expansion `h_α`. Deleting the
point `t` of a sample of size `m + 1` splits the dual objective into the dual objective of the
reduced sample plus a concave quadratic in `α_t`. Comparing two dual maximizers through this
splitting gives the inequality of Jaakkola and Haussler: for every maximizer `α` of the dual on
the box, the machine `h'` trained without `t`, with the same weight per point, satisfies
`y_t ∑_{i ≠ t} αᵢ yᵢ K(x_t, xᵢ) ≤ y_t h'(x_t)`. So the number of points misclassified by the
machine trained without them is at most a count read off a single dual maximizer.

## Main results

* `TauCeti.kernelDual_insertNth`: the dual objective of a sample of size `m + 1`, split at the
  point `t` into the dual objective of the sample without `t` and a quadratic in `α_t`.
* `TauCeti.labelSign_mul_sum_le_loo`: the Jaakkola–Haussler leave-one-out inequality.
* `TauCeti.card_filter_loo_nonpos_le`: the number of points misclassified, ties counted as errors,
  by the machine trained without them is at most the number of `t` with
  `y_t ∑_{i ≠ t} αᵢ yᵢ K(x_t, xᵢ) ≤ 0`.

## References

* T. S. Jaakkola and D. Haussler, *Probabilistic kernel regression models*, Proceedings of the
  Seventh International Workshop on Artificial Intelligence and Statistics (1999), Lemma 1,
  eq. (5), p. 3, and App. A, eq. (30), pp. 6–7. They state the count bound for the classifiers of
  their Def. 1, whose dual maximizer is unique; the inequality here holds for every maximizer and
  every weight `C`.
-/

public section

open Finset Set

namespace TauCeti

variable {X H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

variable [CompleteSpace H] [RKHS ℝ H X ℝ]

section LeaveOneOut

variable {m : ℕ}

/-- The kernel expansion of a dual point of a sample of size `m + 1`, split at the point `t`: the
term of `t` plus the kernel expansion of the sample without `t`. -/
theorem kernelExpansion_insertNth (S : Fin (m + 1) → X × Bool) (t : Fin (m + 1)) (a : ℝ)
    (β : Fin m → ℝ) :
    kernelExpansion H S (t.insertNth a β) = (a * labelSign (S t).2) • RKHS.kerFun H (S t).1 1 +
      kernelExpansion H (fun i ↦ S (t.succAbove i)) β := by
  rw [kernelExpansion_def, kernelExpansion_def, Fin.sum_univ_succAbove _ t]
  simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]

/-- **Deleting a point from the dual.** The dual objective of a sample of size `m + 1` at the
dual point `(β, a)`, with `a` the coordinate of the point `t`, is the dual objective of the sample
without `t` at `β`, plus `a - a y_t h_β(x_t) - a² K(x_t, x_t) / 2`, where `h_β` is the kernel
expansion of `β` on the sample without `t`. -/
theorem kernelDual_insertNth (S : Fin (m + 1) → X × Bool) (t : Fin (m + 1)) (a : ℝ)
    (β : Fin m → ℝ) :
    kernelDual H S (t.insertNth a β) = kernelDual H (fun i ↦ S (t.succAbove i)) β + a -
      a * (labelSign (S t).2 * kernelExpansion H (fun i ↦ S (t.succAbove i)) β (S t).1) -
        a ^ 2 * ‖RKHS.kerFun H (S t).1 1‖ ^ 2 / 2 := by
  rw [kernelDual_eq_sum_sub_norm_sq, kernelDual_eq_sum_sub_norm_sq, kernelExpansion_insertNth,
    Fin.sum_univ_succAbove _ t, norm_add_sq_real, real_inner_smul_left, RKHS.kerFun_inner,
    norm_smul]
  simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, Real.inner_apply,
    Real.norm_eq_abs, abs_mul, abs_labelSign, mul_one, mul_pow, sq_abs]
  ring

/-- **The Jaakkola–Haussler leave-one-out inequality.** Let `α` maximize the dual objective of a
sample `S` of size `m + 1` on the box `[0, C]^(m+1)`, and let `h'` minimize the objective with
weight `C` per point on the sample without its point `t`. Then
`y_t ∑_{i ≠ t} αᵢ yᵢ K(x_t, xᵢ) ≤ y_t h'(x_t)`. -/
theorem labelSign_mul_sum_le_loo (S : Fin (m + 1) → X × Bool) {C : ℝ}
    {α : Fin (m + 1) → ℝ} (hα : α ∈ Icc (0 : Fin (m + 1) → ℝ) fun _ ↦ C)
    (hmax : IsMaxOn (kernelDual H S) (Icc 0 fun _ ↦ C) α) (t : Fin (m + 1)) (h' : H)
    (hh' : IsMinOn (cObjective H C fun i ↦ S (t.succAbove i)) univ h') :
    labelSign (S t).2 *
        ∑ i ∈ univ.erase t, α i * labelSign (S i).2 * RKHS.kernel H (S t).1 (S i).1 1 ≤
      labelSign (S t).2 * h' (S t).1 := by
  -- The sum over `i ≠ t` is the value at `x_t` of the kernel expansion of `α` restricted to the
  -- sample without `t`.
  have hsum : ∑ i ∈ univ.erase t, α i * labelSign (S i).2 * RKHS.kernel H (S t).1 (S i).1 1 =
      kernelExpansion H (fun i ↦ S (t.succAbove i)) (t.removeNth α) (S t).1 := by
    simp only [kernelExpansion_apply, Fin.removeNth_apply]
    exact add_left_cancel <| (add_sum_erase univ
      (fun i ↦ α i * labelSign (S i).2 * RKHS.kernel H (S t).1 (S i).1 1) (mem_univ t)).trans
      (Fin.sum_univ_succAbove _ t)
  rw [hsum]
  have hαt : α t ∈ Icc 0 C := ⟨hα.1 t, hα.2 t⟩
  have hα' : t.removeNth α ∈ Icc 0 fun _ ↦ C :=
    (Fin.insertNth_mem_Icc.1 ((t.insertNth_self_removeNth α).symm ▸ hα)).2
  -- `J(α) = J₋(α₋) + q(α_t, α₋)`, with `J₋` the dual objective of the sample without `t`.
  have hJ := kernelDual_insertNth (H := H) S t (α t) (t.removeNth α)
  rw [Fin.insertNth_self_removeNth] at hJ
  obtain ⟨β, hβ, hβmax⟩ := exists_isMaxOn_kernelDual (H := H) (hαt.1.trans hαt.2)
    fun i ↦ S (t.succAbove i)
  rcases hαt.1.eq_or_lt with h0 | hpos
  · -- If `α_t = 0`, then `α₋` maximizes `J₋`, so `h'` is its kernel expansion.
    have hmax' : IsMaxOn (kernelDual H fun i ↦ S (t.succAbove i)) (Icc 0 fun _ ↦ C)
        (t.removeNth α) := isMaxOn_iff.2 fun γ hγ ↦ by
      have hmem : t.insertNth (0 : ℝ) γ ∈ Icc (0 : Fin (m + 1) → ℝ) fun _ ↦ C :=
        Fin.insertNth_mem_Icc.2 ⟨⟨le_rfl, hαt.1.trans hαt.2⟩, hγ⟩
      have := isMaxOn_iff.1 hmax _ hmem
      rw [kernelDual_insertNth, hJ, ← h0] at this
      simpa using this
    rw [(isMinOn_cObjective_iff _ hα' hmax').1 hh']
  · -- If `α_t > 0`, compare `α` with `(β, α_t)` and `α₋` with the maximizer `β` of `J₋`.
    rw [(isMinOn_cObjective_iff _ hβ hβmax).1 hh']
    have h1 := isMaxOn_iff.1 hmax (t.insertNth (α t) β) (Fin.insertNth_mem_Icc.2 ⟨hαt, hβ⟩)
    have h2 := isMaxOn_iff.1 hβmax _ hα'
    rw [kernelDual_insertNth, hJ] at h1
    exact le_of_mul_le_mul_left (by linarith) hpos

/-- **The leave-one-out count.** Let `α` maximize the dual objective of a sample `S` of size
`m + 1` on the box `[0, C]^(m+1)`, and for each `t` let `h' t` minimize the objective with weight
`C` per point on the sample without `t`. The number of points `t` misclassified by `h' t`, ties
counted as errors, is at most the number of `t` with `y_t ∑_{i ≠ t} αᵢ yᵢ K(x_t, xᵢ) ≤ 0`. -/
theorem card_filter_loo_nonpos_le (S : Fin (m + 1) → X × Bool) {C : ℝ}
    {α : Fin (m + 1) → ℝ} (hα : α ∈ Icc (0 : Fin (m + 1) → ℝ) fun _ ↦ C)
    (hmax : IsMaxOn (kernelDual H S) (Icc 0 fun _ ↦ C) α) (h' : Fin (m + 1) → H)
    (hh' : ∀ t, IsMinOn (cObjective H C fun i ↦ S (t.succAbove i)) univ (h' t)) :
    #{t | labelSign (S t).2 * h' t (S t).1 ≤ 0} ≤
      #{t | labelSign (S t).2 *
        ∑ i ∈ univ.erase t, α i * labelSign (S i).2 * RKHS.kernel H (S t).1 (S i).1 1 ≤ 0} :=
  card_le_card fun t ht ↦ by
    rw [mem_filter] at ht ⊢
    exact ⟨ht.1, (labelSign_mul_sum_le_loo S hα hmax t (h' t) (hh' t)).trans ht.2⟩

end LeaveOneOut

end TauCeti
