/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Statistics.Learning.SupportVectorMachine.Basic

import TauCeti.Data.Fintype.Card.FilterOrder

/-!
# The Jaakkola–Haussler leave-one-out inequality

Let `H` be a real reproducing-kernel Hilbert space of functions on `X`, with scalar kernel
`K(x, y) = RKHS.kernel H x y 1`, and let `S : ι → X × Bool` be a finite labelled sample with
points `xᵢ = (S i).1` and labels `yᵢ = labelSign (S i).2`. The objective with a fixed weight `C`
per sample point is
`cObjective H C S h = ‖h‖² / 2 + C ∑ᵢ max(0, 1 - yᵢ h(xᵢ))`;
for `λ ≠ 0` and `C = (2λn)⁻¹` it is `svmObjective H λ S` divided by `2λ`. Deleting the point
`t` from the sample and minimizing the objective with the *same* weight `C` on the remaining
points gives the leave-one-out machine `h'`. The Jaakkola–Haussler inequality bounds its margin
at the deleted point from below by a quantity read off any maximizer `α` of the dual objective
of the whole sample on the box `[0, C]ⁿ`:
`y_t ∑_{i ≠ t} αᵢ yᵢ K(x_t, xᵢ) ≤ y_t h'(x_t)`.
Consequently the number of points that their leave-one-out machine misclassifies is at most a
count computed from one dual maximizer, without retraining.

## Main definitions

* `TauCeti.cObjective H C S`: the objective with weight `C` per sample point.

## Main results

* `TauCeti.cObjective_eq_svmObjective_div`: for `λ ≠ 0`, the objective with weight
  `(2λn)⁻¹` per point is `svmObjective H λ S / (2λ)`.
* `TauCeti.isMinOn_cObjective_iff`: at a maximizer `α` of the dual objective on the box
  `[0, C]ⁿ`, the objective with weight `C` per point has the kernel expansion `h_α` as its unique
  minimizer.
* `TauCeti.kernelDual_eq_kernelDual_subtype_ne`: the dual objective of the sample, in terms of
  the dual objective of the sample without the point `t` and the coordinate `α_t`.
* `TauCeti.labelSign_mul_sum_le_loo`: the Jaakkola–Haussler inequality, for every maximizer of
  the dual objective; `TauCeti.labelSign_mul_sum_le_loo_fin` restates it for samples indexed by
  `Fin (m + 1)`, the point `t` deleted through `Fin.succAbove`.
* `TauCeti.card_filter_loo_nonpos_le`: the number of sample points that their leave-one-out
  machine misclassifies (ties counted as errors) is at most the number of `t` with
  `y_t ∑_{i ≠ t} αᵢ yᵢ K(x_t, xᵢ) ≤ 0`.

## References

* T. S. Jaakkola and D. Haussler, *Probabilistic kernel regression models*, Proceedings of the
  Seventh International Workshop on Artificial Intelligence and Statistics (1999), Lemma 1,
  eq. (5), p. 3, and its proof in App. A, eq. (30), pp. 6–7. They state the count bound for a
  family of kernel classifiers containing the machine without offset in the normalization
  `C = 1`, under assumptions making the dual maximizer unique; the inequality here holds for
  every maximizer and every weight `C`.
-/

public section

open Finset Set

namespace TauCeti

variable {X H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [Fintype ι]

section Objective

variable [RKHS ℝ H X ℝ]

variable (H) in
/-- The objective `‖h‖² / 2 + C ∑ᵢ max(0, 1 - yᵢ h(xᵢ))` of the support vector machine without
offset, with a fixed weight `C` per sample point. -/
noncomputable def cObjective (C : ℝ) (S : ι → X × Bool) (h : H) : ℝ :=
  ‖h‖ ^ 2 / 2 + C * ∑ i, max 0 (1 - labelSign (S i).2 * h (S i).1)

/-- Unfolding the objective with a fixed weight per sample point. -/
theorem cObjective_def (C : ℝ) (S : ι → X × Bool) (h : H) :
    cObjective H C S h = ‖h‖ ^ 2 / 2 + C * ∑ i, max 0 (1 - labelSign (S i).2 * h (S i).1) :=
  (rfl)

/-- The objective with a fixed weight per sample point does not depend on how the sample is
indexed. -/
@[simp]
theorem cObjective_comp_equiv {κ : Type*} [Fintype κ] (C : ℝ) (S : ι → X × Bool) (e : κ ≃ ι) :
    cObjective H C (S ∘ e) = cObjective H C S := by
  ext h
  simp only [cObjective_def, Function.comp_apply]
  rw [e.sum_comp fun i ↦ max 0 (1 - labelSign (S i).2 * h (S i).1)]

/-- For `λ ≠ 0`, the objective with weight `(2λn)⁻¹` per sample point is the objective of the
support vector machine divided by `2λ`. -/
theorem cObjective_eq_svmObjective_div {lam : ℝ} (hlam : lam ≠ 0) (S : ι → X × Bool) (h : H) :
    cObjective H (2 * lam * Fintype.card ι)⁻¹ S h = svmObjective H lam S h / (2 * lam) := by
  rw [cObjective_def, svmObjective_def]
  by_cases hn : (Fintype.card ι : ℝ) = 0
  · simp only [hn, mul_zero, inv_zero, zero_mul, add_zero, div_zero, zero_add]
    field_simp
  · field_simp
    ring

end Objective

variable [CompleteSpace H] [RKHS ℝ H X ℝ]

/-- At a maximizer `α` of the dual objective on the box `[0, C]ⁿ`, the objective with weight `C`
per sample point has the kernel expansion `h_α = ∑ⱼ αⱼ yⱼ K(·, xⱼ)` as its unique minimizer. -/
theorem isMinOn_cObjective_iff {C : ℝ} (S : ι → X × Bool) {α : ι → ℝ}
    (hα : α ∈ Icc 0 fun _ ↦ C) (hmax : IsMaxOn (kernelDual H S) (Icc 0 fun _ ↦ C) α) {h : H} :
    IsMinOn (cObjective H C S) univ h ↔ h = kernelExpansion H S α := by
  -- In the degenerate cases (empty sample, or `C = 0`) the objective is `‖h‖² / 2` and `α = 0`.
  have degenerate (hzero : α = 0) (hobj : cObjective H C S = fun g : H ↦ ‖g‖ ^ 2 / 2) :
      IsMinOn (cObjective H C S) univ h ↔ h = kernelExpansion H S α := by
    rw [hobj, hzero, map_zero]
    refine ⟨fun hh ↦ ?_, fun hh ↦ isMinOn_univ_iff.2 fun g ↦ ?_⟩
    · have : ‖h‖ ^ 2 / 2 ≤ ‖(0 : H)‖ ^ 2 / 2 := hh (mem_univ 0)
      rw [norm_zero] at this
      exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (by nlinarith [sq_nonneg ‖h‖]))
    · simp only [hh, norm_zero]
      nlinarith [sq_nonneg ‖g‖]
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨i⟩⟩
  · exact degenerate (Subsingleton.elim _ _) (funext fun g ↦ by simp [cObjective_def])
  rcases ((hα.1 i).trans (hα.2 i) : (0 : ℝ) ≤ C).eq_or_lt with rfl | hC
  · exact degenerate (funext fun j ↦ le_antisymm (hα.2 j) (hα.1 j))
      (funext fun g ↦ by simp [cObjective_def])
  -- Otherwise `C = (2λn)⁻¹` with `λ > 0`, and the objective is `svmObjective H λ S / (2λ)`.
  have : Nonempty ι := ⟨i⟩
  have hn : (0 : ℝ) < Fintype.card ι := by positivity
  obtain ⟨lam, hlam, rfl⟩ : ∃ lam : ℝ, 0 < lam ∧ C = (2 * lam * Fintype.card ι)⁻¹ :=
    ⟨(2 * C * Fintype.card ι)⁻¹, inv_pos.2 (mul_pos (mul_pos two_pos hC) hn), by field_simp⟩
  have hiff : IsMinOn (cObjective H (2 * lam * Fintype.card ι)⁻¹ S) univ h ↔
      IsMinOn (svmObjective H lam S) univ h := by
    simp only [isMinOn_univ_iff, cObjective_eq_svmObjective_div hlam.ne',
      div_le_div_iff_of_pos_right (by positivity : (0 : ℝ) < 2 * lam)]
  rw [hiff, isMinOn_svmObjective_iff hlam, ((isMaxOn_kernelDual_iff lam hlam S).2 α hα).2 hmax |>.1,
    kernelExpansion_def]

/-- **Deleting a sample point from the dual objective.** For a point `t` of the sample, the dual
objective at `α` is the dual objective of the sample without `t` at the restriction of `α`, plus
`α_t - α_t y_t h(x_t) - α_t² K(x_t, x_t) / 2`, where `h = ∑_{i ≠ t} αᵢ yᵢ K(·, xᵢ)` is the
kernel expansion of the restriction. -/
theorem kernelDual_eq_kernelDual_subtype_ne [DecidableEq ι] (S : ι → X × Bool) (α : ι → ℝ)
    (t : ι) :
    kernelDual H S α = kernelDual H (fun i : {i // i ≠ t} ↦ S i) (fun i ↦ α i) + α t -
      α t * (labelSign (S t).2 *
        kernelExpansion H (fun i : {i // i ≠ t} ↦ S i) (fun i ↦ α i) (S t).1) -
      α t ^ 2 * ‖RKHS.kerFun H (S t).1 1‖ ^ 2 / 2 := by
  -- Zeroing the coordinate `t` of `α` gives the restriction of `α` to the sample without `t`.
  have hexp : kernelExpansion H S (α - Pi.single t (α t)) =
      kernelExpansion H (fun i : {i // i ≠ t} ↦ S i) (fun i ↦ α i) := by
    rw [kernelExpansion_def, kernelExpansion_def, Fintype.sum_eq_add_sum_subtype_ne _ t]
    simp [fun i : {i // i ≠ t} ↦ i.property]
  have hdual : kernelDual H S (α - Pi.single t (α t)) =
      kernelDual H (fun i : {i // i ≠ t} ↦ S i) (fun i ↦ α i) := by
    rw [kernelDual_eq_sum_sub_norm_sq, kernelDual_eq_sum_sub_norm_sq, hexp,
      Fintype.sum_eq_add_sum_subtype_ne _ t]
    simp [fun i : {i // i ≠ t} ↦ i.property]
  rw [← sub_add_cancel α (Pi.single t (α t)), kernelDual_add_single, hdual, hexp]
  simp only [Pi.add_apply, Pi.sub_apply, Pi.single_eq_same, sub_add_cancel]
  ring

/-- The dual objective at the extension by `a` at `t` of a dual point `β` of the sample without
`t`. -/
private theorem kernelDual_funSplitAt_symm [DecidableEq ι] (S : ι → X × Bool) (t : ι)
    (β : {i // i ≠ t} → ℝ) (a : ℝ) :
    kernelDual H S ((Equiv.funSplitAt t ℝ).symm (a, β)) =
      kernelDual H (fun i : {i // i ≠ t} ↦ S i) β + a -
        a * (labelSign (S t).2 * kernelExpansion H (fun i : {i // i ≠ t} ↦ S i) β (S t).1) -
        a ^ 2 * ‖RKHS.kerFun H (S t).1 1‖ ^ 2 / 2 := by
  have := (Equiv.funSplitAt t ℝ).apply_symm_apply (a, β)
  rw [Equiv.funSplitAt_apply, Prod.mk.injEq] at this
  rw [kernelDual_eq_kernelDual_subtype_ne S _ t, this.1, this.2]

/-- **The Jaakkola–Haussler leave-one-out inequality.** Let `α` maximize the dual objective of
the sample on the box `[0, C]ⁿ`, and let `h'` minimize the objective with the same weight `C` per
point on the sample without its point `t`. Then
`y_t ∑_{i ≠ t} αᵢ yᵢ K(x_t, xᵢ) ≤ y_t h'(x_t)`. -/
theorem labelSign_mul_sum_le_loo [DecidableEq ι] (S : ι → X × Bool) {C : ℝ} {α : ι → ℝ}
    (hα : α ∈ Icc (0 : ι → ℝ) fun _ ↦ C) (hmax : IsMaxOn (kernelDual H S) (Icc 0 fun _ ↦ C) α)
    (t : ι) {h' : H} (hh' : IsMinOn (cObjective H C fun i : {i // i ≠ t} ↦ S i) univ h') :
    labelSign (S t).2 *
        ∑ i ∈ univ.erase t, α i * labelSign (S i).2 * RKHS.kernel H (S t).1 (S i).1 1 ≤
      labelSign (S t).2 * h' (S t).1 := by
  set S' : {i // i ≠ t} → X × Bool := fun i ↦ S i
  set α' : {i // i ≠ t} → ℝ := fun i ↦ α i
  -- The left side is the margin at `x_t` of the kernel expansion of the restriction of `α`.
  have hsum : ∑ i ∈ univ.erase t, α i * labelSign (S i).2 * RKHS.kernel H (S t).1 (S i).1 1 =
      kernelExpansion H S' α' (S t).1 := by
    rw [kernelExpansion_apply]
    exact Finset.sum_subtype _ (fun i ↦ by simp) _
  rw [hsum]
  -- Extending a dual point of the reduced sample by a value at `t` stays in the box.
  have hext_mem (β : {i // i ≠ t} → ℝ) (hβ : β ∈ Icc 0 fun _ ↦ C) (a : ℝ) (ha : a ∈ Icc 0 C) :
      (Equiv.funSplitAt t ℝ).symm (a, β) ∈ Icc (0 : ι → ℝ) fun _ ↦ C := by
    refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩ <;> simp only [Equiv.funSplitAt_symm_apply, Pi.zero_apply] <;>
      split_ifs
    exacts [ha.1, hβ.1 _, ha.2, hβ.2 _]
  have hα' : α' ∈ Icc 0 fun _ ↦ C := ⟨fun i ↦ hα.1 i, fun i ↦ hα.2 i⟩
  have hC : 0 ≤ C := (hα.1 t).trans (hα.2 t)
  have hα_eq := kernelDual_eq_kernelDual_subtype_ne (H := H) S α t
  rcases (hα.1 t).eq_or_lt with h0 | hpos
  · -- If `α_t = 0`, the restriction of `α` maximizes the reduced dual objective, so `h'` is its
    -- kernel expansion and equality holds.
    have hmax' : IsMaxOn (kernelDual H S') (Icc 0 fun _ ↦ C) α' := by
      refine isMaxOn_iff.2 fun β hβ ↦ ?_
      have : kernelDual H S ((Equiv.funSplitAt t ℝ).symm (0, β)) ≤ kernelDual H S α :=
        hmax (hext_mem β hβ 0 ⟨le_rfl, hC⟩)
      rw [kernelDual_funSplitAt_symm, hα_eq, ← h0] at this
      simpa using this
    rw [(isMinOn_cObjective_iff S' hα' hmax').1 hh']
  · -- Otherwise compare `α` with the extension by `α_t` of a maximizer `β` of the reduced dual
    -- objective, whose kernel expansion is `h'`.
    obtain ⟨β, hβ, hβmax⟩ := exists_isMaxOn_kernelDual (H := H) hC S'
    rw [(isMinOn_cObjective_iff S' hβ hβmax).1 hh']
    have h1 : kernelDual H S ((Equiv.funSplitAt t ℝ).symm (α t, β)) ≤ kernelDual H S α :=
      hmax (hext_mem β hβ (α t) ⟨hα.1 t, hα.2 t⟩)
    have h2 : kernelDual H S' α' ≤ kernelDual H S' β := hβmax hα'
    rw [kernelDual_funSplitAt_symm, hα_eq] at h1
    refine le_of_mul_le_mul_left ?_ hpos
    linarith

/-- **The Jaakkola–Haussler leave-one-out inequality** for a sample indexed by `Fin (m + 1)`, the
sample without its point `t` being indexed by `Fin m` through `Fin.succAbove t`. -/
theorem labelSign_mul_sum_le_loo_fin {m : ℕ} (S : Fin (m + 1) → X × Bool) {C : ℝ}
    {α : Fin (m + 1) → ℝ} (hα : α ∈ Icc (0 : Fin (m + 1) → ℝ) fun _ ↦ C)
    (hmax : IsMaxOn (kernelDual H S) (Icc 0 fun _ ↦ C) α) (t : Fin (m + 1)) {h' : H}
    (hh' : IsMinOn (cObjective H C fun i ↦ S (t.succAbove i)) univ h') :
    labelSign (S t).2 *
        ∑ i ∈ univ.erase t, α i * labelSign (S i).2 * RKHS.kernel H (S t).1 (S i).1 1 ≤
      labelSign (S t).2 * h' (S t).1 := by
  refine labelSign_mul_sum_le_loo S hα hmax t ?_
  have he : (fun i : {i // i ≠ t} ↦ S i) ∘ finSuccAboveEquiv t = fun i ↦ S (t.succAbove i) := by
    ext1 i
    simp [finSuccAboveEquiv_apply]
  rwa [← cObjective_comp_equiv C _ (finSuccAboveEquiv t), he]

/-- **The leave-one-out count.** If `α` maximizes the dual objective of the sample on the box
`[0, C]ⁿ` and, for each sample point `t`, `h' t` minimizes the objective with the same weight `C`
per point on the sample without `t`, then the number of points `t` that `h' t` misclassifies
(ties counted as errors, `y_t (h' t)(x_t) ≤ 0`) is at most the number of `t` with
`y_t ∑_{i ≠ t} αᵢ yᵢ K(x_t, xᵢ) ≤ 0`. -/
theorem card_filter_loo_nonpos_le [DecidableEq ι] (S : ι → X × Bool) {C : ℝ} {α : ι → ℝ}
    (hα : α ∈ Icc (0 : ι → ℝ) fun _ ↦ C) (hmax : IsMaxOn (kernelDual H S) (Icc 0 fun _ ↦ C) α)
    (h' : ι → H) (hh' : ∀ t, IsMinOn (cObjective H C fun i : {i // i ≠ t} ↦ S i) univ (h' t)) :
    #{t | labelSign (S t).2 * h' t (S t).1 ≤ 0} ≤
      #{t | labelSign (S t).2 *
        ∑ i ∈ univ.erase t, α i * labelSign (S i).2 * RKHS.kernel H (S t).1 (S i).1 1 ≤ 0} :=
  card_filter_le_card_filter_of_le (p := fun x : ℝ ↦ x ≤ 0)
    (fun t ↦ labelSign_mul_sum_le_loo S hα hmax t (hh' t))
    fun _ _ hab hb ↦ hab.trans hb

end TauCeti
