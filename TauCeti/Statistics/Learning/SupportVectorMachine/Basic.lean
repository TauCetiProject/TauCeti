/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Reproducing
public import TauCeti.Statistics.Learning.Risk.Basic
import TauCeti.Algebra.Order.Field.Basic

/-!
# Kernel support vector machines and their box-constrained dual

Let `H` be a real reproducing-kernel Hilbert space of functions on `X`, with scalar kernel
`K(x, y) = RKHS.kernel H x y 1`, and let `S : ι → X × Bool` be a finite labelled sample of size
`n`, with points `xᵢ = (S i).1` and labels `yᵢ = labelSign (S i).2 = ±1`. The kernel support
vector machine without offset minimizes
`svmObjective H λ S h = n⁻¹ ∑ᵢ max(0, 1 - yᵢ h(xᵢ)) + λ ‖h‖²`
over `h : H`. Its dual objective is
`kernelDual H S α = ∑ᵢ αᵢ - (1/2) ∑ᵢⱼ αᵢ αⱼ yᵢ yⱼ K(xᵢ, xⱼ)`, maximized over the box
`0 ≤ αᵢ ≤ C = (2λn)⁻¹`.

## Main definitions

* `TauCeti.svmObjective H λ S`: the regularized average hinge loss.
* `TauCeti.svm H λ S`: a minimizer of `svmObjective H λ S` when one exists, chosen by
  `Classical.epsilon` and arbitrary otherwise; for `λ > 0` it is the unique minimizer.
* `TauCeti.kernelDual H S`: the dual objective.
* `TauCeti.kernelExpansion H S`: the linear map sending a dual point `α` to its kernel expansion
  `h_α = ∑ⱼ αⱼ yⱼ K(·, xⱼ)`.

## Main results

* `TauCeti.svmObjective_sub_two_mul_kernelDual`: the duality identity; for `h : H` and
  `α : ι → ℝ`, with `h_α = ∑ⱼ αⱼ yⱼ K(·, xⱼ)`, margins `mᵢ = yᵢ h(xᵢ)` and slacks
  `ξᵢ = max(0, 1 - mᵢ)`, `svmObjective H λ S h - 2λ kernelDual H S α` is
  `λ ‖h - h_α‖² + ∑ᵢ (2λ αᵢ (mᵢ - 1 + ξᵢ) + (n⁻¹ - 2λ αᵢ) ξᵢ)`.
* `TauCeti.two_mul_kernelDual_le_svmObjective`: weak duality on the box, for `λ ≥ 0`.
* `TauCeti.exists_isMaxOn_kernelDual`: for `C ≥ 0` the dual has a maximizer on the box `[0, C]ⁿ`.
* `TauCeti.isMaxOn_kernelDual_iff_of_mem_Icc`: a point of the box `[0, C]ⁿ` maximizes the dual
  exactly when the margins of `h_α` satisfy the complementary slackness conditions.
* `TauCeti.isMaxOn_kernelDual_iff`: for `λ > 0` the dual has a maximizer on the box; a box
  point is a maximizer exactly when the margins of `h_α` satisfy the complementary slackness
  conditions; for every maximizer, `svm H λ S = h_α` and the least value of the objective is
  `2λ` times the largest dual value.
* `TauCeti.isMinOn_svmObjective_iff`: for `λ > 0`, `svm H λ S` is the unique minimizer.
* `TauCeti.svm_eq_kernelExpansion_of_margin`: for `λ > 0`, a box point satisfying the
  complementary slackness conditions certifies `svm H λ S = h_α` and the least objective value.
* `TauCeti.isMaxOn_kernelDual_iff_eq_of_margin_lt_one`: for `λ > 0`, if every margin of the
  machine is less than `1`, the upper corner of the box is the only dual maximizer.
* `TauCeti.svm_of_isEmpty`: for the empty sample and `λ > 0` the machine is `0`.
* `TauCeti.svm_const`: on a nonempty sample of copies of one labelled point, the machine is that
  of the single point.

The proof is self-contained: the identity above gives weak duality and identifies `h_α` as the
unique minimizer at a dual point satisfying the complementary slackness conditions, and the
exact second-order expansion of the concave quadratic `kernelDual H S` characterizes its
maximizers on the box by these conditions.

## References

* S. Shalev-Shwartz and S. Ben-David, *Understanding Machine Learning*, Cambridge University
  Press, 2014, (15.6), p. 207, for the objective.
* M. Mohri, A. Rostamizadeh and A. Talwalkar, *Foundations of Machine Learning*, 2nd ed.,
  MIT Press, 2018, (5.26)–(5.30), p. 90, and (5.33), p. 91, for the dual.
* T. S. Jaakkola and D. Haussler, *Probabilistic kernel regression models*, Proceedings of the
  Seventh International Workshop on Artificial Intelligence and Statistics (1999), Def. 1, p. 2,
  for the dual without offset.
-/

public section

open Finset Set

namespace TauCeti

variable {X H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [Fintype ι]

section Objective

variable [RKHS ℝ H X ℝ]

variable (H) in
/-- The objective of the kernel support vector machine without offset:
`n⁻¹ ∑ᵢ max(0, 1 - yᵢ h(xᵢ)) + λ ‖h‖²` on the sample `S` of size `n` (the average is `0` for
the empty sample). -/
noncomputable def svmObjective (lam : ℝ) (S : ι → X × Bool) (h : H) : ℝ :=
  (∑ i, max 0 (1 - labelSign (S i).2 * h (S i).1)) / Fintype.card ι + lam * ‖h‖ ^ 2

/-- Unfolding the objective of the support vector machine. -/
theorem svmObjective_def (lam : ℝ) (S : ι → X × Bool) (h : H) :
    svmObjective H lam S h =
      (∑ i, max 0 (1 - labelSign (S i).2 * h (S i).1)) / Fintype.card ι + lam * ‖h‖ ^ 2 :=
  (rfl)

variable (H) in
/-- The kernel support vector machine without offset: a minimizer of `svmObjective` when one exists
(chosen by `Classical.epsilon`, arbitrary otherwise). For `lam > 0` it is the unique minimizer
(`isMinOn_svmObjective_iff`). -/
noncomputable def svm (lam : ℝ) (S : ι → X × Bool) : H :=
  Classical.epsilon fun h : H ↦ IsMinOn (svmObjective H lam S) univ h

/-- Unfolding the support vector machine. -/
theorem svm_def (lam : ℝ) (S : ι → X × Bool) :
    svm H lam S = Classical.epsilon fun h : H ↦ IsMinOn (svmObjective H lam S) univ h :=
  (rfl)

/-- For the empty sample the objective is `λ ‖h‖²`. -/
@[simp] theorem svmObjective_of_isEmpty [IsEmpty ι] (lam : ℝ) (S : ι → X × Bool) (h : H) :
    svmObjective H lam S h = lam * ‖h‖ ^ 2 := by
  simp [svmObjective_def]

/-- For the empty sample and `λ > 0` the machine is `0`. -/
@[simp] theorem svm_of_isEmpty [IsEmpty ι] {lam : ℝ} (hlam : 0 < lam) (S : ι → X × Bool) :
    svm H lam S = 0 := by
  have h0 : IsMinOn (svmObjective H lam S) univ 0 := isMinOn_univ_iff.2 fun h ↦ by
    rw [svmObjective_of_isEmpty, svmObjective_of_isEmpty, norm_zero, zero_pow two_ne_zero,
      mul_zero]
    positivity
  have h := isMinOn_univ_iff.1
    (svm_def (H := H) lam S ▸ Classical.epsilon_spec ⟨0, h0⟩ : IsMinOn _ univ (svm H lam S)) 0
  rw [svmObjective_of_isEmpty, svmObjective_of_isEmpty, norm_zero] at h
  exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (by nlinarith [sq_nonneg ‖svm H lam S‖]))

/-- On a nonempty sample of copies of one labelled point `p`, the objective is the objective on
the single point `p`. -/
theorem svmObjective_const [Nonempty ι] (lam : ℝ) (p : X × Bool) :
    svmObjective H lam (fun _ : ι ↦ p) = svmObjective H lam fun _ : Fin 1 ↦ p := by
  ext h
  simp [svmObjective_def, Fintype.card_ne_zero]

/-- On a nonempty sample of copies of one labelled point `p`, the machine is the machine of the
single point `p`. -/
theorem svm_const [Nonempty ι] (lam : ℝ) (p : X × Bool) :
    svm H lam (fun _ : ι ↦ p) = svm H lam fun _ : Fin 1 ↦ p := by
  rw [svm_def, svm_def, svmObjective_const]

end Objective

variable [CompleteSpace H] [RKHS ℝ H X ℝ]

variable (H) in
/-- The dual objective `∑ᵢ αᵢ - (1/2) ∑ᵢⱼ αᵢ αⱼ yᵢ yⱼ K(xᵢ, xⱼ)` of the support vector machine
on the sample `S`. -/
noncomputable def kernelDual (S : ι → X × Bool) (α : ι → ℝ) : ℝ :=
  ∑ i, α i - (∑ i, ∑ j, α i * α j * labelSign (S i).2 * labelSign (S j).2 *
    RKHS.kernel H (S i).1 (S j).1 1) / 2

/-- Unfolding the dual objective. -/
theorem kernelDual_def (S : ι → X × Bool) (α : ι → ℝ) :
    kernelDual H S α = ∑ i, α i - (∑ i, ∑ j, α i * α j * labelSign (S i).2 *
      labelSign (S j).2 * RKHS.kernel H (S i).1 (S j).1 1) / 2 := (rfl)

variable (H) in
/-- The kernel expansion `h_α = ∑ⱼ αⱼ yⱼ K(·, xⱼ)` of a dual point `α`, as a linear map in `α`. -/
noncomputable def kernelExpansion (S : ι → X × Bool) : (ι → ℝ) →ₗ[ℝ] H :=
  Fintype.linearCombination ℝ fun j ↦ labelSign (S j).2 • RKHS.kerFun H (S j).1 1

/-- Unfolding the kernel expansion. -/
theorem kernelExpansion_def (S : ι → X × Bool) (α : ι → ℝ) :
    kernelExpansion H S α = ∑ j, (α j * labelSign (S j).2) • RKHS.kerFun H (S j).1 1 := by
  simp only [kernelExpansion, Fintype.linearCombination_apply, smul_smul]

/-- The inner product with a kernel expansion is the weighted sum of the values at the sample
points. -/
@[simp]
theorem inner_kernelExpansion (S : ι → X × Bool) (α : ι → ℝ) (h : H) :
    inner ℝ h (kernelExpansion H S α) = ∑ j, α j * (labelSign (S j).2 * h (S j).1) := by
  simp only [kernelExpansion_def, inner_sum, real_inner_smul_right, RKHS.inner_kerFun,
    Real.inner_apply, mul_one]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- The value of a kernel expansion at a point. -/
@[simp]
theorem kernelExpansion_apply (S : ι → X × Bool) (α : ι → ℝ) (x : X) :
    kernelExpansion H S α x = ∑ j, α j * labelSign (S j).2 * RKHS.kernel H x (S j).1 1 := by
  rw [← RKHS.eval_apply, kernelExpansion_def, map_sum]
  simp only [map_smul, RKHS.eval_apply, RKHS.kerFun_apply, smul_eq_mul]

/-- The dual objective in terms of the kernel expansion: `∑ᵢ αᵢ - ‖h_α‖² / 2`. -/
theorem kernelDual_eq_sum_sub_norm_sq (S : ι → X × Bool) (α : ι → ℝ) :
    kernelDual H S α = ∑ i, α i - ‖kernelExpansion H S α‖ ^ 2 / 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_kernelExpansion, kernelDual_def]
  congr 2
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [kernelExpansion_apply, Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- **The duality identity.** For `h : H` and `α : ι → ℝ`, with the kernel expansion
`h_α = kernelExpansion H S α`, margins `mᵢ = yᵢ h(xᵢ)` and slacks `ξᵢ = max(0, 1 - mᵢ)`, the
gap between the objective and `2λ` times the dual objective is
`λ ‖h - h_α‖² + ∑ᵢ (2λ αᵢ (mᵢ - 1 + ξᵢ) + (n⁻¹ - 2λ αᵢ) ξᵢ)`. -/
theorem svmObjective_sub_two_mul_kernelDual (lam : ℝ) (S : ι → X × Bool) (h : H)
    (α : ι → ℝ) :
    svmObjective H lam S h - 2 * lam * kernelDual H S α =
      lam * ‖h - kernelExpansion H S α‖ ^ 2 +
        ∑ i, (2 * lam * α i * (labelSign (S i).2 * h (S i).1 - 1 +
            max 0 (1 - labelSign (S i).2 * h (S i).1)) +
          ((Fintype.card ι : ℝ)⁻¹ - 2 * lam * α i) *
            max 0 (1 - labelSign (S i).2 * h (S i).1)) := by
  have hs : ∑ i, (2 * lam * α i * (labelSign (S i).2 * h (S i).1 - 1 +
        max 0 (1 - labelSign (S i).2 * h (S i).1)) +
      ((Fintype.card ι : ℝ)⁻¹ - 2 * lam * α i) * max 0 (1 - labelSign (S i).2 * h (S i).1)) =
      2 * lam * ∑ i, α i * (labelSign (S i).2 * h (S i).1) - 2 * lam * ∑ i, α i +
        (Fintype.card ι : ℝ)⁻¹ * ∑ i, max 0 (1 - labelSign (S i).2 * h (S i).1) := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hs, norm_sub_sq_real, inner_kernelExpansion,
    kernelDual_eq_sum_sub_norm_sq, svmObjective_def, div_eq_inv_mul]
  ring

variable {lam : ℝ}

omit [CompleteSpace H] in
/-- On the box, the terms of the duality identity beyond `λ ‖h - h_α‖²` are nonnegative. -/
private theorem sum_gap_nonneg (S : ι → X × Bool) (h : H) {α : ι → ℝ}
    (hα : α ∈ Icc 0 fun _ ↦ (2 * lam * Fintype.card ι)⁻¹) :
    0 ≤ ∑ i, (2 * lam * α i * (labelSign (S i).2 * h (S i).1 - 1 +
            max 0 (1 - labelSign (S i).2 * h (S i).1)) +
          ((Fintype.card ι : ℝ)⁻¹ - 2 * lam * α i) *
            max 0 (1 - labelSign (S i).2 * h (S i).1)) := by
  refine Finset.sum_nonneg fun i _ ↦ ?_
  have hi := mul_mem_Icc_inv_of_mem_Icc_mul_inv (Nat.cast_nonneg _) ⟨hα.1 i, hα.2 i⟩
  refine add_nonneg (mul_nonneg hi.1 ?_) (mul_nonneg (sub_nonneg.2 hi.2) (le_max_left _ _))
  linarith [le_max_right 0 (1 - labelSign (S i).2 * h (S i).1)]

/-- **Weak duality**: for `λ ≥ 0`, the objective is at least `2λ` times the dual objective at
every point of the box `[0, (2λn)⁻¹]ⁿ`. -/
theorem two_mul_kernelDual_le_svmObjective (hlam : 0 ≤ lam) (S : ι → X × Bool) (h : H)
    {α : ι → ℝ} (hα : α ∈ Icc 0 fun _ ↦ (2 * lam * Fintype.card ι)⁻¹) :
    2 * lam * kernelDual H S α ≤ svmObjective H lam S h := by
  have := svmObjective_sub_two_mul_kernelDual lam S h α
  have := sum_gap_nonneg S h hα
  nlinarith [sq_nonneg ‖h - kernelExpansion H S α‖]

/-- The dual objective is a concave quadratic: its exact expansion around `α`, with the margins
`mᵢ = yᵢ h_α(xᵢ)` of the kernel expansion `h_α`. -/
theorem kernelDual_eq_add_sum_sub_norm_sq (S : ι → X × Bool) (α β : ι → ℝ) :
    kernelDual H S β = kernelDual H S α +
      ∑ i, (1 - labelSign (S i).2 * kernelExpansion H S α (S i).1) * (β i - α i) -
        ‖kernelExpansion H S (β - α)‖ ^ 2 / 2 := by
  have h1 := inner_kernelExpansion S β (kernelExpansion H S α)
  have h2 := inner_kernelExpansion S α (kernelExpansion H S α)
  have h3 : ∑ i, (1 - labelSign (S i).2 * kernelExpansion H S α (S i).1) * (β i - α i) =
      (∑ i, β i - ∑ i, α i) - (∑ i, β i * (labelSign (S i).2 * kernelExpansion H S α (S i).1) -
        ∑ i, α i * (labelSign (S i).2 * kernelExpansion H S α (S i).1)) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [real_inner_self_eq_norm_sq] at h2
  rw [real_inner_comm] at h1
  rw [kernelDual_eq_sum_sub_norm_sq, kernelDual_eq_sum_sub_norm_sq, h3, map_sub,
    norm_sub_sq_real]
  linear_combination h2 - h1

/-- The kernel expansion of a dual point supported at one sample point. -/
@[simp]
theorem kernelExpansion_single (S : ι → X × Bool) [DecidableEq ι] (i : ι) (t : ℝ) :
    kernelExpansion H S (Pi.single i t) = (t * labelSign (S i).2) • RKHS.kerFun H (S i).1 1 := by
  rw [kernelExpansion, Fintype.linearCombination_apply_single, smul_smul]

/-- Moving one coordinate of a dual point changes the dual objective by a concave quadratic in
the step. -/
theorem kernelDual_add_single (S : ι → X × Bool) [DecidableEq ι] (α : ι → ℝ) (i : ι) (t : ℝ) :
    kernelDual H S (α + Pi.single i t) = kernelDual H S α +
      (1 - labelSign (S i).2 * kernelExpansion H S α (S i).1) * t -
        t ^ 2 * ‖RKHS.kerFun H (S i).1 1‖ ^ 2 / 2 := by
  rw [kernelDual_eq_add_sum_sub_norm_sq S α, add_sub_cancel_left, kernelExpansion_single]
  -- Only the term `j = i` of the linear part survives.
  have hs : ∑ j, (1 - labelSign (S j).2 * kernelExpansion H S α (S j).1) *
      ((α + Pi.single i t : ι → ℝ) j - α j) =
      (1 - labelSign (S i).2 * kernelExpansion H S α (S i).1) * t := by
    simp only [Pi.add_apply, add_sub_cancel_left, Pi.single_apply, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hn : ‖(t * labelSign (S i).2) • RKHS.kerFun H (S i).1 1‖ ^ 2 =
      t ^ 2 * ‖RKHS.kerFun H (S i).1 1‖ ^ 2 := by
    simp [norm_smul, mul_pow, abs_labelSign]
  rw [hs, hn]

/-- A maximizer of the dual objective on the box satisfies complementary slackness: moving one
coordinate inside the box does not increase the dual objective. -/
private theorem margin_of_isMaxOn {C : ℝ} (S : ι → X × Bool) {α : ι → ℝ}
    (hα : α ∈ Icc 0 fun _ ↦ C) (hmax : IsMaxOn (kernelDual H S) (Icc 0 fun _ ↦ C) α) :
    ∀ i, (0 < α i → labelSign (S i).2 * kernelExpansion H S α (S i).1 ≤ 1) ∧
      (α i < C → 1 ≤ labelSign (S i).2 * kernelExpansion H S α (S i).1) := by
  classical
  intro i
  have h0i : 0 ≤ α i := hα.1 i
  have hCi : α i ≤ C := hα.2 i
  -- Moving coordinate `i` by `t` inside the box does not increase the dual objective.
  have key : ∀ t, 0 ≤ α i + t → α i + t ≤ C →
      (1 - labelSign (S i).2 * kernelExpansion H S α (S i).1) * t -
        t ^ 2 * ‖RKHS.kerFun H (S i).1 1‖ ^ 2 / 2 ≤ 0 := by
    intro t h0 h1
    have hmem : α + Pi.single i t ∈ Icc 0 fun _ ↦ C := by
      refine ⟨fun j ↦ ?_, fun j ↦ ?_⟩ <;> rcases eq_or_ne j i with rfl | hj
      · simpa using h0
      · simpa [Pi.single_eq_of_ne hj] using hα.1 j
      · simpa using h1
      · simpa [Pi.single_eq_of_ne hj] using hα.2 j
    have : kernelDual H S (α + Pi.single i t) ≤ kernelDual H S α := hmax hmem
    rw [kernelDual_add_single] at this
    linarith
  refine ⟨fun hpos ↦ ?_, fun hlt ↦ ?_⟩
  · have := le_of_forall_mem_Ioc_mul_le (m := 0)
      (a := labelSign (S i).2 * kernelExpansion H S α (S i).1 - 1)
      (C := ‖RKHS.kerFun H (S i).1 1‖ ^ 2 / 2) hpos fun t ht ↦ by
        have := key (-t) (by linarith [ht.2]) (by linarith [ht.1])
        rw [neg_sq] at this
        exact le_of_mul_le_mul_left (by linarith) ht.1
    linarith
  · have := le_of_forall_mem_Ioc_mul_le (m := 0)
      (a := 1 - labelSign (S i).2 * kernelExpansion H S α (S i).1)
      (C := ‖RKHS.kerFun H (S i).1 1‖ ^ 2 / 2) (sub_pos.2 hlt) fun t ht ↦ by
        have := key t (by linarith [ht.1]) (by linarith [ht.2])
        exact le_of_mul_le_mul_left (by linarith) ht.1
    linarith

/-- A dual point satisfying complementary slackness maximizes the concave dual objective on the
box, by its exact second-order expansion. -/
private theorem isMaxOn_of_margin {C : ℝ} (S : ι → X × Bool) {α : ι → ℝ}
    (hs : ∀ i, (0 < α i → labelSign (S i).2 * kernelExpansion H S α (S i).1 ≤ 1) ∧
      (α i < C → 1 ≤ labelSign (S i).2 * kernelExpansion H S α (S i).1)) :
    IsMaxOn (kernelDual H S) (Icc 0 fun _ ↦ C) α := by
  refine isMaxOn_iff.2 fun β hβ ↦ ?_
  rw [kernelDual_eq_add_sum_sub_norm_sq S α β]
  have hsum : ∑ i, (1 - labelSign (S i).2 * kernelExpansion H S α (S i).1) * (β i - α i) ≤ 0 := by
    refine Finset.sum_nonpos fun i _ ↦ ?_
    rcases lt_trichotomy (β i) (α i) with h | h | h
    · exact mul_nonpos_of_nonneg_of_nonpos
        (by linarith [(hs i).1 (lt_of_le_of_lt (hβ.1 i) h)]) (by linarith)
    · rw [h, sub_self, mul_zero]
    · exact mul_nonpos_of_nonpos_of_nonneg
        (by linarith [(hs i).2 (lt_of_lt_of_le h (hβ.2 i))]) (by linarith)
  nlinarith [sq_nonneg ‖kernelExpansion H S (β - α)‖]

/-- **Complementary slackness.** A point `α` of the box `[0, C]ⁿ` maximizes the dual objective on
the box exactly when the margins `mᵢ = yᵢ h_α(xᵢ)` of its kernel expansion `h_α` satisfy `mᵢ ≤ 1`
where `αᵢ > 0` and `mᵢ ≥ 1` where `αᵢ < C`. -/
theorem isMaxOn_kernelDual_iff_of_mem_Icc {C : ℝ} (S : ι → X × Bool) {α : ι → ℝ}
    (hα : α ∈ Icc 0 fun _ ↦ C) :
    IsMaxOn (kernelDual H S) (Icc 0 fun _ ↦ C) α ↔
      ∀ i, (0 < α i → labelSign (S i).2 * kernelExpansion H S α (S i).1 ≤ 1) ∧
        (α i < C → 1 ≤ labelSign (S i).2 * kernelExpansion H S α (S i).1) :=
  ⟨margin_of_isMaxOn S hα, isMaxOn_of_margin S⟩

/-- At a maximizer of the dual objective on the box, the objective at the kernel expansion
equals `2λ` times the dual objective. -/
private theorem svmObjective_kernelExpansion (hlam : 0 < lam) (S : ι → X × Bool) {α : ι → ℝ}
    (hα : α ∈ Icc 0 fun _ ↦ (2 * lam * Fintype.card ι)⁻¹)
    (hmax : IsMaxOn (kernelDual H S) (Icc 0 fun _ ↦ (2 * lam * Fintype.card ι)⁻¹) α) :
    svmObjective H lam S (kernelExpansion H S α) = 2 * lam * kernelDual H S α := by
  have hs := (isMaxOn_kernelDual_iff_of_mem_Icc S hα).1 hmax
  have e := svmObjective_sub_two_mul_kernelDual lam S (kernelExpansion H S α) α
  rw [Finset.sum_eq_zero fun i _ ↦ ?_] at e
  · simp only [sub_self, norm_zero] at e
    linarith
  have h0i : 0 ≤ α i := hα.1 i
  have hCi : α i ≤ (2 * lam * Fintype.card ι)⁻¹ := hα.2 i
  have : Nonempty ι := ⟨i⟩
  rcases h0i.eq_or_lt with h0 | hpos
  · have hm := (hs i).2 (h0 ▸ (by positivity : 0 < (2 * lam * Fintype.card ι)⁻¹))
    rw [← h0, max_eq_left (by linarith)]
    ring
  · have hm := (hs i).1 hpos
    rw [max_eq_right (by linarith)]
    rcases hCi.lt_or_eq with hlt | heq
    · rw [le_antisymm hm ((hs i).2 hlt)]
      ring
    · rw [heq]
      field_simp
      ring

/-- At a maximizer of the dual objective on the box, the kernel expansion minimizes the
objective. -/
private theorem isMinOn_kernelExpansion (hlam : 0 < lam) (S : ι → X × Bool) {α : ι → ℝ}
    (hα : α ∈ Icc 0 fun _ ↦ (2 * lam * Fintype.card ι)⁻¹)
    (hmax : IsMaxOn (kernelDual H S) (Icc 0 fun _ ↦ (2 * lam * Fintype.card ι)⁻¹) α) :
    IsMinOn (svmObjective H lam S) univ (kernelExpansion H S α) := by
  refine isMinOn_univ_iff.2 fun h ↦ ?_
  rw [svmObjective_kernelExpansion hlam S hα hmax]
  exact two_mul_kernelDual_le_svmObjective hlam.le S h hα

/-- At a maximizer of the dual objective on the box, every minimizer of the objective is the
kernel expansion. -/
private theorem eq_kernelExpansion_of_isMinOn (hlam : 0 < lam) (S : ι → X × Bool) {α : ι → ℝ}
    (hα : α ∈ Icc 0 fun _ ↦ (2 * lam * Fintype.card ι)⁻¹)
    (hmax : IsMaxOn (kernelDual H S) (Icc 0 fun _ ↦ (2 * lam * Fintype.card ι)⁻¹) α) {h : H}
    (hh : IsMinOn (svmObjective H lam S) univ h) : h = kernelExpansion H S α := by
  have e := svmObjective_sub_two_mul_kernelDual lam S h α
  have g := sum_gap_nonneg S h hα
  have hle : svmObjective H lam S h ≤ svmObjective H lam S (kernelExpansion H S α) :=
    hh (mem_univ _)
  rw [svmObjective_kernelExpansion hlam S hα hmax] at hle
  have hsq : ‖h - kernelExpansion H S α‖ ^ 2 ≤ 0 := by nlinarith
  rw [← sub_eq_zero, ← norm_eq_zero]
  exact (sq_nonpos_iff _).mp hsq

/-- For `C ≥ 0`, the dual objective has a maximizer on the box `[0, C]ⁿ`. -/
theorem exists_isMaxOn_kernelDual {C : ℝ} (hC : 0 ≤ C) (S : ι → X × Bool) :
    ∃ α ∈ Icc (0 : ι → ℝ) (fun _ ↦ C), IsMaxOn (kernelDual H S) (Icc 0 fun _ ↦ C) α := by
  have hc : Continuous (kernelDual H S) := by
    unfold kernelDual
    fun_prop
  exact isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 fun _ ↦ hC) hc.continuousOn

/-- At a maximizer of the dual objective on the box, the support vector machine is the kernel
expansion. -/
private theorem svm_eq_kernelExpansion (hlam : 0 < lam) (S : ι → X × Bool) {α : ι → ℝ}
    (hα : α ∈ Icc 0 fun _ ↦ (2 * lam * Fintype.card ι)⁻¹)
    (hmax : IsMaxOn (kernelDual H S) (Icc 0 fun _ ↦ (2 * lam * Fintype.card ι)⁻¹) α) :
    svm H lam S = kernelExpansion H S α :=
  eq_kernelExpansion_of_isMinOn hlam S hα hmax
    (Classical.epsilon_spec ⟨_, isMinOn_kernelExpansion hlam S hα hmax⟩)

/-- For `λ > 0`, the support vector machine is the unique minimizer of its objective. -/
theorem isMinOn_svmObjective_iff (hlam : 0 < lam) (S : ι → X × Bool) {h : H} :
    IsMinOn (svmObjective H lam S) univ h ↔ h = svm H lam S := by
  obtain ⟨α, hα, hmax⟩ := exists_isMaxOn_kernelDual (H := H)
    (C := (2 * lam * Fintype.card ι)⁻¹) (by positivity) S
  rw [svm_eq_kernelExpansion hlam S hα hmax]
  exact ⟨eq_kernelExpansion_of_isMinOn hlam S hα hmax,
    fun hh ↦ hh ▸ isMinOn_kernelExpansion hlam S hα hmax⟩

/-- **The box-constrained dual without offset.** For `λ > 0` and `C = (2λn)⁻¹`, the dual
objective has a maximizer on the box `[0, C]ⁿ`. A box point `α` is a maximizer exactly when the
margins `mᵢ = yᵢ h_α(xᵢ)` of `h_α = ∑ⱼ αⱼ yⱼ K(·, xⱼ)` satisfy `mᵢ ≥ 1` where `αᵢ = 0`,
`mᵢ ≤ 1` where `αᵢ = C` and `mᵢ = 1` where `0 < αᵢ < C`. For every maximizer the machine is
`h_α`, and its objective value is `2λ` times the dual value. -/
theorem isMaxOn_kernelDual_iff (lam : ℝ) (hlam : 0 < lam) (S : ι → X × Bool) :
    (∃ α ∈ Icc (0 : ι → ℝ) (fun _ ↦ (2 * lam * Fintype.card ι)⁻¹),
      IsMaxOn (kernelDual H S) (Icc 0 fun _ ↦ (2 * lam * Fintype.card ι)⁻¹) α) ∧
    ∀ α ∈ Icc (0 : ι → ℝ) (fun _ ↦ (2 * lam * Fintype.card ι)⁻¹),
      (IsMaxOn (kernelDual H S) (Icc 0 fun _ ↦ (2 * lam * Fintype.card ι)⁻¹) α ↔
        ∀ i, (α i = 0 → 1 ≤ labelSign (S i).2 *
              (∑ j, (α j * labelSign (S j).2) • RKHS.kerFun H (S j).1 1) (S i).1) ∧
            (α i = (2 * lam * Fintype.card ι)⁻¹ → labelSign (S i).2 *
              (∑ j, (α j * labelSign (S j).2) • RKHS.kerFun H (S j).1 1) (S i).1 ≤ 1) ∧
            (0 < α i → α i < (2 * lam * Fintype.card ι)⁻¹ → labelSign (S i).2 *
              (∑ j, (α j * labelSign (S j).2) • RKHS.kerFun H (S j).1 1) (S i).1 = 1)) ∧
      (IsMaxOn (kernelDual H S) (Icc 0 fun _ ↦ (2 * lam * Fintype.card ι)⁻¹) α →
        svm H lam S = ∑ j, (α j * labelSign (S j).2) • RKHS.kerFun H (S j).1 1 ∧
          svmObjective H lam S (svm H lam S) = 2 * lam * kernelDual H S α) := by
  refine ⟨exists_isMaxOn_kernelDual (by positivity) S, fun α hα ↦ ?_⟩
  simp only [← kernelExpansion_def]
  refine ⟨(isMaxOn_kernelDual_iff_of_mem_Icc S hα).trans ⟨fun hs i ↦ ?_, fun hs i ↦ ?_⟩,
    fun hmax ↦ ?_⟩
  · have : Nonempty ι := ⟨i⟩
    have hC : 0 < (2 * lam * Fintype.card ι)⁻¹ := by positivity
    refine ⟨fun h0 ↦ (hs i).2 (h0 ▸ hC), fun hC' ↦ (hs i).1 (hC' ▸ hC), fun hpos hlt ↦
      le_antisymm ((hs i).1 hpos) ((hs i).2 hlt)⟩
  · obtain ⟨h1, h2, h3⟩ := hs i
    refine ⟨fun hpos ↦ ?_, fun hlt ↦ ?_⟩
    · rcases (hα.2 i).lt_or_eq with hlt | heq
      · exact (h3 hpos hlt).le
      · exact h2 heq
    · rcases (hα.1 i).eq_or_lt with h0 | hpos
      · exact h1 h0.symm
      · exact (h3 hpos hlt).ge
  · have hsvm := svm_eq_kernelExpansion hlam S hα hmax
    exact ⟨hsvm, by rw [hsvm, svmObjective_kernelExpansion hlam S hα hmax]⟩

/-- **A certificate for the machine.** For `λ > 0`, a point `α` of the box `[0, C]ⁿ`,
`C = (2λn)⁻¹`, satisfying the complementary slackness conditions (`mᵢ ≤ 1` where `αᵢ > 0` and
`mᵢ ≥ 1` where `αᵢ < C`, for the margins `mᵢ = yᵢ h_α(xᵢ)`) gives the machine as its kernel
expansion `h_α`, with least objective value `2λ` times the dual value at `α`. -/
theorem svm_eq_kernelExpansion_of_margin (hlam : 0 < lam) (S : ι → X × Bool) {α : ι → ℝ}
    (hα : α ∈ Icc 0 fun _ ↦ (2 * lam * Fintype.card ι)⁻¹)
    (hs : ∀ i, (0 < α i → labelSign (S i).2 * kernelExpansion H S α (S i).1 ≤ 1) ∧
      (α i < (2 * lam * Fintype.card ι)⁻¹ →
        1 ≤ labelSign (S i).2 * kernelExpansion H S α (S i).1)) :
    svm H lam S = kernelExpansion H S α ∧
      svmObjective H lam S (svm H lam S) = 2 * lam * kernelDual H S α := by
  have h := ((isMaxOn_kernelDual_iff lam hlam S).2 α hα).2
    ((isMaxOn_kernelDual_iff_of_mem_Icc S hα).2 hs)
  rwa [← kernelExpansion_def] at h

/-- For `λ > 0`, if every sample point has margin less than `1` under the machine, the upper
corner `(C, …, C)` of the box `[0, C]ⁿ`, `C = (2λn)⁻¹`, is the only maximizer of the dual on the
box. -/
theorem isMaxOn_kernelDual_iff_eq_of_margin_lt_one (hlam : 0 < lam) (S : ι → X × Bool)
    (hm : ∀ i, labelSign (S i).2 * svm H lam S (S i).1 < 1) {α : ι → ℝ}
    (hα : α ∈ Icc 0 fun _ ↦ (2 * lam * Fintype.card ι)⁻¹) :
    IsMaxOn (kernelDual H S) (Icc 0 fun _ ↦ (2 * lam * Fintype.card ι)⁻¹) α ↔
      α = fun _ ↦ (2 * lam * Fintype.card ι)⁻¹ := by
  have key {β : ι → ℝ} (hβ : β ∈ Icc 0 fun _ ↦ (2 * lam * Fintype.card ι)⁻¹)
      (hmax : IsMaxOn (kernelDual H S) (Icc 0 fun _ ↦ (2 * lam * Fintype.card ι)⁻¹) β) :
      β = fun _ ↦ (2 * lam * Fintype.card ι)⁻¹ := by
    have hsvm := svm_eq_kernelExpansion hlam S hβ hmax
    have hs := (isMaxOn_kernelDual_iff_of_mem_Icc S hβ).1 hmax
    refine funext fun i ↦ (hβ.2 i).antisymm (not_lt.1 fun h ↦ ?_)
    have := (hs i).2 h
    rw [← hsvm] at this
    linarith [hm i]
  refine ⟨key hα, ?_⟩
  rintro rfl
  obtain ⟨β, hβ, hmax⟩ := exists_isMaxOn_kernelDual (H := H)
    (C := (2 * lam * Fintype.card ι)⁻¹) (by positivity) S
  exact key hβ hmax ▸ hmax

end TauCeti
