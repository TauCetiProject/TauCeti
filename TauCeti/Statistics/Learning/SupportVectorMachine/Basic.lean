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
* `TauCeti.cObjective H C S`: the objective `‖h‖² / 2 + C ∑ᵢ max(0, 1 - yᵢ h(xᵢ))` with weight
  `C` per sample point; for `λ ≠ 0` and `C = (2λn)⁻¹` it is `svmObjective H λ S` divided by `2λ`
  (`TauCeti.cObjective_inv_eq_svmObjective_div`).
* `TauCeti.kernelDual H S`: the dual objective.
* `TauCeti.kernelExpansion H S`: the linear map sending a dual point `α` to its kernel expansion
  `h_α = ∑ⱼ αⱼ yⱼ K(·, xⱼ)`.

## Main results

* `TauCeti.svmObjective_sub_two_mul_kernelDual`: the duality identity; for `h : H` and
  `α : ι → ℝ`, with `h_α = ∑ⱼ αⱼ yⱼ K(·, xⱼ)`, margins `mᵢ = yᵢ h(xᵢ)` and slacks
  `ξᵢ = max(0, 1 - mᵢ)`, `svmObjective H λ S h - 2λ kernelDual H S α` is
  `λ ‖h - h_α‖² + ∑ᵢ (2λ αᵢ (mᵢ - 1 + ξᵢ) + (n⁻¹ - 2λ αᵢ) ξᵢ)`.
* `TauCeti.two_mul_kernelDual_le_svmObjective`: weak duality on the box, for `λ ≥ 0`.
* `TauCeti.cObjective_sub_kernelDual`, `TauCeti.kernelDual_le_cObjective`: the duality identity
  and weak duality for `cObjective H C S` on the box `[0, C]ⁿ`, for every `C`.
* `TauCeti.isMinOn_cObjective_iff`: at a maximizer `α` of the dual on the box `[0, C]ⁿ`, the
  minimizers of `cObjective H C S` are exactly the kernel expansion `h_α`, whose objective value is
  the dual value (`TauCeti.cObjective_kernelExpansion`).
* `TauCeti.exists_isMaxOn_kernelDual`: for `C ≥ 0` the dual has a maximizer on the box `[0, C]ⁿ`.
* `TauCeti.isMaxOn_kernelDual_iff_of_mem_Icc`: a point of the box `[0, C]ⁿ` maximizes the dual
  exactly when the margins of `h_α` satisfy the complementary slackness conditions.
* `TauCeti.isMaxOn_kernelDual_iff`: for `λ > 0` the dual has a maximizer on the box; a box
  point is a maximizer exactly when the margins of `h_α` satisfy the complementary slackness
  conditions; for every maximizer, `svm H λ S = h_α` and the least value of the objective is
  `2λ` times the largest dual value.
* `TauCeti.isMinOn_svmObjective_iff`: for `λ > 0`, `svm H λ S` is the unique minimizer.
* `TauCeti.svmObjective_svm_add_mul_norm_sub_sq_le`: quadratic growth; for `λ > 0` the objective
  at `h` is at least its least value plus `λ ‖h - svm H λ S‖²`.
* `TauCeti.mul_norm_svm_sq_le_one`: the machine satisfies `λ ‖svm H λ S‖² ≤ 1`.
* `TauCeti.svm_eq_kernelExpansion_of_margin`: for `λ > 0`, a box point satisfying the
  complementary slackness conditions certifies `svm H λ S = h_α` and the least objective value.
* `TauCeti.svm_singleton`: for `λ > 0` and one point `x` with label sign `y`, the machine is
  `(y / max (K(x, x)) (2λ)) • K(·, x)`.

The proof is self-contained: the duality identity for `cObjective H C S` gives weak duality and
identifies `h_α` as the unique minimizer at a dual point satisfying the complementary slackness
conditions, which transfers to `svmObjective H λ S = 2λ cObjective H (2λn)⁻¹ S` for `λ > 0`; the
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

variable (H) in
/-- The objective `‖h‖² / 2 + C ∑ᵢ max(0, 1 - yᵢ h(xᵢ))` of the support vector machine with weight
`C` per sample point. -/
noncomputable def cObjective (C : ℝ) (S : ι → X × Bool) (h : H) : ℝ :=
  ‖h‖ ^ 2 / 2 + C * ∑ i, max 0 (1 - labelSign (S i).2 * h (S i).1)

/-- Unfolding the objective with weight `C` per sample point. -/
theorem cObjective_def (C : ℝ) (S : ι → X × Bool) (h : H) :
    cObjective H C S h = ‖h‖ ^ 2 / 2 + C * ∑ i, max 0 (1 - labelSign (S i).2 * h (S i).1) :=
  (rfl)

/-- For `λ ≠ 0`, the objective with weight `(2λn)⁻¹` per point on a sample of size `n` is the
averaged objective `svmObjective H λ S` divided by `2λ`. -/
theorem cObjective_inv_eq_svmObjective_div {lam : ℝ} (hlam : lam ≠ 0) (S : ι → X × Bool)
    (h : H) :
    cObjective H (2 * lam * Fintype.card ι)⁻¹ S h = svmObjective H lam S h / (2 * lam) := by
  rw [cObjective_def, svmObjective_def, inv_mul_eq_div, div_mul_eq_div_div_swap, add_div,
    mul_comm 2 lam, mul_div_mul_left _ _ hlam, add_comm]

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

/-- **The duality identity** for the objective with weight `C` per point. For `h : H` and
`α : ι → ℝ`, with the kernel expansion `h_α = kernelExpansion H S α`, margins `mᵢ = yᵢ h(xᵢ)` and
slacks `ξᵢ = max(0, 1 - mᵢ)`, the gap between the objective and the dual objective is
`‖h - h_α‖² / 2 + ∑ᵢ (αᵢ (mᵢ - 1 + ξᵢ) + (C - αᵢ) ξᵢ)`. -/
theorem cObjective_sub_kernelDual (C : ℝ) (S : ι → X × Bool) (h : H) (α : ι → ℝ) :
    cObjective H C S h - kernelDual H S α =
      ‖h - kernelExpansion H S α‖ ^ 2 / 2 +
        ∑ i, (α i * (labelSign (S i).2 * h (S i).1 - 1 +
            max 0 (1 - labelSign (S i).2 * h (S i).1)) +
          (C - α i) * max 0 (1 - labelSign (S i).2 * h (S i).1)) := by
  have hs : ∑ i, (α i * (labelSign (S i).2 * h (S i).1 - 1 +
        max 0 (1 - labelSign (S i).2 * h (S i).1)) +
      (C - α i) * max 0 (1 - labelSign (S i).2 * h (S i).1)) =
      ∑ i, α i * (labelSign (S i).2 * h (S i).1) - ∑ i, α i +
        C * ∑ i, max 0 (1 - labelSign (S i).2 * h (S i).1) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hs, norm_sub_sq_real, inner_kernelExpansion, kernelDual_eq_sum_sub_norm_sq, cObjective_def]
  ring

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
  rcases eq_or_ne lam 0 with rfl | hlam
  · simp [svmObjective_def, div_eq_inv_mul, Finset.mul_sum]
  -- For `λ ≠ 0`, multiply the duality identity of `cObjective H (2λn)⁻¹ S` by `2λ`.
  have e := cObjective_sub_kernelDual (2 * lam * Fintype.card ι)⁻¹ S h α
  rw [cObjective_inv_eq_svmObjective_div hlam] at e
  rw [show svmObjective H lam S h = 2 * lam * (svmObjective H lam S h / (2 * lam)) by
      field_simp, ← mul_sub, e, mul_add, Finset.mul_sum]
  congr 1
  · ring
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have : Nonempty ι := ⟨i⟩
  field_simp

variable {lam : ℝ} {C : ℝ}

omit [CompleteSpace H] in
/-- On the box `[0, C]ⁿ`, the terms of the duality identity beyond `‖h - h_α‖² / 2` are
nonnegative. -/
private theorem sum_cGap_nonneg (S : ι → X × Bool) (h : H) {α : ι → ℝ}
    (hα : α ∈ Icc 0 fun _ ↦ C) :
    0 ≤ ∑ i, (α i * (labelSign (S i).2 * h (S i).1 - 1 +
            max 0 (1 - labelSign (S i).2 * h (S i).1)) +
          (C - α i) * max 0 (1 - labelSign (S i).2 * h (S i).1)) := by
  refine Finset.sum_nonneg fun i _ ↦ ?_
  refine add_nonneg (mul_nonneg (hα.1 i) ?_)
    (mul_nonneg (sub_nonneg.2 (hα.2 i)) (le_max_left _ _))
  linarith [le_max_right 0 (1 - labelSign (S i).2 * h (S i).1)]

/-- **Weak duality** for the objective with weight `C` per point: it is at least the dual
objective at every point of the box `[0, C]ⁿ`. -/
theorem kernelDual_le_cObjective (S : ι → X × Bool) (h : H) {α : ι → ℝ}
    (hα : α ∈ Icc 0 fun _ ↦ C) :
    kernelDual H S α ≤ cObjective H C S h := by
  have := cObjective_sub_kernelDual C S h α
  have := sum_cGap_nonneg S h hα
  nlinarith [sq_nonneg ‖h - kernelExpansion H S α‖]

/-- **Weak duality**: for `λ ≥ 0`, the objective is at least `2λ` times the dual objective at
every point of the box `[0, (2λn)⁻¹]ⁿ`. -/
theorem two_mul_kernelDual_le_svmObjective (hlam : 0 ≤ lam) (S : ι → X × Bool) (h : H)
    {α : ι → ℝ} (hα : α ∈ Icc 0 fun _ ↦ (2 * lam * Fintype.card ι)⁻¹) :
    2 * lam * kernelDual H S α ≤ svmObjective H lam S h := by
  rcases hlam.eq_or_lt with rfl | hlam
  · rw [mul_zero, zero_mul, svmObjective_def, zero_mul, add_zero]
    exact div_nonneg (Finset.sum_nonneg fun _ _ ↦ le_max_left _ _) (Nat.cast_nonneg _)
  have := kernelDual_le_cObjective S h hα
  rwa [cObjective_inv_eq_svmObjective_div hlam.ne', le_div_iff₀ (by positivity), mul_comm] at this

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

/-- At a maximizer `α` of the dual objective on the box `[0, C]ⁿ`, the objective with weight `C`
per point at the kernel expansion `h_α` equals the dual objective at `α`. -/
theorem cObjective_kernelExpansion (S : ι → X × Bool) {α : ι → ℝ} (hα : α ∈ Icc 0 fun _ ↦ C)
    (hmax : IsMaxOn (kernelDual H S) (Icc 0 fun _ ↦ C) α) :
    cObjective H C S (kernelExpansion H S α) = kernelDual H S α := by
  have hs := (isMaxOn_kernelDual_iff_of_mem_Icc S hα).1 hmax
  have e := cObjective_sub_kernelDual C S (kernelExpansion H S α) α
  rw [Finset.sum_eq_zero fun i _ ↦ ?_] at e
  · simp only [sub_self, norm_zero] at e
    linarith
  -- Complementary slackness makes each term of the gap vanish.
  have h1 : α i * (labelSign (S i).2 * kernelExpansion H S α (S i).1 - 1 +
      max 0 (1 - labelSign (S i).2 * kernelExpansion H S α (S i).1)) = 0 := by
    rcases (hα.1 i).eq_or_lt with h0 | hpos
    · simp [← h0]
    · rw [max_eq_right (by linarith [(hs i).1 hpos])]
      ring
  have h2 : (C - α i) * max 0 (1 - labelSign (S i).2 * kernelExpansion H S α (S i).1) = 0 := by
    rcases (hα.2 i).lt_or_eq with hlt | heq
    · rw [max_eq_left (by linarith [(hs i).2 hlt]), mul_zero]
    · rw [heq, sub_self, zero_mul]
  rw [h1, h2, add_zero]

/-- At a maximizer `α` of the dual objective on the box `[0, C]ⁿ`, the kernel expansion `h_α` is
the unique minimizer of the objective with weight `C` per point. -/
theorem isMinOn_cObjective_iff (S : ι → X × Bool) {α : ι → ℝ} (hα : α ∈ Icc 0 fun _ ↦ C)
    (hmax : IsMaxOn (kernelDual H S) (Icc 0 fun _ ↦ C) α) {h : H} :
    IsMinOn (cObjective H C S) univ h ↔ h = kernelExpansion H S α := by
  refine ⟨fun hh ↦ ?_, fun hh ↦ isMinOn_univ_iff.2 fun g ↦ ?_⟩
  · have e := cObjective_sub_kernelDual C S h α
    have g := sum_cGap_nonneg S h hα
    have hle : cObjective H C S h ≤ cObjective H C S (kernelExpansion H S α) := hh (mem_univ _)
    rw [cObjective_kernelExpansion S hα hmax] at hle
    have hsq : ‖h - kernelExpansion H S α‖ ^ 2 ≤ 0 := by nlinarith
    rw [← sub_eq_zero, ← norm_eq_zero]
    exact (sq_nonpos_iff _).mp hsq
  · rw [hh, cObjective_kernelExpansion S hα hmax]
    exact kernelDual_le_cObjective S g hα

omit [CompleteSpace H] in
/-- For `λ > 0`, the objective and the objective with weight `(2λn)⁻¹` per point have the same
minimizers, since one is a positive multiple of the other. -/
private theorem isMinOn_svmObjective_iff_cObjective (hlam : 0 < lam) (S : ι → X × Bool)
    {h : H} :
    IsMinOn (svmObjective H lam S) univ h ↔
      IsMinOn (cObjective H (2 * lam * Fintype.card ι)⁻¹ S) univ h := by
  simp only [isMinOn_univ_iff, cObjective_inv_eq_svmObjective_div hlam.ne',
    div_le_div_iff_of_pos_right (by positivity : (0 : ℝ) < 2 * lam)]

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
  (isMinOn_cObjective_iff S hα hmax).1 <| (isMinOn_svmObjective_iff_cObjective hlam S).1 <|
    Classical.epsilon_spec ⟨_, (isMinOn_svmObjective_iff_cObjective hlam S).2
      ((isMinOn_cObjective_iff S hα hmax).2 rfl)⟩

/-- For `λ > 0`, the support vector machine is the unique minimizer of its objective. -/
theorem isMinOn_svmObjective_iff (hlam : 0 < lam) (S : ι → X × Bool) {h : H} :
    IsMinOn (svmObjective H lam S) univ h ↔ h = svm H lam S := by
  obtain ⟨α, hα, hmax⟩ := exists_isMaxOn_kernelDual (H := H)
    (C := (2 * lam * Fintype.card ι)⁻¹) (by positivity) S
  rw [svm_eq_kernelExpansion hlam S hα hmax, isMinOn_svmObjective_iff_cObjective hlam S,
    isMinOn_cObjective_iff S hα hmax]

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
    have e := cObjective_kernelExpansion S hα hmax
    rw [cObjective_inv_eq_svmObjective_div hlam.ne', div_eq_iff (by positivity)] at e
    exact ⟨hsvm, by rw [hsvm, e, mul_comm]⟩


/-- **Quadratic growth.** For `λ > 0`, the objective at `h` exceeds its least value, attained at
the machine, by at least `λ ‖h - svm H λ S‖²`. -/
theorem svmObjective_svm_add_mul_norm_sub_sq_le (hlam : 0 < lam) (S : ι → X × Bool) (h : H) :
    svmObjective H lam S (svm H lam S) + lam * ‖h - svm H lam S‖ ^ 2 ≤
      svmObjective H lam S h := by
  obtain ⟨α, hα, hmax⟩ := exists_isMaxOn_kernelDual (H := H)
    (C := (2 * lam * Fintype.card ι)⁻¹) (by positivity) S
  -- The duality identity for the weight `(2λn)⁻¹`, whose objective is `svmObjective H λ S / 2λ`.
  have e := cObjective_sub_kernelDual (2 * lam * Fintype.card ι)⁻¹ S h α
  have g := sum_cGap_nonneg S h hα
  have k := cObjective_kernelExpansion S hα hmax
  rw [cObjective_inv_eq_svmObjective_div hlam.ne'] at e k
  rw [div_eq_iff (by positivity)] at k
  have hu : svmObjective H lam S h = 2 * lam * (svmObjective H lam S h / (2 * lam)) := by
    field_simp
  rw [svm_eq_kernelExpansion hlam S hα hmax, k, hu]
  linear_combination (-(2 * lam)) * e + mul_nonneg (by positivity : (0 : ℝ) ≤ 2 * lam) g

/-- For every `λ`, the machine satisfies `λ ‖svm H λ S‖² ≤ 1`. This is trivial for `λ ≤ 0`; for
`λ > 0` it bounds the norm of the machine by `λ^(-1/2)`. -/
theorem mul_norm_svm_sq_le_one (S : ι → X × Bool) : lam * ‖svm H lam S‖ ^ 2 ≤ 1 := by
  rcases le_or_gt lam 0 with hlam | hlam
  · nlinarith [sq_nonneg ‖svm H lam S‖]
  have hmin : svmObjective H lam S (svm H lam S) ≤ svmObjective H lam S 0 :=
    (isMinOn_svmObjective_iff hlam S).2 rfl (mem_univ _)
  have h0 : svmObjective H lam S 0 ≤ 1 := by
    simpa [svmObjective_def] using div_self_le_one (Fintype.card ι : ℝ)
  have hpos : 0 ≤ (∑ i, max 0 (1 - labelSign (S i).2 * svm H lam S (S i).1)) /
      Fintype.card ι :=
    div_nonneg (Finset.sum_nonneg fun _ _ ↦ le_max_left _ _) (Nat.cast_nonneg _)
  rw [svmObjective_def] at hmin
  linarith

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

/-- **The one-point machine.** For `λ > 0` and one point `x` with label `b` (of sign `y`), the
machine is `(y / max (K(x, x)) (2λ)) • K(·, x)`. Its dual point is `1 / max (K(x, x)) (2λ)`, which
is the upper end `(2λ)⁻¹` of the box exactly when `K(x, x) ≤ 2λ`. -/
theorem svm_singleton (hlam : 0 < lam) (x : X) (b : Bool) :
    svm H lam ![(x, b)] =
      (labelSign b / max (RKHS.kernel H x x 1) (2 * lam)) • RKHS.kerFun H x 1 := by
  set k := RKHS.kernel H x x 1
  set M := max k (2 * lam)
  have hM : 0 < M := lt_max_of_lt_right (by positivity)
  have hb := labelSign_mul_self b
  have hC : M⁻¹ ≤ (2 * lam * Fintype.card (Fin 1))⁻¹ := by
    rw [Fintype.card_fin, Nat.cast_one, mul_one]
    exact inv_anti₀ (by positivity) (le_max_right _ _)
  have hm : labelSign b * kernelExpansion H ![(x, b)] ![M⁻¹] x = k / M := by
    simp only [kernelExpansion_apply, Finset.univ_unique, Finset.sum_singleton,
      Fin.default_eq_zero, Matrix.cons_val_zero]
    field_simp
    linear_combination k * hb
  have hM' : 2 * lam < M → M = k := fun h ↦
    max_eq_left ((lt_max_iff.1 h).resolve_right (lt_irrefl _)).le
  rw [(svm_eq_kernelExpansion_of_margin hlam ![(x, b)] (α := ![M⁻¹])
    ⟨fun i ↦ by fin_cases i; exact (inv_pos.2 hM).le, fun i ↦ by fin_cases i; exact hC⟩
    fun i ↦ by
      fin_cases i
      refine ⟨fun _ ↦ hm.trans_le (div_le_one_of_le₀ (le_max_left _ _) hM.le), fun h ↦ ?_⟩
      rw [Fintype.card_fin, Nat.cast_one, mul_one] at h
      have hkM := hM' ((inv_lt_inv₀ hM (by positivity)).1 h)
      exact (hm.trans (by rw [← hkM, div_self hM.ne'])).ge).1,
    kernelExpansion_def]
  simp only [Finset.univ_unique, Finset.sum_singleton, Fin.default_eq_zero, Matrix.cons_val_zero]
  congr 1
  field_simp

end TauCeti
