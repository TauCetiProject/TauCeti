/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Reproducing
public import TauCeti.Statistics.Learning.Risk.Basic
import TauCeti.Algebra.Order.Field.Basic
import TauCeti.Analysis.InnerProductSpace.Reproducing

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
* `TauCeti.softObjective_sub_two_mul_kernelDual`: the same identity for the objective with
  offset `b`, `λ ‖h‖² + n⁻¹ ∑ᵢ max(0, 1 - yᵢ (h(xᵢ) + b))`, which has the extra term
  `-2λ b ∑ᵢ αᵢ yᵢ`.
* `TauCeti.sum_slack_terms_nonneg`, `TauCeti.sum_slack_terms_eq_zero_iff`: on the box the slack
  terms of the identity have a nonnegative sum; for `λ > 0` this sum vanishes exactly under the
  complementary slackness conditions.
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
* `TauCeti.mul_norm_svm_sq_le_one`, `TauCeti.norm_svm_mul_sqrt_le_one`: the machine satisfies
  `λ ‖svm H λ S‖² ≤ 1`, so `‖svm H λ S‖ ≤ λ^(-1/2)` for `λ > 0`.
* `TauCeti.svm_eq_kernelExpansion_of_margin`: for `λ > 0`, a box point satisfying the
  complementary slackness conditions certifies `svm H λ S = h_α` and the least objective value.
* `TauCeti.isMaxOn_kernelDual_iff_eq_of_margin_lt_one`: for `λ > 0`, if every margin of the
  machine is less than `1`, the upper corner of the box is the only dual maximizer.
* `TauCeti.svm_of_isEmpty`: for the empty sample and `λ > 0` the machine is `0`.
* `TauCeti.svm_const`: on a nonempty sample of copies of one labelled point, the machine is that
  of the single point.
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
  rw [kernelExpansion_def, RKHS.sum_smul_kerFun_one_apply]

/-- The dual objective in terms of the kernel expansion: `∑ᵢ αᵢ - ‖h_α‖² / 2`. -/
theorem kernelDual_eq_sum_sub_norm_sq (S : ι → X × Bool) (α : ι → ℝ) :
    kernelDual H S α = ∑ i, α i - ‖kernelExpansion H S α‖ ^ 2 / 2 := by
  rw [kernelExpansion_def, RKHS.norm_sum_smul_kerFun_one_sq_real, kernelDual_def]
  congr 2
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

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

/-- **The duality identity with offset.** For `h : H`, `b : ℝ` and `α : ι → ℝ`, with the kernel
expansion `h_α = kernelExpansion H S α`, margins `Mᵢ = yᵢ (h(xᵢ) + b)` and slacks
`ξᵢ = max(0, 1 - Mᵢ)`, the gap between `λ ‖h‖² + n⁻¹ ∑ᵢ ξᵢ` and `2λ` times the dual objective is
`λ ‖h - h_α‖² + ∑ᵢ (2λ αᵢ (Mᵢ - 1 + ξᵢ) + (n⁻¹ - 2λ αᵢ) ξᵢ) - 2λ b ∑ᵢ αᵢ yᵢ`. -/
theorem softObjective_sub_two_mul_kernelDual (lam : ℝ) (S : ι → X × Bool) (h : H) (b : ℝ)
    (α : ι → ℝ) :
    lam * ‖h‖ ^ 2 + (Fintype.card ι : ℝ)⁻¹ *
        ∑ i, max 0 (1 - labelSign (S i).2 * (h (S i).1 + b)) -
        2 * lam * kernelDual H S α =
      lam * ‖h - kernelExpansion H S α‖ ^ 2 +
        ∑ i, (2 * lam * α i * (labelSign (S i).2 * (h (S i).1 + b) - 1 +
            max 0 (1 - labelSign (S i).2 * (h (S i).1 + b))) +
          ((Fintype.card ι : ℝ)⁻¹ - 2 * lam * α i) *
            max 0 (1 - labelSign (S i).2 * (h (S i).1 + b))) -
        2 * lam * b * ∑ i, α i * labelSign (S i).2 := by
  have hs : ∑ i, (2 * lam * α i * (labelSign (S i).2 * (h (S i).1 + b) - 1 +
        max 0 (1 - labelSign (S i).2 * (h (S i).1 + b))) +
      ((Fintype.card ι : ℝ)⁻¹ - 2 * lam * α i) *
        max 0 (1 - labelSign (S i).2 * (h (S i).1 + b))) =
      2 * lam * ∑ i, α i * (labelSign (S i).2 * h (S i).1) +
        2 * lam * b * ∑ i, α i * labelSign (S i).2 - 2 * lam * ∑ i, α i +
        (Fintype.card ι : ℝ)⁻¹ * ∑ i, max 0 (1 - labelSign (S i).2 * (h (S i).1 + b)) := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hs, norm_sub_sq_real, inner_kernelExpansion, kernelDual_eq_sum_sub_norm_sq]
  ring

/-- **The duality identity.** For `h : H` and `α : ι → ℝ`, with the kernel expansion
`h_α = kernelExpansion H S α`, margins `mᵢ = yᵢ h(xᵢ)` and slacks `ξᵢ = max(0, 1 - mᵢ)`, the
gap between the objective and `2λ` times the dual objective is
`λ ‖h - h_α‖² + ∑ᵢ (2λ αᵢ (mᵢ - 1 + ξᵢ) + (n⁻¹ - 2λ αᵢ) ξᵢ)`. This is the duality identity
with offset `softObjective_sub_two_mul_kernelDual` at offset `0`. -/
theorem svmObjective_sub_two_mul_kernelDual (lam : ℝ) (S : ι → X × Bool) (h : H)
    (α : ι → ℝ) :
    svmObjective H lam S h - 2 * lam * kernelDual H S α =
      lam * ‖h - kernelExpansion H S α‖ ^ 2 +
        ∑ i, (2 * lam * α i * (labelSign (S i).2 * h (S i).1 - 1 +
            max 0 (1 - labelSign (S i).2 * h (S i).1)) +
          ((Fintype.card ι : ℝ)⁻¹ - 2 * lam * α i) *
            max 0 (1 - labelSign (S i).2 * h (S i).1)) := by
  have e := softObjective_sub_two_mul_kernelDual lam S h 0 α
  simp only [add_zero, mul_zero, zero_mul, sub_zero] at e
  rw [svmObjective_def, div_eq_inv_mul, add_comm]
  exact e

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

/-- On the box `[0, (2λn)⁻¹]ⁿ`, the slack terms `2λ αᵢ (mᵢ - 1 + ξᵢ) + (n⁻¹ - 2λ αᵢ) ξᵢ` of the
duality identity, with `ξᵢ = max(0, 1 - mᵢ)`, have a nonnegative sum for all margins `m`. -/
theorem sum_slack_terms_nonneg (m : ι → ℝ) {α : ι → ℝ}
    (hα : α ∈ Icc 0 fun _ ↦ (2 * lam * Fintype.card ι)⁻¹) :
    0 ≤ ∑ i, (2 * lam * α i * (m i - 1 + max 0 (1 - m i)) +
      ((Fintype.card ι : ℝ)⁻¹ - 2 * lam * α i) * max 0 (1 - m i)) := by
  refine Finset.sum_nonneg fun i _ ↦ ?_
  have hi := mul_mem_Icc_inv_of_mem_Icc_mul_inv (Nat.cast_nonneg _) ⟨hα.1 i, hα.2 i⟩
  refine add_nonneg (mul_nonneg hi.1 ?_) (mul_nonneg (sub_nonneg.2 hi.2) (le_max_left _ _))
  linarith [le_max_right 0 (1 - m i)]

/-- **Complementary slackness in the duality identity.** For `λ > 0` and `α` in the box
`[0, C]ⁿ`, `C = (2λn)⁻¹`, the sum of the slack terms `2λ αᵢ (mᵢ - 1 + ξᵢ) + (n⁻¹ - 2λ αᵢ) ξᵢ`,
with `ξᵢ = max(0, 1 - mᵢ)`, vanishes (equivalently, every one of these summands vanishes)
exactly when the margins satisfy `mᵢ ≤ 1` where `αᵢ > 0` and `mᵢ ≥ 1` where `αᵢ < C`. -/
theorem sum_slack_terms_eq_zero_iff (hlam : 0 < lam) (m : ι → ℝ) {α : ι → ℝ}
    (hα : α ∈ Icc 0 fun _ ↦ (2 * lam * Fintype.card ι)⁻¹) :
    ∑ i, (2 * lam * α i * (m i - 1 + max 0 (1 - m i)) +
      ((Fintype.card ι : ℝ)⁻¹ - 2 * lam * α i) * max 0 (1 - m i)) = 0 ↔
      ∀ i, (0 < α i → m i ≤ 1) ∧ (α i < (2 * lam * Fintype.card ι)⁻¹ → 1 ≤ m i) := by
  have hw : ∀ i, 2 * lam * α i ∈ Icc 0 (Fintype.card ι : ℝ)⁻¹ := fun i ↦
    mul_mem_Icc_inv_of_mem_Icc_mul_inv (Nat.cast_nonneg _) ⟨hα.1 i, hα.2 i⟩
  have h₁ : ∀ i, 0 ≤ m i - 1 + max 0 (1 - m i) := fun i ↦ by
    linarith [le_max_right 0 (1 - m i)]
  refine ⟨fun hz i ↦ ?_, fun hm ↦ Finset.sum_eq_zero fun i _ ↦ ?_⟩
  · -- Each summand is a sum of two nonnegative products, so both products vanish.
    have h0 := (add_eq_zero_iff_of_nonneg_left (mul_nonneg (hw i).1 (h₁ i))
      (mul_nonneg (sub_nonneg.2 (hw i).2) (le_max_left _ _))).1
      ((Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ add_nonneg (mul_nonneg (hw i).1 (h₁ i))
        (mul_nonneg (sub_nonneg.2 (hw i).2) (le_max_left _ _))).1 hz i (Finset.mem_univ _))
    refine ⟨fun hpos ↦ ?_, fun hlt ↦ ?_⟩
    · have h0 := h0.1
      rw [mul_eq_zero, or_iff_right (by positivity)] at h0
      linarith [le_max_left 0 (1 - m i)]
    · have h0 := h0.2
      have hlt' : 2 * lam * α i < (Fintype.card ι : ℝ)⁻¹ := by
        rwa [← lt_inv_mul_iff₀ (by positivity : 0 < 2 * lam), ← mul_inv]
      rw [mul_eq_zero, or_iff_right (sub_ne_zero.2 hlt'.ne')] at h0
      linarith [le_max_right 0 (1 - m i)]
  · -- The first product vanishes where `αᵢ = 0` or `mᵢ ≤ 1`, the second where `mᵢ ≥ 1` or
    -- `αᵢ = C`.
    have e₁ : 2 * lam * α i * (m i - 1 + max 0 (1 - m i)) = 0 := by
      rcases (hα.1 i).eq_or_lt with h0 | h0
      · rw [← h0, Pi.zero_apply, mul_zero, zero_mul]
      · rw [max_eq_right (by linarith [(hm i).1 h0])]
        ring
    have e₂ : ((Fintype.card ι : ℝ)⁻¹ - 2 * lam * α i) * max 0 (1 - m i) = 0 := by
      rcases (hα.2 i).lt_or_eq with hlt | heq
      · rw [max_eq_left (by linarith [(hm i).2 hlt]), mul_zero]
      · rw [heq, mul_inv, mul_inv_cancel_left₀ (by positivity), sub_self, zero_mul]
    rw [e₁, e₂, add_zero]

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
  have := svmObjective_sub_two_mul_kernelDual lam S h α
  have := sum_slack_terms_nonneg (fun i ↦ labelSign (S i).2 * h (S i).1) hα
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

/-- Moving a dual point along a direction `d` changes the dual objective by a concave quadratic
in the step. -/
theorem kernelDual_add_smul (S : ι → X × Bool) (α d : ι → ℝ) (t : ℝ) :
    kernelDual H S (α + t • d) = kernelDual H S α +
      t * ∑ i, d i * (1 - labelSign (S i).2 * kernelExpansion H S α (S i).1) -
        t ^ 2 * ‖kernelExpansion H S d‖ ^ 2 / 2 := by
  rw [kernelDual_eq_add_sum_sub_norm_sq S α, add_sub_cancel_left, map_smul, norm_smul,
    Real.norm_eq_abs, mul_pow, sq_abs, Finset.mul_sum]
  congr 2
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_sub_cancel_left]
  ring

/-- Moving one coordinate of a dual point changes the dual objective by a concave quadratic in
the step. -/
theorem kernelDual_add_single (S : ι → X × Bool) [DecidableEq ι] (α : ι → ℝ) (i : ι) (t : ℝ) :
    kernelDual H S (α + Pi.single i t) = kernelDual H S α +
      (1 - labelSign (S i).2 * kernelExpansion H S α (S i).1) * t -
        t ^ 2 * ‖RKHS.kerFun H (S i).1 1‖ ^ 2 / 2 := by
  have h := kernelDual_add_smul (H := H) S α (Pi.single i 1) t
  rw [← Pi.single_smul', smul_eq_mul, mul_one] at h
  simpa [kernelExpansion_single, Pi.single_apply, norm_smul, mul_pow, abs_labelSign,
    mul_comm t] using h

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

/-- The dual objective is continuous. -/
theorem continuous_kernelDual (S : ι → X × Bool) : Continuous (kernelDual H S) := by
  unfold kernelDual
  fun_prop

/-- For `C ≥ 0`, the dual objective has a maximizer on the box `[0, C]ⁿ`. -/
theorem exists_isMaxOn_kernelDual {C : ℝ} (hC : 0 ≤ C) (S : ι → X × Bool) :
    ∃ α ∈ Icc (0 : ι → ℝ) (fun _ ↦ C), IsMaxOn (kernelDual H S) (Icc 0 fun _ ↦ C) α := by
  exact isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 fun _ ↦ hC)
    (continuous_kernelDual S).continuousOn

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

/-- For every `λ`, the machine satisfies `‖svm H λ S‖ √λ ≤ 1`, so its norm is at most `λ^(-1/2)`
for `λ > 0`; for `λ ≤ 0` the left side is `0`, as `√λ = 0`. -/
theorem norm_svm_mul_sqrt_le_one (S : ι → X × Bool) : ‖svm H lam S‖ * √lam ≤ 1 := by
  rcases le_or_gt lam 0 with hlam | hlam
  · rw [Real.sqrt_eq_zero'.2 hlam, mul_zero]
    exact zero_le_one
  refine (pow_le_one_iff_of_nonneg (by positivity) two_ne_zero).1 ?_
  rw [mul_pow, Real.sq_sqrt hlam.le, mul_comm]
  exact mul_norm_svm_sq_le_one S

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
