/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.GradedAlgebra.Homogeneous.Submodule
import Mathlib.Algebra.Module.BigOperators

/-!
# Homogeneous submodules as right submodules

Let `M` be a graded module over a base semiring which also carries a right action of a graded
algebra `A`, that is, an action of `Aᵐᵒᵖ`. A homogeneous submodule of `M` over the base semiring is
stable under this action as soon as homogeneous elements of `A` send its homogeneous elements into
it, and it is then a right `A`-submodule, `Submodule.IsHomogeneous.toRightSubmodule`. This is how
submodules cut out by conditions on homogeneous components, such as the truncations of a
differential graded module, become right submodules. The action need not be compatible with the
grading of `M`.

## Main definitions

* `Submodule.IsHomogeneous.toRightSubmodule`: a homogeneous submodule which is stable under the
  action of homogeneous elements on homogeneous elements, as a right submodule.

## Main results

* `Submodule.IsHomogeneous.op_smul_mem`: such a submodule is stable under the action of all
  elements.
* `Submodule.IsHomogeneous.isHomogeneous_toRightSubmodule`: the right submodule is homogeneous.
-/

public section

open DirectSum MulOpposite

namespace Submodule.IsHomogeneous

variable {ιA ιM σA σM R A M : Type*} [DecidableEq ιA] [DecidableEq ιM] [Semiring R] [Semiring A]
  [AddCommMonoid M] [Module R M] [Module Aᵐᵒᵖ M] [SetLike σA A] [AddSubmonoidClass σA A]
  [SetLike σM M] [AddSubmonoidClass σM M] (𝒜 : ιA → σA) [Decomposition 𝒜] {ℳ : ιM → σM}
  [Decomposition ℳ] {P Q : Submodule R M} (hP : P.IsHomogeneous ℳ) (hQ : Q.IsHomogeneous ℳ)
  (hPs : ∀ e, ∀ a ∈ 𝒜 e, ∀ p, ∀ x ∈ ℳ p, x ∈ P → op a • x ∈ P)
  (hQs : ∀ e, ∀ a ∈ 𝒜 e, ∀ p, ∀ x ∈ ℳ p, x ∈ Q → op a • x ∈ Q)

variable {𝒜} in
include hP hPs in
/-- A homogeneous submodule is stable under the right action of an algebra as soon as homogeneous
elements of the algebra send its homogeneous elements into it. -/
theorem op_smul_mem (a : A) {x : M} (hx : x ∈ P) : op a • x ∈ P := by
  classical
  rw [← sum_support_decompose 𝒜 a, ← sum_support_decompose ℳ x, Finset.op_sum, Finset.sum_smul]
  refine sum_mem fun e _ ↦ ?_
  rw [Finset.smul_sum]
  exact sum_mem fun p _ ↦ hPs e _ (SetLike.coe_mem _) p _ (SetLike.coe_mem _) (hP p hx)

/-- A homogeneous submodule, as a right submodule over an algebra whose homogeneous elements send
its homogeneous elements into it. -/
def toRightSubmodule : Submodule Aᵐᵒᵖ M where
  carrier := P
  add_mem' := P.add_mem
  zero_mem' := P.zero_mem
  smul_mem' a x hx := by
    rw [SetLike.mem_coe] at hx ⊢
    rw [← op_unop a]
    exact hP.op_smul_mem hPs a.unop hx

/-- The elements of `toRightSubmodule` are those of the original submodule. -/
@[simp]
theorem mem_toRightSubmodule {x : M} : x ∈ hP.toRightSubmodule 𝒜 hPs ↔ x ∈ P :=
  Iff.rfl

/-- The right submodule carried by a homogeneous submodule is homogeneous. -/
theorem isHomogeneous_toRightSubmodule : (hP.toRightSubmodule 𝒜 hPs).IsHomogeneous ℳ :=
  fun p _ hx ↦ (hP.mem_toRightSubmodule 𝒜 hPs).2 (hP p ((hP.mem_toRightSubmodule 𝒜 hPs).1 hx))

/-- The passage to right submodules preserves and reflects inclusions. -/
@[simp]
theorem toRightSubmodule_le_toRightSubmodule :
    hP.toRightSubmodule 𝒜 hPs ≤ hQ.toRightSubmodule 𝒜 hQs ↔ P ≤ Q :=
  Iff.rfl

end Submodule.IsHomogeneous
