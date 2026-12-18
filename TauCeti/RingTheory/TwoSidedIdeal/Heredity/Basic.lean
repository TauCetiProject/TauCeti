/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Projective
public import Mathlib.RingTheory.Jacobson.Radical
public import Mathlib.RingTheory.TwoSidedIdeal.Operations

/-!
# Left heredity ideals

We use two-sided ideals so that the quotient by a heredity ideal is a ring. Products
are taken on the underlying left ideals. The right-handed condition on `J` is
`J.op.IsLeftHeredity`.

## References

* V. Dlab and C. M. Ringel, *A construction for quasi-hereditary algebras*,
  Compositio Math. 70 (1989), p. 164, §4 (with projectivity on the right).
-/

public section

variable {A : Type*} [Ring A]

/-- A left heredity ideal is idempotent, projective as a left module and satisfies
`J (rad A) J = 0`. -/
structure TwoSidedIdeal.IsLeftHeredity (J : TwoSidedIdeal A) : Prop where
  /-- The ideal is idempotent. -/
  idempotent : J.asIdeal * J.asIdeal = J.asIdeal
  /-- The ideal is projective on the left. -/
  projective : Module.Projective A J
  /-- The radical vanishes between two copies of the ideal. -/
  radical : J.asIdeal * Ring.jacobson A * J.asIdeal = ⊥

namespace TwoSidedIdeal

/-- The left module of a two-sided ideal agrees with its underlying left ideal. -/
def asIdealLinearEquiv (J : TwoSidedIdeal A) : J ≃ₗ[A] J.asIdeal where
  toFun x := ⟨x.val, mem_asIdeal.mpr x.property⟩
  invFun x := ⟨x.val, mem_asIdeal.mp x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The zero ideal is a left heredity ideal of every ring. -/
@[simp]
theorem isLeftHeredity_bot : (⊥ : TwoSidedIdeal A).IsLeftHeredity where
  idempotent := by simp
  projective := by
    have : Module.Projective A ↥(asIdeal (⊥ : TwoSidedIdeal A)) := by
      rw [bot_asIdeal]
      infer_instance
    exact Module.Projective.of_equiv' (asIdealLinearEquiv (⊥ : TwoSidedIdeal A)).symm
  radical := by simp

/-- The unit ideal is left heredity precisely when the ring has zero radical. -/
@[simp]
theorem isLeftHeredity_top_iff :
    (⊤ : TwoSidedIdeal A).IsLeftHeredity ↔ Ring.jacobson A = ⊥ := by
  refine ⟨fun h ↦ by simpa using h.radical, fun h ↦ ⟨by simp, ?_, by simp [h]⟩⟩
  have : Module.Projective A ↥(asIdeal (⊤ : TwoSidedIdeal A)) := by
    rw [top_asIdeal]
    exact Module.Projective.of_equiv' (Submodule.topEquiv (R := A) (M := A)).symm
  exact Module.Projective.of_equiv' (asIdealLinearEquiv (⊤ : TwoSidedIdeal A)).symm

end TwoSidedIdeal
