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

/-- The zero ideal is a left heredity ideal of every ring. -/
@[simp]
theorem isLeftHeredity_bot : (⊥ : TwoSidedIdeal A).IsLeftHeredity where
  idempotent := by simp
  projective := by
    refine Module.Projective.of_split (⊥ : TwoSidedIdeal A).subtype 0 ?_
    exact LinearMap.ext fun x ↦ Subtype.ext (by simpa using ((mem_bot A).mp x.property).symm)
  radical := by simp

/-- The unit ideal is left heredity precisely when the ring has zero radical. -/
@[simp]
theorem isLeftHeredity_top_iff :
    (⊤ : TwoSidedIdeal A).IsLeftHeredity ↔ Ring.jacobson A = ⊥ := by
  refine ⟨fun h ↦ by simpa using h.radical, fun h ↦ ⟨by simp, ?_, by simp [h]⟩⟩
  let E := LinearEquiv.ofBijective (⊤ : TwoSidedIdeal A).subtype
    ⟨subtype_injective _, fun a ↦ ⟨⟨a, mem_top A⟩, rfl⟩⟩
  exact Module.Projective.of_equiv' E.symm

end TwoSidedIdeal
