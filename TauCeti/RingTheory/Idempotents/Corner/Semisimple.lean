/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Jacobson.Semiprimary
public import TauCeti.RingTheory.Idempotents.Corner.Jacobson
import Mathlib.RingTheory.SimpleModule.WedderburnArtin
import TauCeti.RingTheory.Idempotents.Hom

/-!
# Semisimple corners

Let `e` be an idempotent of a ring `A`. If the principal left ideal `Ae` is semisimple
as an `A`-module, then the corner `eAe` is a semisimple ring.

For `J = AeA`, the radical condition `J (rad A) J = 0` for a heredity ideal says precisely
that the corner `eAe` has zero Jacobson radical. If `A / rad A` is semisimple, the radical
quotient of `eAe` is a corner of this semisimple ring, so the condition is equivalent to
semisimplicity of `eAe`.
This works in particular over semiprimary rings, without using nilpotence of the radical.

## References

* V. Dlab and C. M. Ringel, *A construction for quasi-hereditary algebras*,
  Compositio Math. 70 (1989), p. 167, proof of Lemma 1.
* N. Gao, S. Koenig and C. Psaroudakis, *Recollements of abelian categories and ideals
  in heredity chains — a recursive approach to quasi-hereditary algebras*,
  arXiv:1804.08848, Remark 2.2.
-/

public section

namespace IsIdempotentElem

variable {A : Type*} [Ring A] {e : A} (he : IsIdempotentElem e)

/-- If the left ideal `Ae` is semisimple, so is the corner `eAe`, since it is the opposite
of the endomorphism ring of the finitely generated module `Ae`. -/
theorem isSemisimpleRing_corner [IsSemisimpleModule A (Ideal.span {e} : Ideal A)] :
    IsSemisimpleRing he.Corner := by
  have := IsSemisimpleRing.moduleEnd A (Ideal.span {e} : Ideal A)
  exact he.endSpanSingletonRingEquiv.isSemisimpleRing

/-- Suppose the image of `e` in the radical quotient generates a semisimple left ideal.
Then the corner `eAe` is semisimple exactly when `J = AeA` satisfies `J (rad A) J = 0`. -/
theorem isSemisimpleRing_corner_iff
    [IsSemisimpleModule (A ⧸ Ring.jacobson A)
      (Ideal.span {Ideal.Quotient.mk (Ring.jacobson A) e} : Ideal (A ⧸ Ring.jacobson A))] :
    IsSemisimpleRing he.Corner ↔
      (TwoSidedIdeal.span {e}).asIdeal * Ring.jacobson A *
        (TwoSidedIdeal.span {e}).asIdeal = ⊥ := by
  rw [← he.jacobson_corner_eq_bot_iff]
  refine ⟨fun _ ↦ IsSemisimpleRing.jacobson_eq_bot _, fun h ↦ ?_⟩
  have := (he.map (Ideal.Quotient.mk (Ring.jacobson A))).isSemisimpleRing_corner
  have := he.cornerQuotientJacobsonEquiv.symm.isSemisimpleRing
  exact ((Ideal.quotEquivOfEq h).trans (RingEquiv.quotientBot _)).isSemisimpleRing

end IsIdempotentElem
