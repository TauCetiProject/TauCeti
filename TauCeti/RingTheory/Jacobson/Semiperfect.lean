/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Artinian.Module
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.Idempotents
public import TauCeti.RingTheory.Jacobson.Semilocal

/-!
# Semiperfect rings

A ring is **semiperfect** when it is semilocal and idempotents lift modulo the radical. This is
the hypothesis under which projective covers of finitely generated modules exist.

Mathlib packages the neighbouring notion, `IsSemiprimaryRing`: the radical is *nilpotent* and the
radical quotient is semisimple. Nilpotence of the radical makes its elements nil, so idempotents
lift along `R ↠ R ⧸ Ring.jacobson R` by Mathlib's
`exists_isIdempotentElem_eq_of_ker_isNilpotent`; a semiprimary ring is therefore semiperfect
(`TauCeti.IsSemiperfectRing.of_isSemiprimaryRing`). In particular a ring that is finite over an
Artinian ring acting compatibly with its multiplication — such as a finite-dimensional algebra over
a field — being itself an Artinian ring, is semiprimary and hence semiperfect
(`TauCeti.IsSemiperfectRing.of_finite`).

The characterization by covers of finitely generated modules is in
`TauCeti/Algebra/Module/ProjectiveCover/Semiperfect.lean`. Over a left perfect ring,
`TauCeti.exists_isProjectiveCover` supplies a cover of every module.

## Main definitions

* `TauCeti.IsSemiperfectRing`: the radical quotient is semisimple and idempotents lift modulo the
  radical.

## Main results

* `TauCeti.IsSemiperfectRing.of_isSemiprimaryRing`: a semiprimary ring is semiperfect.
* `TauCeti.IsSemiperfectRing.of_finite`: a ring finite over an Artinian ring, such as a
  finite-dimensional algebra over a field, is semiperfect.

## References

See T. Y. Lam, *A First Course in Noncommutative Rings*, §23-24.
-/

public section

namespace TauCeti

universe u v

variable (R : Type u) [Ring R]

/-- A ring is **semiperfect** if its quotient by the Jacobson radical is a semisimple ring and
every idempotent of that quotient is the class of an idempotent of the ring. -/
class IsSemiperfectRing : Prop extends IsSemilocalRing R where
  /-- Idempotents lift modulo the Jacobson radical. -/
  exists_isIdempotentElem_eq (e : R ⧸ Ring.jacobson R) (he : IsIdempotentElem e) :
    ∃ f : R, IsIdempotentElem f ∧ Ideal.Quotient.mk (Ring.jacobson R) f = e

/-- A semilocal ring with nil Jacobson radical is semiperfect. -/
theorem IsSemiperfectRing.of_forall_isNilpotent_mem_jacobson [IsSemilocalRing R]
    (h : ∀ x ∈ Ring.jacobson R, IsNilpotent x) : IsSemiperfectRing R where
  toIsSemilocalRing := inferInstance
  exists_isIdempotentElem_eq e he :=
    exists_isIdempotentElem_eq_of_ker_isNilpotent (Ideal.Quotient.mk (Ring.jacobson R))
      (fun x hx ↦ h x (Ideal.mk_ker (I := Ring.jacobson R) ▸ hx)) e
      (RingHom.mem_range.mpr (Ideal.Quotient.mk_surjective e)) he

/-- **A semiprimary ring is semiperfect.** -/
instance IsSemiperfectRing.of_isSemiprimaryRing [IsSemiprimaryRing R] : IsSemiperfectRing R := by
  apply IsSemiperfectRing.of_forall_isNilpotent_mem_jacobson
  intro x hx
  obtain ⟨n, hn⟩ := IsSemiprimaryRing.isNilpotent (R := R)
  exact ⟨n, by simpa [hn] using Ideal.pow_mem_pow hx n⟩

/-- **A ring finite over an Artinian ring is semiperfect**, for an Artinian ring `K` acting on `A`
compatibly with its multiplication; for instance, a finite-dimensional algebra over a field is
semiperfect. -/
theorem IsSemiperfectRing.of_finite (K : Type v) [Ring K] [IsArtinianRing K] (A : Type u) [Ring A]
    [Module K A] [IsScalarTower K A A] [Module.Finite K A] : IsSemiperfectRing A :=
  have : IsArtinianRing A := .of_finite K A
  inferInstance

end TauCeti
