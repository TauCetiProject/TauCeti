/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Artinian.Module
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.Idempotents
public import Mathlib.RingTheory.Jacobson.Semiprimary
public import TauCeti.RingTheory.Jacobson.Semilocal

/-!
# Semiperfect rings

A ring is **semiperfect** when it is semilocal (`TauCeti.IsSemilocalRing`: its radical quotient
`R ⧸ Ring.jacobson R` is a semisimple ring) and idempotents lift modulo the radical. This is the
hypothesis under which projective covers of finitely generated modules exist, and it is the
property of a finite-dimensional algebra that
`TauCeti/Algebra/Module/ProjectiveCover/Existence.lean` uses in its sharper, nilpotent form.

Idempotents lift along `R ↠ R ⧸ Ring.jacobson R` as soon as every element of the radical is
nilpotent, by Mathlib's `exists_isIdempotentElem_eq_of_ker_isNilpotent`, so a semilocal ring with
nil radical is semiperfect
(`TauCeti.IsSemiperfectRing.of_forall_isNilpotent`).
Mathlib packages the neighbouring notion, `IsSemiprimaryRing`: the radical is *nilpotent* and the
radical quotient is semisimple. Nilpotence of the radical makes its elements nil, so a semiprimary
ring is semiperfect (`TauCeti.IsSemiperfectRing.of_isSemiprimaryRing`). In particular a ring that
is finite over an Artinian ring acting compatibly with its multiplication — such as a
finite-dimensional algebra over a field — being itself an Artinian ring, is semiprimary and hence
semiperfect (`TauCeti.IsSemiperfectRing.of_finite`).

Bass' characterization — `R` is semiperfect exactly when every finitely generated `R`-module has a
projective cover — is not proved here. The existence half of it over a semiprimary ring, in the
stronger form that covers *every* module, is
`TauCeti.exists_isProjectiveCover`.

## Main definitions

* `TauCeti.IsSemiperfectRing`: the ring is semilocal and idempotents lift modulo the radical.

## Main results

* `TauCeti.IsSemiperfectRing.of_forall_isNilpotent`: a semilocal ring whose radical consists of
  nilpotent elements is semiperfect.
* `TauCeti.IsSemiperfectRing.of_isSemiprimaryRing`: a semiprimary ring is semiperfect.
* `TauCeti.IsSemiperfectRing.of_finite`: a ring finite over an Artinian ring, such as a
  finite-dimensional algebra over a field, is semiperfect.
* `TauCeti.isSemiperfectRing_mulOpposite_iff` and `TauCeti.IsSemiperfectRing.mulOpposite`:
  semiperfectness is left-right symmetric, since idempotents of the two radical quotients
  correspond.

## References

See T. Y. Lam, *A First Course in Noncommutative Rings*, §23-24, and Chapter 8, introduction,
p. 345, for the left-right symmetry.
-/

public section

namespace TauCeti

universe u v

variable (R : Type u) [Ring R]

/-- A ring is **semiperfect** if it is semilocal, that is, its quotient by the Jacobson radical
is a semisimple ring, and every idempotent of that quotient is the class of an idempotent of the
ring (Lam, Definition (23.1), p. 346). -/
class IsSemiperfectRing : Prop extends IsSemilocalRing R where
  /-- Idempotents lift modulo the Jacobson radical. -/
  exists_isIdempotentElem_eq (e : R ⧸ Ring.jacobson R) (he : IsIdempotentElem e) :
    ∃ f : R, IsIdempotentElem f ∧ Ideal.Quotient.mk (Ring.jacobson R) f = e

/-- **A semilocal ring with nil radical is semiperfect**: idempotents lift modulo a radical all of
whose elements are nilpotent. -/
theorem IsSemiperfectRing.of_forall_isNilpotent [IsSemilocalRing R]
    (h : ∀ x ∈ Ring.jacobson R, IsNilpotent x) : IsSemiperfectRing R where
  exists_isIdempotentElem_eq e he :=
    exists_isIdempotentElem_eq_of_ker_isNilpotent (Ideal.Quotient.mk (Ring.jacobson R))
      (fun x hx => h x (by rwa [Ideal.mk_ker] at hx)) e
      (RingHom.mem_range.mpr (Ideal.Quotient.mk_surjective e)) he

/-- **A semiprimary ring is semiperfect.** -/
instance IsSemiperfectRing.of_isSemiprimaryRing [IsSemiprimaryRing R] : IsSemiperfectRing R :=
  .of_forall_isNilpotent R fun x hx => by
    obtain ⟨n, hn⟩ := IsSemiprimaryRing.isNilpotent (R := R)
    exact ⟨n, by simpa [hn] using Ideal.pow_mem_pow hx n⟩

/-- **A ring finite over an Artinian ring is semiperfect**, for an Artinian ring `K` acting on `A`
compatibly with its multiplication; for instance, a finite-dimensional algebra over a field is
semiperfect. -/
theorem IsSemiperfectRing.of_finite (K : Type v) [Ring K] [IsArtinianRing K] (A : Type u) [Ring A]
    [Module K A] [IsScalarTower K A A] [Module.Finite K A] : IsSemiperfectRing A :=
  have : IsArtinianRing A := .of_finite K A
  inferInstance

section MulOpposite

open MulOpposite

/-- **Semiperfectness is left-right symmetric** (Lam, Chapter 8, introduction, p. 345): the radical
quotients of `R` and `Rᵐᵒᵖ` are opposite rings, and an idempotent lifts in one exactly when its
opposite lifts in the other. -/
@[simp]
theorem isSemiperfectRing_mulOpposite_iff : IsSemiperfectRing Rᵐᵒᵖ ↔ IsSemiperfectRing R := by
  let e := Ring.quotientJacobsonMulOppositeRingEquiv R
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  -- Multiplication in `Rᵐᵒᵖ` is defined through `op` and `unop`, so applying either to `x * x = x`
  -- transports idempotence.
  · have := (isSemilocalRing_mulOpposite_iff R).mp h.toIsSemilocalRing
    refine ⟨fun x hx ↦ ?_⟩
    have hx' : IsIdempotentElem (op x) := congrArg op hx
    obtain ⟨f, hf, hfx⟩ := h.exists_isIdempotentElem_eq (e.symm (op x)) (hx'.map e.symm)
    refine ⟨f.unop, congrArg unop hf, op_injective ?_⟩
    rw [← Ring.quotientJacobsonMulOppositeRingEquiv_mk, op_unop, hfx, RingEquiv.apply_symm_apply]
  · refine ⟨fun x hx ↦ ?_⟩
    have hx' : IsIdempotentElem (e x).unop := congrArg unop (hx.map e)
    obtain ⟨f, hf, hfx⟩ := h.exists_isIdempotentElem_eq (e x).unop hx'
    refine ⟨op f, congrArg op hf, e.injective ?_⟩
    rw [Ring.quotientJacobsonMulOppositeRingEquiv_mk, hfx, op_unop]

/-- The opposite of a semiperfect ring is semiperfect. -/
instance IsSemiperfectRing.mulOpposite [IsSemiperfectRing R] : IsSemiperfectRing Rᵐᵒᵖ :=
  (isSemiperfectRing_mulOpposite_iff R).mpr ‹_›

end MulOpposite

end TauCeti
