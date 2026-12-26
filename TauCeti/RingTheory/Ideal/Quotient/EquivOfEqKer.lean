/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# The quotient by an ideal equal to the kernel of a surjection

For a surjective ring homomorphism `f : R →+* S` and an ideal `I` equal to its kernel, for instance
one given by generators, this file states the first isomorphism theorem in the form `R ⧸ I ≃+* S`
(`RingHom.quotientEquivOfEqKer`), with its values on classes and those of its inverse. Mathlib's
`RingHom.quotientKerEquivOfSurjective` is the case where `I` is `RingHom.ker f` itself.
-/

public section

namespace RingHom

variable {R S : Type*} [Ring R] [Semiring S] {f : R →+* S} {I : Ideal R} [I.IsTwoSided]
  (hf : Function.Surjective f) (hI : I = RingHom.ker f)

/-- The first isomorphism theorem for a surjective ring homomorphism `f : R →+* S`, for an ideal `I`
equal to the kernel of `f`. This is `RingHom.quotientKerEquivOfSurjective` after a change of
ideal. -/
noncomputable def quotientEquivOfEqKer : R ⧸ I ≃+* S :=
  (Ideal.quotEquivOfEq hI).trans (quotientKerEquivOfSurjective hf)

/-- The isomorphism `R ⧸ I ≃+* S` sends the class of `r` to `f r`. -/
@[simp]
theorem quotientEquivOfEqKer_mk (r : R) :
    quotientEquivOfEqKer hf hI (Ideal.Quotient.mk I r) = f r := by
  rw [quotientEquivOfEqKer, RingEquiv.trans_apply, Ideal.quotEquivOfEq_mk,
    quotientKerEquivOfSurjective_apply_mk]

/-- The inverse of `R ⧸ I ≃+* S` sends `f r` to the class of `r`. -/
@[simp]
theorem quotientEquivOfEqKer_symm_apply (r : R) :
    (quotientEquivOfEqKer hf hI).symm (f r) = Ideal.Quotient.mk I r :=
  (RingEquiv.symm_apply_eq _).2 (quotientEquivOfEqKer_mk hf hI r).symm

end RingHom
