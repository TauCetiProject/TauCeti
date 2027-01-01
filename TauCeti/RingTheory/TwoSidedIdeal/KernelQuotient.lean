/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Congruence.Hom
public import Mathlib.RingTheory.TwoSidedIdeal.Kernel

/-!
# The first isomorphism theorem for two-sided ideals

A surjective algebra homomorphism `f : A →ₐ[R] B` whose kernel is the two-sided ideal `I` induces
an isomorphism from the quotient of `A` by the congruence relation of `I` to `B`. This is the form
needed to present a noncommutative algebra by generators and relations, where `I` is given as a
span and its equality with the kernel is a theorem.

## Main definitions

* `TwoSidedIdeal.quotientAlgEquivOfKerEq`: the isomorphism `I.ringCon.Quotient ≃ₐ[R] B` induced by
  a surjective algebra homomorphism `f` with kernel `I`. It sends the class of `a` to `f a`
  (`TwoSidedIdeal.quotientAlgEquivOfKerEq_mk`), and its inverse sends `f a` to the class of `a`
  (`TwoSidedIdeal.quotientAlgEquivOfKerEq_symm_apply`).
-/

public section

namespace TwoSidedIdeal

variable {R A B : Type*} [CommSemiring R] [Ring A] [Algebra R A] [Semiring B] [Algebra R B]
  {f : A →ₐ[R] B} {I : TwoSidedIdeal A}

/-- **First isomorphism theorem** for two-sided ideals: a surjective algebra homomorphism with
kernel `I` induces an isomorphism from the quotient by `I` to its codomain. -/
noncomputable def quotientAlgEquivOfKerEq (hker : ker f = I) (hf : Function.Surjective f) :
    I.ringCon.Quotient ≃ₐ[R] B :=
  have hcon : I.ringCon = (RingCon.ker (f : A →+* B)).comap (AlgEquiv.refl : A ≃ₐ[R] A) := by
    ext a b
    simp [← hker]
  (RingCon.congrₐ R .refl hcon).trans <| (RingCon.quotientKerEquivRangeₐ f).trans <|
    (Subalgebra.equivOfEq _ _ ((AlgHom.range_eq_top f).2 hf)).trans Subalgebra.topEquiv

/-- On representatives, `quotientAlgEquivOfKerEq` is the original homomorphism. -/
@[simp]
theorem quotientAlgEquivOfKerEq_mk (hker : ker f = I) (hf : Function.Surjective f) (a : A) :
    quotientAlgEquivOfKerEq hker hf (a : I.ringCon.Quotient) = f a := by
  simp [quotientAlgEquivOfKerEq]

/-- The inverse of `quotientAlgEquivOfKerEq` sends `f a` to the class of `a`. -/
@[simp]
theorem quotientAlgEquivOfKerEq_symm_apply (hker : ker f = I) (hf : Function.Surjective f)
    (a : A) : (quotientAlgEquivOfKerEq hker hf).symm (f a) = (a : I.ringCon.Quotient) :=
  (AlgEquiv.symm_apply_eq _).2 (quotientAlgEquivOfKerEq_mk hker hf a).symm

end TwoSidedIdeal
