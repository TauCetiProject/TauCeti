/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Evaluating the first isomorphism theorem for algebras on a class

Mathlib's first isomorphism theorem for an algebra homomorphism `f : A →ₐ[R] B`,
`Ideal.quotientKerEquivRange f : (A ⧸ RingHom.ker f) ≃ₐ[R] f.range`, is a change of ideal followed
by `Ideal.quotientKerAlgEquivOfSurjective`, and Mathlib states no evaluation rule for it. This file
records that it sends the class of `a` to `f a`, so that users need not unfold the definition. It
is the ring-theoretic counterpart of `TauCeti.QuotientGroup.quotientKerEquivRange_apply_mk`, and
belongs beside the definition in Mathlib.

For a surjective `f` whose kernel is known to be an ideal `I`, the change of ideal and the
isomorphism combine to `A ⧸ I ≃ₐ[R] B`, again sending the class of `a` to `f a`.

## Main definitions

* `TauCeti.Ideal.quotientAlgEquivOfKerEq`: the isomorphism `A ⧸ I ≃ₐ[R] B` for a surjective
  `f : A →ₐ[R] B` with kernel `I`.

## Main statements

* `TauCeti.Ideal.quotientKerEquivRange_apply_mk`: the isomorphism sends the class of `a` to `f a`.
* `TauCeti.Ideal.quotientAlgEquivOfKerEq_mk`: so does the isomorphism for a surjective `f`.
* `TauCeti.Ideal.quotientAlgEquivOfKerEq_symm_apply`: its inverse sends `f a` to the class of `a`.
-/

public section

namespace TauCeti.Ideal

variable {R A B : Type*} [CommSemiring R] [Ring A] [Algebra R A] [Semiring B] [Algebra R B]
  (f : A →ₐ[R] B)

/-- The first isomorphism theorem for algebras onto the range sends the class of `a` to `f a`. -/
@[simp]
theorem quotientKerEquivRange_apply_mk (a : A) :
    _root_.Ideal.quotientKerEquivRange f (_root_.Ideal.Quotient.mk (RingHom.ker (f : A →+* B)) a) =
      ⟨f a, a, rfl⟩ :=
  (rfl)

/-- The first isomorphism theorem for a surjective algebra homomorphism whose kernel is known to be
the ideal `I`. -/
noncomputable def quotientAlgEquivOfKerEq {f : A →ₐ[R] B} (hf : Function.Surjective f)
    {I : _root_.Ideal A} [I.IsTwoSided] (hI : RingHom.ker (f : A →+* B) = I) : (A ⧸ I) ≃ₐ[R] B :=
  (_root_.Ideal.quotientEquivAlgOfEq R hI.symm).trans
    (_root_.Ideal.quotientKerAlgEquivOfSurjective hf)

/-- The isomorphism `quotientAlgEquivOfKerEq` sends the class of `a` to `f a`. -/
@[simp]
theorem quotientAlgEquivOfKerEq_mk {f : A →ₐ[R] B} (hf : Function.Surjective f)
    {I : _root_.Ideal A} [I.IsTwoSided] (hI : RingHom.ker (f : A →+* B) = I) (a : A) :
    quotientAlgEquivOfKerEq hf hI (_root_.Ideal.Quotient.mk I a) = f a := by
  rw [quotientAlgEquivOfKerEq, AlgEquiv.trans_apply, _root_.Ideal.quotientEquivAlgOfEq_mk]
  exact _root_.Ideal.quotientKerAlgEquivOfSurjective_mk _ a

/-- The inverse of `quotientAlgEquivOfKerEq` sends `f a` to the class of `a`. -/
@[simp]
theorem quotientAlgEquivOfKerEq_symm_apply {f : A →ₐ[R] B} (hf : Function.Surjective f)
    {I : _root_.Ideal A} [I.IsTwoSided] (hI : RingHom.ker (f : A →+* B) = I) (a : A) :
    (quotientAlgEquivOfKerEq hf hI).symm (f a) = _root_.Ideal.Quotient.mk I a :=
  (AlgEquiv.symm_apply_eq _).2 (quotientAlgEquivOfKerEq_mk hf hI a).symm

end TauCeti.Ideal

namespace AlgHom

/-- A surjective algebra homomorphism from a quotient factors through the quotient by
an enlarged ideal and an algebra equivalence. -/
theorem exists_eq_comp_factorₐ {R A B : Type*} [CommSemiring R] [CommRing A] [Semiring B]
    [Algebra R A] [Algebra R B] {L : Ideal A} (g : A ⧸ L →ₐ[R] B)
    (hg : Function.Surjective g) :
    ∃ (K : Ideal A) (h : L ≤ K) (e : (A ⧸ K) ≃ₐ[R] B),
      g = e.toAlgHom.comp (Ideal.Quotient.factorₐ R h) := by
  let ψ := g.comp (Ideal.Quotient.mkₐ R L)
  have hψ : Function.Surjective ψ := hg.comp (Ideal.Quotient.mk_surjective (I := L))
  have h : L ≤ RingHom.ker ψ.toRingHom := by
    intro p hp
    rw [RingHom.mem_ker]
    simp [ψ, Ideal.Quotient.eq_zero_iff_mem.mpr hp]
  let e := Ideal.quotientKerAlgEquivOfSurjective hψ
  refine ⟨RingHom.ker ψ.toRingHom, h, e, AlgHom.ext fun q ↦ ?_⟩
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective q
  rw [AlgHom.comp_apply, Ideal.Quotient.factorₐ_apply, Ideal.Quotient.factor_mk]
  have he : g (Ideal.Quotient.mk L p) = e (Ideal.Quotient.mk (RingHom.ker ψ.toRingHom) p) := by
    simpa only [ψ, AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk] using!
      (Ideal.quotientKerAlgEquivOfSurjective_mk hψ p).symm
  exact he.trans (AlgEquiv.toAlgHom_apply e _).symm

end AlgHom
