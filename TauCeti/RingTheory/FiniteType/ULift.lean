/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Ring.ULift
public import Mathlib.RingTheory.FiniteType
import TauCeti.Algebra.Algebra.ULift

/-!
# Finite type ring homomorphisms and universe lifts

The universe lift `f.ulift : ULift R →+* ULift S` of a ring homomorphism of finite type is of
finite type: it is `f` composed on both sides with the ring isomorphisms `ULift.ringEquiv`. For
instance, the spectrum of a finitely generated algebra, lifted to a higher universe, stays locally
of finite type over the lifted base.

Conversely, a finitely generated algebra over the universe lift of `R` is the universe lift of a
quotient of a polynomial ring over `R`
(`Algebra.FiniteType.exists_uliftMvPolynomialQuotient_algEquiv`).
-/

public section

universe v u₁ u₂

/-- The universe lift of a ring homomorphism of finite type is of finite type. -/
theorem RingHom.FiniteType.ulift {R S : Type*} [CommRing R] [CommRing S] {f : R →+* S}
    (hf : f.FiniteType) : (f.ulift : ULift.{u₁} R →+* ULift.{u₂} S).FiniteType :=
  -- `RingHom.ulift f` is defined as `f` conjugated by the ring isomorphisms `ULift.ringEquiv`.
  (RingHom.FiniteType.of_surjective _ ULift.ringEquiv.symm.surjective).comp
    (hf.comp (RingHom.FiniteType.of_surjective _ ULift.ringEquiv.surjective))

section

attribute [local instance] ULift.algebra'

/-- A finitely generated algebra over the universe lift of `R` is the universe lift of a quotient of
a polynomial ring over `R` in finitely many variables. -/
theorem Algebra.FiniteType.exists_uliftMvPolynomialQuotient_algEquiv {R : Type v} [CommRing R]
    (A : Type*) [CommRing A] [Algebra (ULift.{u₁} R) A] [Algebra.FiniteType (ULift.{u₁} R) A] :
    ∃ (n : ℕ) (I : Ideal (MvPolynomial (Fin n) R)),
      Nonempty (ULift.{u₂} (MvPolynomial (Fin n) R ⧸ I) ≃ₐ[ULift.{u₁} R] A) := by
  obtain ⟨n, p, hp⟩ := (Algebra.FiniteType.iff_quotient_mvPolynomial'' (R := ULift.{u₁} R)
    (S := A)).mp inferInstance
  let q : MvPolynomial (Fin n) R →+* A :=
    p.toRingHom.comp (MvPolynomial.map ULift.ringEquiv.{v, u₁}.symm.toRingHom)
  have hq : Function.Surjective q := hp.comp
    (MvPolynomial.map_surjective _ ULift.ringEquiv.{v, u₁}.symm.surjective)
  let e : ULift.{u₂} (MvPolynomial (Fin n) R ⧸ RingHom.ker q) ≃+* A :=
    ULift.ringEquiv.trans (RingHom.quotientKerEquivOfSurjective hq)
  have he (x : MvPolynomial (Fin n) R) : e (ULift.up (Ideal.Quotient.mk _ x)) = q x :=
    -- `ULift.ringEquiv` is by definition `ULift.down` on elements.
    RingHom.quotientKerEquivOfSurjective_apply_mk hq x
  have hq_C (r : R) : q (MvPolynomial.C r) = algebraMap (ULift.{u₁} R) A (ULift.up r) := by
    have h : MvPolynomial.map ULift.ringEquiv.{v, u₁}.symm.toRingHom (MvPolynomial.C r) =
        (MvPolynomial.C (ULift.up r) : MvPolynomial (Fin n) (ULift.{u₁} R)) :=
      -- `ULift.ringEquiv.symm` is by definition `ULift.up` on elements.
      MvPolynomial.map_C _ _
    rw [RingHom.comp_apply, h, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.algHom_C]
  refine ⟨n, RingHom.ker q, ⟨AlgEquiv.ofCommutes e fun c ↦ ?_⟩⟩
  rw [ULift.algebraMap_ulift, RingHom.ulift_apply, ← Ideal.Quotient.mk_algebraMap,
    MvPolynomial.algebraMap_eq, he, hq_C]

end
