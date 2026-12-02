/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.Length

/-!
# Length of a quotient ring under a ring isomorphism

A ring isomorphism `A ≃+* A'` carrying an ideal `I` onto `J` identifies the length of `A ⧸ I` as an
`A`-module with the length of `A' ⧸ J` as an `A'`-module. Lengths are computed over different
rings, so this is not an instance of `LinearEquiv.length_eq`; it lets lengths such as
`Ideal.ramificationIdx`, defined on a chosen localization, be computed on an isomorphic local ring.
-/

public section

namespace TauCeti

/-- A ring isomorphism `α : A ≃+* A'` carrying `I` onto `J` preserves the length of the quotient:
`ℓ_A (A ⧸ I) = ℓ_{A'} (A' ⧸ J)`. -/
theorem length_quotient_eq_of_ringEquiv {A A' : Type*} [CommRing A] [CommRing A']
    (α : A ≃+* A') (I : Ideal A) (J : Ideal A') (h : J = I.map (α : A →+* A')) :
    Module.length A (A ⧸ I) = Module.length A' (A' ⧸ J) := by
  let e := Ideal.quotientEquiv I J α h
  -- Both sides are lengths of quotient rings over themselves, which `e` identifies.
  rw [Module.length_eq_of_surjective (R := A ⧸ I) Ideal.Quotient.mk_surjective,
    Module.length_eq_of_surjective (R := A' ⧸ J) Ideal.Quotient.mk_surjective]
  let : Algebra (A ⧸ I) (A' ⧸ J) := e.toRingHom.toAlgebra
  rw [← Module.length_eq_of_surjective (R := A' ⧸ J) (S := A ⧸ I) (M := A' ⧸ J) e.surjective]
  exact (AlgEquiv.ofRingEquiv (f := e) fun _ ↦ rfl).toLinearEquiv.length_eq

end TauCeti
