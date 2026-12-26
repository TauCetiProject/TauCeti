/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.IntegralClosure.AbsolutelyIntegrallyClosed
import Mathlib.Algebra.Group.Irreducible.Lemmas
import Mathlib.RingTheory.Noetherian.UniqueFactorizationDomain

/-!
# Noetherian absolutely integrally closed domains

An absolutely integrally closed domain is Noetherian only when it is a field. Every element of an
absolutely integrally closed ring is a square, so such a ring has no irreducible elements, while
in a Noetherian domain every nonzero non-unit has an irreducible factor.

Consequently the integral closure of a ring `R` in an absolutely integrally closed domain `L`,
such as an algebraically closed field, into which `R` maps injectively, is Noetherian exactly when
`R` is a field. For `R = ℤ` and `L` an algebraic closure of `ℚ` this says that the ring of all
algebraic integers is not Noetherian: in it `(2) ⊊ (√2) ⊊ (√√2) ⊊ ⋯` is a strictly increasing
chain of principal ideals.

## Main statements

* `TauCeti.IsAbsolutelyIntegrallyClosed.isNoetherianRing_iff_isField`: an absolutely integrally
  closed domain is Noetherian if and only if it is a field.
* `TauCeti.isNoetherianRing_integralClosure_iff_isField`: the integral closure of `R` in an
  absolutely integrally closed domain into which `R` maps injectively is Noetherian if and only if
  `R` is a field.
-/

public section

namespace TauCeti

variable {A : Type*} [CommRing A]

/-- An absolutely integrally closed domain is Noetherian if and only if it is a field. -/
theorem IsAbsolutelyIntegrallyClosed.isNoetherianRing_iff_isField [IsDomain A]
    [IsAbsolutelyIntegrallyClosed A] : IsNoetherianRing A ↔ IsField A := by
  refine ⟨fun _ ↦ by_contra fun hA ↦ ?_, fun hA ↦ ?_⟩
  · -- a nonzero non-unit has an irreducible factor `p`, but `p` is a square
    obtain ⟨a, ha, hu⟩ := Ring.exists_not_isUnit_of_not_isField hA
    obtain ⟨p, hp, -⟩ := WfDvdMonoid.exists_irreducible_factor hu ha
    obtain ⟨q, hq⟩ := exists_pow_nat_eq p two_pos
    exact hp.not_isSquare ⟨q, by rw [← hq, sq]⟩
  · let := hA.toField
    infer_instance

variable (R L : Type*) [CommRing R] [CommRing L] [IsDomain L] [IsAbsolutelyIntegrallyClosed L]
  [Algebra R L] [FaithfulSMul R L]

/-- The integral closure of `R` in an absolutely integrally closed domain `L`, for instance an
algebraically closed field, into which `R` maps injectively, is Noetherian if and only if `R` is a
field. In particular the ring of all algebraic integers is not Noetherian. -/
theorem isNoetherianRing_integralClosure_iff_isField :
    IsNoetherianRing (integralClosure R L) ↔ IsField R :=
  have : FaithfulSMul R (integralClosure R L) := .tower_bot R _ L
  IsAbsolutelyIntegrallyClosed.isNoetherianRing_iff_isField.trans
    (Algebra.IsIntegral.isField_iff_isField (FaithfulSMul.algebraMap_injective R _)).symm

end TauCeti
