/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Ring.ULift
public import Mathlib.RingTheory.FiniteType

/-!
# Finite type ring homomorphisms and universe lifts

The universe lift `f.ulift : ULift R →+* ULift S` of a ring homomorphism of finite type is of
finite type: it is `f` composed on both sides with the ring isomorphisms `ULift.ringEquiv`. For
instance, the spectrum of a finitely generated algebra, lifted to a higher universe, stays locally
of finite type over the lifted base.
-/

public section

universe u₁ u₂

/-- The universe lift of a ring homomorphism of finite type is of finite type. -/
theorem RingHom.FiniteType.ulift {R S : Type*} [CommRing R] [CommRing S] {f : R →+* S}
    (hf : f.FiniteType) : (f.ulift : ULift.{u₁} R →+* ULift.{u₂} S).FiniteType :=
  -- `RingHom.ulift f` is defined as `f` conjugated by the ring isomorphisms `ULift.ringEquiv`.
  (RingHom.FiniteType.of_surjective _ ULift.ringEquiv.symm.surjective).comp
    (hf.comp (RingHom.FiniteType.of_surjective _ ULift.ringEquiv.surjective))
