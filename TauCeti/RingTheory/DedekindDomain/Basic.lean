/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.DedekindDomain.Basic

/-!
# Dedekind domains and ring isomorphisms

Being a Dedekind domain is invariant under ring isomorphisms
(`IsDedekindDomain.of_ringEquiv`), as each of its conditions is: being a domain, being Noetherian,
having Krull dimension at most one and being integrally closed. This transports the Dedekind
property of a ring of integers `𝓞 K` to an explicit model of it, such as `ℤ[√d]`.

It follows that the image of a Dedekind domain under a ring map to a domain is a Dedekind domain
(`RingHom.isDedekindDomain_range`): the kernel is a prime ideal, so the image is isomorphic to
the domain itself when the kernel is zero, and is a field otherwise.
-/

public section

/-- A ring isomorphic to a Dedekind domain is a Dedekind domain. -/
theorem IsDedekindDomain.of_ringEquiv {R A : Type*} [CommRing R] [CommRing A]
    [IsDedekindDomain R] (e : R ≃+* A) : IsDedekindDomain A := by
  have := e.symm.toMulEquiv.isDomain
  have := isNoetherianRing_of_ringEquiv R e
  have := Ring.DimensionLEOne.of_ringEquiv e.symm
  exact (isDedekindDomain_iff A (FractionRing A)).2 ⟨inferInstance, inferInstance, inferInstance,
    (isIntegrallyClosed_iff _).1 (IsIntegrallyClosed.of_equiv e)⟩

/-- The image of a Dedekind domain under a ring map to a domain is a Dedekind domain: the kernel
is a prime ideal, so the image is isomorphic to the domain when the kernel is zero, and is a field
otherwise. -/
theorem RingHom.isDedekindDomain_range {R S : Type*} [CommRing R] [IsDedekindDomain R]
    [CommRing S] [IsDomain S] (f : R →+* S) : IsDedekindDomain f.range := by
  by_cases h : RingHom.ker f = ⊥
  · exact .of_ringEquiv
      ((RingEquiv.quotientBot R).symm.trans ((Ideal.quotEquivOfEq h).symm.trans
        f.quotientKerEquivRange))
  · -- The kernel is a nonzero prime ideal, hence maximal, so the image is a field.
    have := Ring.DimensionLEOne.maximalOfPrime h (RingHom.ker_isPrime f)
    let := Ideal.Quotient.field (RingHom.ker f)
    exact .of_ringEquiv f.quotientKerEquivRange
