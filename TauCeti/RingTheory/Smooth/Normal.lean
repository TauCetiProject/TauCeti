/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.LocalProperties.IntegrallyClosed
public import Mathlib.RingTheory.RingHom.Smooth
public import Mathlib.RingTheory.RingHom.StandardSmooth
import Mathlib.RingTheory.Smooth.StandardSmoothOfFree
import TauCeti.RingTheory.Etale.Normal
import TauCeti.RingTheory.Localization.Normal
import TauCeti.RingTheory.MvPolynomial.IntegrallyClosed

/-!
# Normality of smooth algebras

A smooth algebra over a normal ring, that is, a ring whose localizations at primes are integrally
closed domains, is normal: locally it is étale over a polynomial ring, and polynomial rings and
étale algebras over a normal ring are normal.

## Main results

* `RingHom.IsStandardSmooth.forall_isDomain_and_isIntegrallyClosed`: a standard smooth algebra over
  a normal ring is normal.
* `RingHom.Smooth.forall_isDomain_and_isIntegrallyClosed`: a smooth algebra over a normal ring is
  normal.
* `TauCeti.Algebra.Smooth.isIntegrallyClosed`: a smooth domain over an integrally closed domain is
  integrally closed.

## References

* [Stacks Project, Lemma 10.163.9](https://stacks.math.columbia.edu/tag/033C).
-/

public section

variable {R S : Type*} [CommRing R] [CommRing S] {f : R →+* S}

/-- **A standard smooth algebra over a normal ring is normal**, where a ring is normal if its
localizations at primes are integrally closed domains. This is the standard smooth case of
`RingHom.Smooth.forall_isDomain_and_isIntegrallyClosed`. -/
theorem RingHom.IsStandardSmooth.forall_isDomain_and_isIntegrallyClosed
    (hf : f.IsStandardSmooth)
    (hR : ∀ (p : Ideal R) [p.IsPrime],
      IsDomain (Localization.AtPrime p) ∧ IsIntegrallyClosed (Localization.AtPrime p))
    (q : Ideal S) [q.IsPrime] :
    IsDomain (Localization.AtPrime q) ∧ IsIntegrallyClosed (Localization.AtPrime q) := by
  obtain ⟨n, g, -, hg⟩ := hf.exists_etale_mvPolynomial
  let := g.toAlgebra
  have : Algebra.Etale (MvPolynomial (Fin n) R) S := hg
  exact TauCeti.Algebra.Etale.forall_isDomain_and_isIntegrallyClosed (A := MvPolynomial (Fin n) R)
    (fun Q _ ↦ TauCeti.MvPolynomial.forall_isDomain_and_isIntegrallyClosed hR Q) q

/-- **A smooth algebra over a normal ring is normal**, where a ring is normal if its localizations
at primes are integrally closed domains. Stacks, Lemma 10.163.9 (033C). -/
@[stacks 033C "smooth case"]
theorem RingHom.Smooth.forall_isDomain_and_isIntegrallyClosed (hf : f.Smooth)
    (hR : ∀ (p : Ideal R) [p.IsPrime],
      IsDomain (Localization.AtPrime p) ∧ IsIntegrallyClosed (Localization.AtPrime p))
    (q : Ideal S) [q.IsPrime] :
    IsDomain (Localization.AtPrime q) ∧ IsIntegrallyClosed (Localization.AtPrime q) := by
  algebraize [f]
  -- Some `S_g` with `g ∉ q` is standard smooth, and `S_q` is a localization of it at a prime.
  obtain ⟨g, hgq, hg⟩ := Algebra.IsSmoothAt.exists_notMem_isStandardSmooth R q
  obtain ⟨P, _, -, ⟨e⟩⟩ := IsLocalization.exists_algEquiv_localization_atPrime
    (Submonoid.powers g) (Localization.Away g) (Localization.AtPrime q) q
    ((Ideal.disjoint_powers_iff_notMem_of_isPrime g).mpr hgq)
  obtain ⟨_, _⟩ :=
    (RingHom.isStandardSmooth_algebraMap.mpr hg).forall_isDomain_and_isIntegrallyClosed hR P
  exact ⟨e.toMulEquiv.isDomain _, IsIntegrallyClosed.of_equiv e.symm.toRingEquiv⟩

/-- **A smooth domain over an integrally closed domain is integrally closed.** This is
`RingHom.Smooth.forall_isDomain_and_isIntegrallyClosed` for domains. -/
theorem TauCeti.Algebra.Smooth.isIntegrallyClosed (R S : Type*) [CommRing R] [CommRing S]
    [Algebra R S] [Algebra.Smooth R S] [IsDomain R] [IsIntegrallyClosed R] [IsDomain S] :
    IsIntegrallyClosed S :=
  .of_localization_maximal fun q _ _ ↦
    ((RingHom.smooth_algebraMap.mpr ‹_›).forall_isDomain_and_isIntegrallyClosed
      (TauCeti.forall_isDomain_and_isIntegrallyClosed_of_isIntegrallyClosed R) q).2
