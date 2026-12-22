/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.LocalProperties.IntegrallyClosed
public import Mathlib.RingTheory.RingHom.StandardSmooth
import TauCeti.RingTheory.Etale.Normal
import TauCeti.RingTheory.MvPolynomial.IntegrallyClosed

/-!
# Normality of standard smooth algebras

A standard smooth algebra over a normal ring, that is, a ring whose localizations at primes are
integrally closed domains, is normal: it is étale over a polynomial ring, and polynomial rings and
étale algebras over a normal ring are normal.

## Main results

* `RingHom.IsStandardSmooth.forall_isDomain_and_isIntegrallyClosed`: a standard smooth algebra over
  a normal ring is normal.
-/

public section

/-- A standard smooth algebra over a normal ring (one whose localizations at primes are integrally
closed domains) is normal. The standard smooth case of Stacks, Lemma 10.163.9 (033C). -/
@[stacks 033C "standard smooth case"]
theorem RingHom.IsStandardSmooth.forall_isDomain_and_isIntegrallyClosed {R S : Type*} [CommRing R]
    [CommRing S] {f : R →+* S} (hf : f.IsStandardSmooth)
    (hR : ∀ (p : Ideal R) [p.IsPrime],
      IsDomain (Localization.AtPrime p) ∧ IsIntegrallyClosed (Localization.AtPrime p))
    (q : Ideal S) [q.IsPrime] :
    IsDomain (Localization.AtPrime q) ∧ IsIntegrallyClosed (Localization.AtPrime q) := by
  obtain ⟨n, g, -, hg⟩ := hf.exists_etale_mvPolynomial
  let := g.toAlgebra
  have : Algebra.Etale (MvPolynomial (Fin n) R) S := hg
  exact TauCeti.Algebra.Etale.forall_isDomain_and_isIntegrallyClosed (A := MvPolynomial (Fin n) R)
    (fun Q _ ↦ TauCeti.MvPolynomial.forall_isDomain_and_isIntegrallyClosed hR Q) q
