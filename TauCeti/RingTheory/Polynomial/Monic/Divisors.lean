/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Monic
import Mathlib.RingTheory.Polynomial.UniqueFactorization

/-!
# Monic divisors of a polynomial

Over a commutative domain, a nonzero polynomial has only finitely many monic divisors
(`Polynomial.finite_setOf_monic_dvd`).
-/

public section

namespace Polynomial

/-- Over a commutative domain, a nonzero polynomial has only finitely many monic divisors. Over a
unique factorization domain this is Mathlib's `Polynomial.fintypeSubtypeMonicDvd`. -/
theorem finite_setOf_monic_dvd {R : Type*} [CommRing R] [IsDomain R] {p : R[X]} (hp : p ≠ 0) :
    {q : R[X] | q.Monic ∧ q ∣ p}.Finite := by
  let f := algebraMap R (FractionRing R)
  have hf : Function.Injective f := IsFractionRing.injective R (FractionRing R)
  have := fintypeSubtypeMonicDvd (p.map f) ((Polynomial.map_ne_zero_iff hf).mpr hp)
  exact Set.Finite.of_injOn (t := {q : (FractionRing R)[X] | q.Monic ∧ q ∣ p.map f})
    (fun _ hq ↦ ⟨hq.1.map f, Polynomial.map_dvd f hq.2⟩) (map_injective f hf).injOn
    (Set.finite_def.mpr ⟨this⟩)

end Polynomial
