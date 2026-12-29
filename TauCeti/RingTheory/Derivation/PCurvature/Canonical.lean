/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Connection.Canonical
public import TauCeti.RingTheory.Derivation.PCurvature.Basic
public import TauCeti.RingTheory.Derivation.PCurvature.Nilpotent

/-!
# Vanishing `p`-curvature of the canonical connection

Let `K → A` be a ring homomorphism whose image is killed by `KaehlerDifferential.D R A`. In
exponential characteristic `p`, the canonical connection on `A ⊗[K] N` has vanishing `p`-curvature,
because its horizontal sections `1 ⊗ n` span `A ⊗[K] N`. When `p` is prime (so `(p : A) = 0`), one
may take
`K = TauCeti.frobeniusImage R A p`, on which every derivation vanishes
(`TauCeti.apply_eq_zero_of_mem_frobeniusImage`); this is the connection which Cartier descent
attaches to a `frobeniusImage R A p`-module; that `N` is recovered as its horizontal sections is
not proved here.

## Main results

* `TauCeti.ModuleConnection.pCurvature_canonical`: the canonical connection on `A ⊗[K] N` has
  vanishing `p`-curvature.
* `TauCeti.ModuleConnection.isNilpotentPCurvature_canonical`: the canonical connection on `A ⊗[K] N`
  has nilpotent `p`-curvature of exponent `≤ 1`.

## References

* N. M. Katz, *Nilpotent connections and the monodromy theorem*, Theorem 5.1.
  <https://www.numdam.org/item/PMIHES_1970__39__175_0/>
-/

public section

namespace TauCeti.ModuleConnection

variable {R A K : Type*} [CommRing R] [CommRing A] [Algebra R A] [CommSemiring K] [Algebra K A]
  (hd : ∀ k : K, KaehlerDifferential.D R A (algebraMap K A k) = 0)
  (N : Type*) [AddCommMonoid N] [Module K N]

/-- The canonical connection on `A ⊗[K] N` has vanishing `p`-curvature. -/
@[simp]
theorem pCurvature_canonical (p : ℕ) [ExpChar A p] (D : Derivation R A A) :
    (canonical (KaehlerDifferential.D R A) hd N).pCurvature p D = 0 :=
  pCurvature_eq_zero_of_span_eq_top _ p D (span_setOf_canonical_eq_zero_eq_top _ hd N)

/-- The canonical connection on `A ⊗[K] N` has nilpotent `p`-curvature of exponent `≤ 1`. -/
theorem isNilpotentPCurvature_canonical (p : ℕ) [ExpChar A p] :
    (canonical (KaehlerDifferential.D R A) hd N).IsNilpotentPCurvature p 1 :=
  (isNilpotentPCurvature_one_iff _ p).mpr (pCurvature_canonical hd N p)

end TauCeti.ModuleConnection
