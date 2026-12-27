/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Ring.Action.Basic
public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
import TauCeti.RingTheory.MvPolynomial.Symmetric.Elementary

/-!
# Elementary symmetric functions of an orbit

For a finite group `G` acting on a commutative semiring `R` and `a : R`, the elementary symmetric
functions `eₙ(g • a : g ∈ G)` of the orbit multiset are fixed by `G`, since each `g` permutes the
orbit. When `a` itself is fixed they are binomial multiples `(|G| choose n) aⁿ`. These are the
coefficients of Mathlib's orbit polynomial `MulSemiringAction.charpoly`, up to sign; isolating
one of them, rather than the whole product, is what averages an element into the invariants when
`|G|` is not invertible.

## Main results

* `TauCeti.smul_esymm_map_univ_smul`: `eₙ` of the orbit of `a` is fixed by `G`.
* `TauCeti.esymm_map_univ_smul_of_forall_smul_eq`: for a fixed `a`, `eₙ` of its orbit is
  `(|G| choose n) aⁿ`.
-/

public section

namespace TauCeti

/-- The elementary symmetric functions of an orbit are invariant: each `g` permutes the orbit. -/
theorem smul_esymm_map_univ_smul {G R : Type*} [Group G] [Fintype G] [CommSemiring R]
    [MulSemiringAction G R] (g : G) (a : R) (n : ℕ) :
    g • (Finset.univ.val.map fun h : G ↦ h • a).esymm n =
      (Finset.univ.val.map fun h : G ↦ h • a).esymm n := by
  rw [← MulSemiringAction.toRingHom_apply, ← Multiset.esymm_map, Multiset.map_map]
  conv_rhs => rw [← Multiset.map_univ_val_equiv (Equiv.mulLeft g), Multiset.map_map]
  congr 2
  funext h
  simp [mul_smul]

/-- The elementary symmetric functions of the orbit of a fixed element `a`, the multiset of `|G|`
copies of `a`, are the binomial multiples `(|G| choose n) aⁿ`. This uses no axiom of the action. -/
theorem esymm_map_univ_smul_of_forall_smul_eq {G R : Type*} [Fintype G] [CommSemiring R]
    [SMul G R] {a : R} (ha : ∀ g : G, g • a = a) (n : ℕ) :
    (Finset.univ.val.map fun h : G ↦ h • a).esymm n = (Fintype.card G).choose n * a ^ n := by
  rw [funext ha, Multiset.map_const', Finset.card_val, Finset.card_univ, Multiset.esymm_replicate]

end TauCeti
