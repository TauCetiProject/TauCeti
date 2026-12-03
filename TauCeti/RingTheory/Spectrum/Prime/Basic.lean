/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Spectrum.Prime.Basic

import Mathlib.RingTheory.Ideal.Quotient.Noetherian

/-!
# Prime-product containment and zero loci of finite intersections

Strengthens Mathlib's `PrimeSpectrum.exists_primeSpectrum_prod_le` so that every prime factor in
the product contains the given ideal `α`, and extends Mathlib's `PrimeSpectrum.zeroLocus_inf`
from two ideals to finitely many.

## Main results

* `PrimeSpectrum.exists_primeSpectrum_prod_le_and_le`: every ideal of a Noetherian commutative ring
  contains a product of finitely many primes each containing it.
* `PrimeSpectrum.zeroLocus_sInf_of_finite`: the zero locus of the intersection of finitely many
  ideals is the union of their zero loci.

## Provenance

Adapted and generalized from `New.Variety.exists_primes_over_prod_le` in
`src/Lib/PadicComparison/CrystallineFrobenius.lean` of `grh-lean`
(https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

namespace PrimeSpectrum

/-- In a Noetherian commutative ring, every ideal `α` contains a product of finitely many prime
ideals each containing `α`. -/
theorem exists_primeSpectrum_prod_le_and_le (T : Type*) [CommRing T] [IsNoetherianRing T]
    (α : Ideal T) :
    ∃ Z : Multiset (PrimeSpectrum T),
      (∀ p ∈ Z, α ≤ p.asIdeal) ∧ (Z.map PrimeSpectrum.asIdeal).prod ≤ α := by
  let f : T →+* T ⧸ α := Ideal.Quotient.mk α
  obtain ⟨Z₀, hZ₀⟩ := PrimeSpectrum.exists_primeSpectrum_prod_le (T ⧸ α) ⊥
  refine ⟨Z₀.map fun q ↦ ⟨q.asIdeal.comap f, inferInstance⟩, ?_, ?_⟩
  · intro p hp
    obtain ⟨q, -, rfl⟩ := Multiset.mem_map.mp hp
    exact Ideal.mk_ker.ge.trans (Ideal.ker_le_comap f)
  · refine le_trans (Ideal.le_comap_of_map_le ?_) ((Ideal.comap_mono hZ₀).trans Ideal.mk_ker.le)
    rw [Multiset.map_map]
    refine (map_multiset_prod (Ideal.mapHom f) _).trans_le ?_
    rw [Multiset.map_map]
    exact Multiset.prod_map_le_prod_map _ _ (fun q _ ↦ Ideal.map_comap_le)

/-- The zero locus of the intersection of finitely many ideals is the union of their zero loci:
a prime contains the intersection exactly when it contains one of them. -/
theorem zeroLocus_sInf_of_finite {R : Type*} [CommSemiring R] {C : Set (Ideal R)}
    (hC : C.Finite) : zeroLocus ((sInf C : Ideal R) : Set R) = ⋃ I ∈ C, zeroLocus (I : Set R) := by
  induction C, hC using Set.Finite.induction_on with
  | empty => simp
  | insert _ _ ih => rw [sInf_insert, zeroLocus_inf, ih, Set.biUnion_insert]

end PrimeSpectrum
