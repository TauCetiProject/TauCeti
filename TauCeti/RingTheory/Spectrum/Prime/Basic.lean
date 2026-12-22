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
from two ideals to finitely many: a point lies on the union of finitely many closed sets `V(I)`
exactly when it lies on one of them, so the generic point of an irreducible component `V(P)` lies
off `V(⋂ C)` for every finite set `C` of primes with `P ∉ C`. Every point also lies on `V(⋂ C)` or
on the zero locus of the intersection of the minimal primes outside `C`. Dually, the zero loci of
two ideals are disjoint exactly when the ideals sum to the whole ring.

## Main results

* `PrimeSpectrum.exists_primeSpectrum_prod_le_and_le`: every ideal of a Noetherian commutative ring
  contains a product of finitely many primes each containing it.
* `PrimeSpectrum.zeroLocus_sInf_of_finite`: the zero locus of the intersection of finitely many
  ideals is the union of their zero loci.
* `PrimeSpectrum.mem_zeroLocus_sInf_iff_of_finite`: its pointwise form.
* `PrimeSpectrum.notMem_zeroLocus_sInf_of_finite`: the generic point of the component `V(P)` of a
  minimal prime `P` lies off the zero locus of the intersection of a finite set of primes that
  does not contain `P`.
* `PrimeSpectrum.mem_zeroLocus_sInf_or`: the zero loci of the intersections of the minimal
  primes on the two sides of a partition cover the spectrum.
* `PrimeSpectrum.disjoint_zeroLocus_iff_sup_eq_top`: two zero loci are disjoint exactly when the
  ideals are comaximal.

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

/-- A point lies on the zero locus of the intersection of finitely many ideals exactly when it
contains one of them. -/
theorem mem_zeroLocus_sInf_iff_of_finite {R : Type*} [CommSemiring R] {C : Set (Ideal R)}
    (hC : C.Finite) (x : PrimeSpectrum R) :
    x ∈ zeroLocus ((sInf C : Ideal R) : Set R) ↔ ∃ I ∈ C, I ≤ x.asIdeal := by
  rw [zeroLocus_sInf_of_finite hC, Set.mem_iUnion₂]
  simp only [mem_zeroLocus, SetLike.coe_subset_coe, exists_prop]

/-- The generic point of the irreducible component `V(P)` of a minimal prime `P` does not lie on
the zero locus of the intersection of a finite set `C` of primes with `P ∉ C`. -/
theorem notMem_zeroLocus_sInf_of_finite {R : Type*} [CommSemiring R] {C : Set (Ideal R)}
    (hC : C.Finite) (hCp : ∀ Q ∈ C, Q.IsPrime) {P : Ideal R} (hP : P ∈ minimalPrimes R)
    (hPC : P ∉ C) : (⟨P, hP.1.1⟩ : PrimeSpectrum R) ∉ zeroLocus ((sInf C : Ideal R) : Set R) := by
  rw [mem_zeroLocus_sInf_iff_of_finite hC]
  rintro ⟨Q, hQ, hQP⟩
  exact hPC (le_antisymm (hP.2 ⟨hCp Q hQ, bot_le⟩ hQP) hQP ▸ hQ)

/-- Every point of the prime spectrum lies on the zero locus of the intersection of a set `C` of
ideals or on that of the minimal primes outside `C`: in particular, the irreducible components on
the two sides of a partition of the minimal primes cover the spectrum. -/
theorem mem_zeroLocus_sInf_or {R : Type*} [CommSemiring R] (C : Set (Ideal R))
    (x : PrimeSpectrum R) :
    x ∈ zeroLocus ((sInf C : Ideal R) : Set R) ∨
      x ∈ zeroLocus ((sInf (minimalPrimes R \ C) : Ideal R) : Set R) := by
  obtain ⟨P, hP, hPx⟩ := Ideal.exists_minimalPrimes_le (J := x.asIdeal) bot_le
  by_cases hPC : P ∈ C
  · exact .inl ((sInf_le hPC).trans hPx)
  · exact .inr ((sInf_le (Set.mem_sdiff_of_mem hP hPC)).trans hPx)

/-- The zero loci of two ideals are disjoint exactly when the ideals are comaximal. -/
theorem disjoint_zeroLocus_iff_sup_eq_top {R : Type*} [CommSemiring R] (I J : Ideal R) :
    Disjoint (zeroLocus (I : Set R)) (zeroLocus (J : Set R)) ↔ I ⊔ J = ⊤ := by
  rw [Set.disjoint_iff_inter_eq_empty, ← zeroLocus_sup, zeroLocus_empty_iff_eq_top]

end PrimeSpectrum
