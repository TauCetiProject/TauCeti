/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Polynomial.GaussLemma
public import TauCeti.RingTheory.Polynomial.Monic.Factorization

/-!
# Factorization of monic polynomials over the fraction field

Gauss's lemma identifies the full multiset of normalized factors before and after extending
scalars.
-/

public section

namespace Polynomial.Monic

open UniqueFactorizationMonoid

variable {R : Type*} [CommRing R] [IsDomain R] [NormalizationMonoid R]
  [UniqueFactorizationMonoid R[X]] [IsIntegrallyClosed R]
  (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K] [DecidableEq K] {P : R[X]}

/-- The monic irreducible factors over the fraction field are exactly the images of the
normalized factors over the integrally closed domain, including multiplicities. -/
theorem normalizedFactors_map_fraction_map (hP : P.Monic) :
    normalizedFactors (P.map (algebraMap R K)) =
      (normalizedFactors P).map (Polynomial.map (algebraMap R K)) := by
  have h := (prod_normalizedFactors hP.ne_zero).map (mapRingHom (algebraMap R K))
  simp only [coe_mapRingHom, Polynomial.map_multiset_prod] at h
  rw [← h.normalizedFactors_eq, normalizedFactors_prod_eq _ (Multiset.forall_mem_map_iff.mpr
    fun f hf ↦
      (hP.monic_of_mem_normalizedFactors hf).irreducible_iff_irreducible_map_fraction_map.mp
        (irreducible_of_normalized_factor f hf)), Multiset.map_map]
  exact Multiset.map_congr rfl fun f hf ↦
    ((hP.monic_of_mem_normalizedFactors hf).map _).normalize_eq_self

end Polynomial.Monic
