/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Spectrum.Prime.Topology

/-!
# Irreducible components of a closed subset of a prime spectrum

The correspondence between irreducible components and minimal primes over an ideal
can be read off from the vanishing ideal of a subset of its zero locus. This is the
relative version of `PrimeSpectrum.vanishingIdeal_mem_minimalPrimes`.
-/

public section

namespace PrimeSpectrum

open Topology

/-- The closure of `C` in `Y = V(I)` is an irreducible component of `Y` if and only if
the vanishing ideal of its image in the ambient spectrum is minimal over `I`. -/
theorem vanishingIdeal_image_mem_minimalPrimes_iff {R : Type*} [CommSemiring R]
    {I : Ideal R} {Y : Set (PrimeSpectrum R)} (hY : zeroLocus (I : Set R) = Y) {C : Set Y} :
    vanishingIdeal (Subtype.val '' C) ∈ I.minimalPrimes ↔ closure C ∈ irreducibleComponents Y := by
  subst Y
  have he := (isClosed_zeroLocus (I : Set R)).isClosedEmbedding_subtypeVal
  rw [← vanishingIdeal_closure, he.closure_image_eq]
  have hprime {D : Set (zeroLocus (I : Set R))} (hD : IsIrreducible D) :
      (vanishingIdeal (Subtype.val '' D)).IsPrime ∧ I ≤ vanishingIdeal (Subtype.val '' D) :=
    ⟨isIrreducible_iff_vanishingIdeal_isPrime.mp (hD.image _ continuous_subtypeVal.continuousOn),
      (subset_zeroLocus_iff_le_vanishingIdeal _ _).mp (Subtype.coe_image_subset _ _)⟩
  constructor
  · intro h
    have hirr := isIrreducible_iff_vanishingIdeal_isPrime.mpr h.isPrime
    rw [isIrreducible_iff_irreducibleSpace,
      ← (he.isEmbedding.homeomorphImage _).irreducibleSpace_iff,
      ← isIrreducible_iff_irreducibleSpace] at hirr
    refine ⟨hirr, fun D hD hCD ↦ ?_⟩
    rw [← Set.image_subset_image_iff he.injective, vanishingIdeal_anti_mono_iff
      (he.isClosedMap _ isClosed_closure)]
    exact h.2 (hprime hD) (vanishingIdeal_anti_mono (Set.image_mono hCD))
  · intro h
    refine ⟨hprime h.1, ?_⟩
    rintro P ⟨hP, hIP⟩ hle
    -- The closure of this point of V(I) contains the component, so they coincide.
    let p : zeroLocus (I : Set R) := ⟨⟨P, hP⟩, hIP⟩
    have hsub : closure C ⊆ closure {p} := by
      intro q hq
      rw [← specializes_iff_mem_closure, subtype_specializes_iff, ← le_iff_specializes]
      exact hle.trans (iInf₂_le q.val (Set.mem_image_of_mem _ hq))
    have hp := h.2 isIrreducible_singleton.closure hsub (subset_closure (Set.mem_singleton p))
    exact iInf₂_le p.val (Set.mem_image_of_mem _ hp)

end PrimeSpectrum
