/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.Basic
import TauCeti.RingTheory.DedekindDomain.SInteger.Basic

/-!
# Reciprocals integral outside a set of places

The diagonal reciprocal of a nonzero element of a Dedekind domain is `S`-integral precisely
when `S` contains all height-one primes dividing its denominator. Thus a level can be
inverted away from any set containing its prime support.
-/

public section

namespace IsDedekindDomain.FiniteAdeleRing

variable {R K : Type*} [CommRing R] [IsDedekindDomain R] [Field K] [Algebra R K]
  [IsFractionRing R K]

/-- The diagonal reciprocal of `a ≠ 0` is integral outside `S` exactly when every height-one
prime containing `a` belongs to `S`. -/
theorem algebraMap_inv_mem_sIntegralAdeles_iff {a : R} (ha : a ≠ 0)
    {S : Set (HeightOneSpectrum R)} :
    algebraMap K (FiniteAdeleRing R K) (algebraMap R K a)⁻¹ ∈ sIntegralAdeles R K S ↔
      {v : HeightOneSpectrum R | a ∈ v.asIdeal} ⊆ S := by
  rw [algebraMap_mem_sIntegralAdeles_iff, Set.mem_integer_iff]
  have hv (v : HeightOneSpectrum R) :
      v.valuation K (algebraMap R K a)⁻¹ ≤ 1 ↔ a ∉ v.asIdeal := by
    simpa only [map_one, one_div] using
      v.valuation_div_le_one_iff K 1 ha (fun _ ↦ v.asIdeal.ne_top_iff_one.mp v.isPrime.ne_top)
  simp only [hv, Set.subset_def, Set.mem_ofPred_eq]
  exact ⟨fun h v hmem ↦ by_contra fun hvS ↦ h v hvS hmem,
    fun h v hvS hmem ↦ hvS (h v hmem)⟩

end IsDedekindDomain.FiniteAdeleRing
