/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Spectrum.Prime.Topology

/-!
# Density of families of affine points

A family of points with values in a domain is Zariski dense if evaluation on the
family detects zero.
-/

public section

namespace PrimeSpectrum

/-- A family of homomorphisms to a domain gives a dense family of prime kernels if the
only element vanishing at every homomorphism is zero. -/
theorem denseRange_comap_bot_of_forall_map_eq_zero
    {ι R K : Type*} [CommRing R] [CommRing K] [IsDomain K] (f : ι → R →+* K)
    (h : ∀ a : R, (∀ i, f i a = 0) → a = 0) :
    DenseRange (fun i ↦ comap (f i) (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum K)) := by
  let x (i : ι) : PrimeSpectrum R := comap (f i) ⟨⊥, Ideal.isPrime_bot⟩
  have hvan : vanishingIdeal (Set.range x) = ⊥ := by
    refine le_antisymm (fun a ha ↦ Ideal.mem_bot.mpr (h a fun i ↦ ?_)) bot_le
    have hm := (mem_vanishingIdeal _ _).mp ha (x i) (Set.mem_range_self i)
    simpa [x, Ideal.mem_comap] using hm
  exact dense_iff_closure_eq.mpr (by
    rw [← zeroLocus_vanishingIdeal_eq_closure, hvan, zeroLocus_bot])

end PrimeSpectrum
