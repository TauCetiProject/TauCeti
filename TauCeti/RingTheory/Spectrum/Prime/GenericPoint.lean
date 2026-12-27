/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.RingTheory.Ideal.Height
public import Mathlib.RingTheory.Spectrum.Prime.Topology

import Mathlib.Order.SuccPred.ENat
import Mathlib.RingTheory.KrullDimension.Zero
import Mathlib.RingTheory.Valuation.ValuationRing

/-!
# Openness of the generic point

The openness criterion for a valuation domain only requires comparability of prime ideals.
For a domain that is not a field and whose primes form a chain,
`PrimeSpectrum.isOpen_singleton_bot_iff_exists_height_one` characterizes openness of the
singleton generic point by the existence of a prime of height one.

## References

* Peter Scholze, *Étale cohomology of diamonds*, §2, for the context of pro-constructible subsets.
* Mathlib, `PrimeSpectrum.isTopologicalBasis_basic_opens`, `Ideal.nonempty_minimalPrimes`
  and `Ideal.height_le_iff` for the prime spectrum criterion.
-/

public section

namespace PrimeSpectrum

variable {R : Type*} [CommRing R] [IsDomain R]

/-- In a domain that is not a field and whose prime ideals are totally ordered by inclusion,
the singleton of the generic point is open if and only if a prime of height one exists. -/
theorem isOpen_singleton_bot_iff_exists_height_one (hR : ¬ IsField R)
    (hchain : ∀ p q : PrimeSpectrum R, p ≤ q ∨ q ≤ p) :
    IsOpen ({⊥} : Set (PrimeSpectrum R)) ↔ ∃ p : PrimeSpectrum R, p.asIdeal.height = 1 := by
  constructor
  · intro hopen
    obtain ⟨_, ⟨f, rfl⟩, hf, hsub⟩ :=
      isTopologicalBasis_basic_opens.exists_subset_of_mem_open (Set.mem_singleton ⊥) hopen
    have hf0 : f ∉ (⊥ : Ideal R) := (mem_basicOpen f ⊥).mp hf
    have : Nontrivial (PrimeSpectrum R) :=
      not_subsingleton_iff_nontrivial.mp (subsingleton_iff_isField_of_isReduced.not.mpr hR)
    obtain ⟨x, hx⟩ := exists_ne (⊥ : PrimeSpectrum R)
    have hxf : f ∈ x.asIdeal := by
      by_contra h
      exact hx (hsub ((mem_basicOpen f x).mpr h))
    have hproper := ne_top_of_le_ne_top x.isPrime.ne_top
      ((Ideal.span_singleton_le_iff_mem _).mpr hxf)
    obtain ⟨p, hp⟩ := Ideal.nonempty_minimalPrimes hproper
    have := hp.isPrime
    refine ⟨⟨p, hp.isPrime⟩, le_antisymm ?_ ?_⟩
    · refine (Ideal.height_le_iff (n := 1)).mpr fun q hq hlt => ?_
      have hqf : f ∉ q := fun hx =>
        hlt.not_ge (hp.2 ⟨hq, (Ideal.span_singleton_le_iff_mem _).mpr hx⟩ hlt.le)
      have eq : (⟨q, hq⟩ : PrimeSpectrum R) = ⊥ := hsub ((mem_basicOpen f ⟨q, hq⟩).mpr hqf)
      have hqb : q = ⊥ := congrArg asIdeal eq
      simp [hqb]
    · have hfp : f ∈ p := hp.le (Ideal.mem_span_singleton_self f)
      have hlt : ⊥ < p := bot_lt_iff_ne_bot.mpr fun he => hf0 (he ▸ hfp)
      simpa using Ideal.height_add_one_le_of_lt_of_isPrime hlt
  · rintro ⟨p, hp⟩
    obtain ⟨f, hf, hf0⟩ := Set.not_subset.mp
      (show ¬ (p.asIdeal : Set R) ⊆ (⊥ : Ideal R) from
        fun h => Ideal.ne_bot_of_height_eq_one hp (bot_unique h))
    have he : (basicOpen f : Set (PrimeSpectrum R)) = {⊥} := by
      ext q
      rw [SetLike.mem_coe, mem_basicOpen, Set.mem_singleton_iff]
      constructor
      · intro hq
        have hlt : q < p := lt_of_le_not_ge ((hchain q p).resolve_right (fun h => hq (h hf)))
          (fun h => hq (h hf))
        have hh := (Ideal.height_le_iff (n := 1)).mp hp.le q.asIdeal q.isPrime hlt
        have hzero : q.asIdeal.height = 0 := by
          apply le_antisymm _ bot_le
          exact (ENat.lt_add_one_iff ENat.zero_ne_top).mp (by simpa using hh)
        exact bot_unique ((asIdeal_le_asIdeal q ⊥).mp
          (Ideal.height_eq_zero_iff_eq_bot.mp hzero).le)
      · rintro rfl
        exact hf0
    exact he ▸ (basicOpen f).isOpen

example [ValuationRing R] (hR : ¬ IsField R) :
    IsOpen ({⊥} : Set (PrimeSpectrum R)) ↔ ∃ p : PrimeSpectrum R, p.asIdeal.height = 1 :=
  isOpen_singleton_bot_iff_exists_height_one hR fun p q =>
    (ValuationRing.le_total_ideal R).total p.asIdeal q.asIdeal

example (hR : IsField R) : IsOpen ({⊥} : Set (PrimeSpectrum R)) := by
  have := subsingleton_iff_isField_of_isReduced.mpr hR
  rw [Set.eq_univ_of_forall fun x => Set.mem_singleton_iff.mpr (Subsingleton.elim x ⊥)]
  exact isOpen_univ

end PrimeSpectrum

