/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.RingTheory.Ideal.Height
public import Mathlib.RingTheory.Spectrum.Prime.Topology

import Mathlib.RingTheory.KrullDimension.Zero
import TauCeti.RingTheory.Ideal.Height
import TauCeti.RingTheory.Spectrum.Prime.ValuationRing

/-!
# Openness of the generic point

The openness criterion for a valuation domain only requires comparability of prime ideals.
For a domain that is not a field and whose primes form a chain,
`TauCeti.PrimeSpectrum.isOpen_singleton_bot_iff_exists_height_eq_one` characterizes openness of the
singleton generic point by the existence of a prime of height one.

For every nonfield domain, `TauCeti.PrimeSpectrum.exists_height_eq_one_of_isOpen_singleton_bot`
gives the forward implication. If a height-one prime is comparable with every prime,
`TauCeti.PrimeSpectrum.basicOpen_eq_singleton_bot_of_height_eq_one` shows that the principal
open of each of its nonzero elements is the singleton generic point.

## References

* Peter Scholze, *Étale cohomology of diamonds*, §2, for the context of pro-constructible subsets.
* Mathlib, `PrimeSpectrum.isTopologicalBasis_basic_opens`, `Ideal.exists_minimalPrimes_le`
  and `Ideal.height_le_iff` for the prime spectrum criterion.
-/

public section

open PrimeSpectrum

namespace TauCeti.PrimeSpectrum

variable {R : Type*} [CommRing R] [IsDomain R]

/-- Openness of the generic point in a nonfield domain implies the existence of
a height-one prime, without any comparability hypothesis. -/
theorem exists_height_eq_one_of_isOpen_singleton_bot (hR : ¬ IsField R)
    (hopen : IsOpen ({⊥} : Set (PrimeSpectrum R))) :
    ∃ p : PrimeSpectrum R, p.asIdeal.height = 1 := by
  obtain ⟨_, ⟨f, rfl⟩, hf, hsub⟩ :=
    isTopologicalBasis_basic_opens.exists_subset_of_mem_open (Set.mem_singleton ⊥) hopen
  have hf0 : f ∉ (⊥ : Ideal R) := by
    simpa only [asIdeal_bot] using (mem_basicOpen f ⊥).mp hf
  have : Nontrivial (PrimeSpectrum R) :=
    not_subsingleton_iff_nontrivial.mp (subsingleton_iff_isField_of_isReduced.not.mpr hR)
  obtain ⟨x, hx⟩ := exists_ne (⊥ : PrimeSpectrum R)
  have hxf : f ∈ x.asIdeal := by
    by_contra h
    exact hx (hsub ((mem_basicOpen f x).mpr h))
  obtain ⟨p, hp, _⟩ := Ideal.exists_minimalPrimes_le
    ((Ideal.span_singleton_le_iff_mem _).mpr hxf)
  have := hp.isPrime
  refine ⟨⟨p, hp.isPrime⟩, le_antisymm ?_ ?_⟩
  · refine (Ideal.height_le_iff (n := 1)).mpr fun q hq hlt => ?_
    have hqf : f ∉ q := fun hx =>
      hlt.not_ge (hp.2 ⟨hq, (Ideal.span_singleton_le_iff_mem _).mpr hx⟩ hlt.le)
    have eq : (⟨q, hq⟩ : PrimeSpectrum R) = ⊥ := hsub ((mem_basicOpen f ⟨q, hq⟩).mpr hqf)
    have hqb : q = ⊥ := by
      simpa only [asIdeal_bot] using congrArg asIdeal eq
    simp [hqb]
  · exact Ideal.one_le_height_of_mem_minimalPrimes_span_singleton
      (by simpa [IsDomain.minimalPrimes_eq_singleton_bot] using hf0) hp

/-- If a height-one prime is comparable with every prime, each of its nonzero elements
defines the singleton generic point as a principal open. -/
theorem basicOpen_eq_singleton_bot_of_height_eq_one
    {p : PrimeSpectrum R} (hchain : ∀ q : PrimeSpectrum R, q ≤ p ∨ p ≤ q)
    (hp : p.asIdeal.height = 1) {f : R}
    (hf : f ∈ p.asIdeal) (hf0 : f ∉ (⊥ : Ideal R)) :
    (basicOpen f : Set (PrimeSpectrum R)) = {⊥} := by
  ext q
  rw [SetLike.mem_coe, mem_basicOpen, Set.mem_singleton_iff]
  constructor
  · intro hq
    have hn : ¬ p ≤ q := fun h => hq ((asIdeal_le_asIdeal p q).mpr h hf)
    have hlt : q < p := lt_of_le_not_ge ((hchain q).resolve_right hn) hn
    have hh := (Ideal.height_le_iff (n := 1)).mp hp.le q.asIdeal q.isPrime
      ((asIdeal_lt_asIdeal q p).mpr hlt)
    apply PrimeSpectrum.ext
    simpa only [asIdeal_bot, Nat.cast_one, Order.lt_one_iff,
      Ideal.height_eq_zero_iff_eq_bot] using hh
  · rintro rfl
    simpa only [asIdeal_bot] using hf0

/-- In a domain that is not a field and whose prime ideals are totally ordered by inclusion,
the singleton of the generic point is open if and only if a prime of height one exists. -/
theorem isOpen_singleton_bot_iff_exists_height_eq_one (hR : ¬ IsField R)
    (hchain : ∀ p q : PrimeSpectrum R, p ≤ q ∨ q ≤ p) :
    IsOpen ({⊥} : Set (PrimeSpectrum R)) ↔ ∃ p : PrimeSpectrum R, p.asIdeal.height = 1 := by
  refine ⟨exists_height_eq_one_of_isOpen_singleton_bot hR, ?_⟩
  rintro ⟨p, hp⟩
  obtain ⟨f, hf, hf0⟩ := exists_mem_notMem_of_lt
    (bot_lt_iff_ne_bot.mpr (Ideal.ne_bot_of_height_eq_one hp))
  exact basicOpen_eq_singleton_bot_of_height_eq_one (fun q => hchain q p) hp hf hf0 ▸
    (basicOpen f).isOpen

example [ValuationRing R] (hR : ¬ IsField R) :
    IsOpen ({⊥} : Set (PrimeSpectrum R)) ↔ ∃ p : PrimeSpectrum R, p.asIdeal.height = 1 :=
  isOpen_singleton_bot_iff_exists_height_eq_one hR le_total

example (hR : IsField R) : IsOpen ({⊥} : Set (PrimeSpectrum R)) := by
  have := subsingleton_iff_isField_of_isReduced.mpr hR
  exact isOpen_discrete _

end TauCeti.PrimeSpectrum
