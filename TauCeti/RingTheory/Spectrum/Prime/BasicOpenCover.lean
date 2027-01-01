/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Spectrum.Prime.Topology

/-!
# Basic open covers of a prime spectrum

For an open cover `V` of the prime spectrum of a commutative ring `A`, the elements `a` of `A`
whose basic open `D(a)` lies in a member of `V` generate the unit ideal. So finitely many basic
opens `D(aₖ)`, each inside a member of `V`, cover `Spec A`, with `aₖ` generating the unit ideal.

Conversely, for any generating family, each prime lifts to a prime in one of the localizations.

If an open set contains every prime disjoint from a submonoid `M`, that is, the image of the
spectrum of the localization at `M`, then it contains `D(a)` for some `a` in `M`. This spreads an
open property out from a localization.

## Main results

* `PrimeSpectrum.span_setOf_basicOpen_subset_eq_top`: the elements whose basic open lies in a
  member of an open cover generate the unit ideal.
* `PrimeSpectrum.exists_mem_basicOpen_subset_of_isOpen`: an open set containing every prime
  disjoint from a submonoid `M` contains the basic open of an element of `M`.
* `PrimeSpectrum.exists_comap_away_of_span_eq_top` lifts a prime to a chart of a principal cover.
* `PrimeSpectrum.isClosed_iff_of_span_eq_top`: closedness of a subset can be tested on the charts of
  a principal cover.
* `Ideal.exists_comap_away_of_span_eq_top` gives the corresponding equality of prime ideals.
-/

public section

namespace PrimeSpectrum

variable {A : Type*} [CommRing A]

/-- **Basic opens subordinate to an open cover.** If open sets `V i` cover the prime spectrum of
`A`, the elements `a` with `D(a)` contained in some `V i` generate the unit ideal. -/
theorem span_setOf_basicOpen_subset_eq_top {ι : Type*} {V : ι → Set (PrimeSpectrum A)}
    (hV : ∀ i, IsOpen (V i)) (hcov : ⋃ i, V i = Set.univ) :
    Ideal.span {a : A | ∃ i, (basicOpen a : Set (PrimeSpectrum A)) ⊆ V i} = ⊤ := by
  rw [← iSup_basicOpen_eq_top_iff', eq_top_iff]
  intro p _
  obtain ⟨i, hi⟩ := Set.iUnion_eq_univ_iff.1 hcov p
  obtain ⟨_, ⟨a, rfl⟩, hpa, haV⟩ :=
    isTopologicalBasis_basic_opens.exists_subset_of_mem_open hi (hV i)
  exact TopologicalSpace.Opens.mem_iSup.2 ⟨a, TopologicalSpace.Opens.mem_iSup.2 ⟨⟨i, haV⟩, hpa⟩⟩

/-- **Spreading out from a localization.** If an open set `U` of the prime spectrum contains every
prime disjoint from a submonoid `M`, then `U` contains the basic open `D(a)` for some `a ∈ M`. -/
theorem exists_mem_basicOpen_subset_of_isOpen {A : Type*} [CommSemiring A] (M : Submonoid A)
    {U : Set (PrimeSpectrum A)} (hU : IsOpen U)
    (h : ∀ p : PrimeSpectrum A, Disjoint (M : Set A) p.asIdeal → p ∈ U) :
    ∃ a ∈ M, (basicOpen a : Set (PrimeSpectrum A)) ⊆ U := by
  obtain ⟨I, hI⟩ := (isClosed_iff_zeroLocus_ideal _).mp hU.isClosed_compl
  obtain ⟨a, haI, haM⟩ : ∃ a ∈ I, a ∈ M := by
    by_contra! H
    obtain ⟨p, hp, hIp, hdisj⟩ := Ideal.exists_le_prime_disjoint I M (Set.disjoint_left.mpr H)
    have hmem : (⟨p, hp⟩ : PrimeSpectrum A) ∈ Uᶜ := hI ▸ (mem_zeroLocus _ _).mpr hIp
    exact hmem (h _ hdisj.symm)
  refine ⟨a, haM, ?_⟩
  rw [basicOpen_eq_zeroLocus_compl, Set.compl_subset_comm, hI]
  exact zeroLocus_anti_mono (Set.singleton_subset_iff.mpr haI)

/-- Every prime comes from a localization at some member of a family generating the unit ideal. -/
theorem exists_comap_away_of_span_eq_top {R : Type*} [CommSemiring R] (p : PrimeSpectrum R)
    {s : Set R} (hs : Ideal.span s = ⊤) :
    ∃ f ∈ s, ∃ q : PrimeSpectrum (Localization.Away f),
      comap (algebraMap R (Localization.Away f)) q = p := by
  obtain ⟨f, hf, hd⟩ := Ideal.exists_disjoint_powers_of_span_eq_top s hs _ p.isPrime.ne_top
  refine ⟨f, hf, ?_⟩
  rw [← Set.mem_range, localization_away_comap_range _ f]
  exact fun hf ↦ Set.disjoint_left.mp hd hf (Submonoid.mem_powers f)

/-- **Closedness is local on the prime spectrum.** If `s` generates the unit ideal of `R`, a subset
of the prime spectrum of `R` is closed if and only if its preimage in the prime spectrum of
`R[1/f]` is closed for every `f ∈ s`. -/
theorem isClosed_iff_of_span_eq_top {R : Type*} [CommSemiring R] {s : Set R}
    (hs : Ideal.span s = ⊤) {Z : Set (PrimeSpectrum R)} :
    IsClosed Z ↔ ∀ f ∈ s, IsClosed (comap (algebraMap R (Localization.Away f)) ⁻¹' Z) := by
  refine ⟨fun h f _ ↦ h.preimage (continuous_comap _), fun h ↦ ?_⟩
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
  intro x hx
  obtain ⟨f, hf, q, rfl⟩ := x.exists_comap_away_of_span_eq_top hs
  exact ⟨_, Set.image_subset_iff.2 subset_rfl, (localization_away_isOpenEmbedding _ f).isOpenMap _
    (h f hf).isOpen_compl, Set.mem_image_of_mem _ hx⟩

end PrimeSpectrum

/-- A prime ideal is the contraction of a prime on some chart of a principal open cover. -/
theorem Ideal.exists_comap_away_of_span_eq_top {R : Type*} [CommSemiring R] (p : Ideal R)
    [hp : p.IsPrime] {s : Set R} (hs : Ideal.span s = ⊤) :
    ∃ f ∈ s, ∃ q : PrimeSpectrum (Localization.Away f),
      Ideal.comap (algebraMap R (Localization.Away f)) q.asIdeal = p := by
  obtain ⟨f, hf, q, he⟩ := (⟨p, hp⟩ : PrimeSpectrum R).exists_comap_away_of_span_eq_top hs
  exact ⟨f, hf, q, congrArg PrimeSpectrum.asIdeal he⟩
