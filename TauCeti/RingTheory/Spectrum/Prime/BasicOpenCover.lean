/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Spectrum.Prime.Topology
public import Mathlib.RingTheory.Localization.LocalizationLocalization

/-!
# Basic opens subordinate to an open cover of a prime spectrum

For an open cover `V` of the prime spectrum of a commutative ring `A`, the elements `a` of `A`
whose basic open `D(a)` lies in a member of `V` generate the unit ideal. So finitely many basic
opens `D(aₖ)`, each inside a member of `V`, cover `Spec A`, with `aₖ` generating the unit ideal.

## Main results

* `PrimeSpectrum.span_setOf_basicOpen_subset_eq_top`: the elements whose basic open lies in a
  member of an open cover generate the unit ideal.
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

/-- Every prime comes from a localization at some member of a family generating the unit ideal. -/
theorem exists_comap_away_of_span_eq_top {R : Type*} [CommSemiring R] (p : PrimeSpectrum R)
    {s : Set R} (hs : Ideal.span s = ⊤) :
    ∃ f ∈ s, ∃ q : PrimeSpectrum (Localization.Away f),
      comap (algebraMap R (Localization.Away f)) q = p := by
  obtain ⟨f, hf, hd⟩ := Ideal.exists_disjoint_powers_of_span_eq_top s hs _ p.isPrime.ne_top
  refine ⟨f, hf, ?_⟩
  rw [← Set.mem_range, localization_away_comap_range _ f]
  exact fun hf ↦ Set.disjoint_left.mp hd hf (Submonoid.mem_powers f)

end PrimeSpectrum

/-- The local ring at a prime can be computed on a member of any principal open cover. -/
theorem Ideal.exists_atPrime_equiv_away_of_span_eq_top {R : Type*} [CommSemiring R]
    (p : Ideal R) [hp : p.IsPrime] {s : Set R} (hs : Ideal.span s = ⊤) :
    ∃ f ∈ s, ∃ q : PrimeSpectrum (Localization.Away f),
      Nonempty (Localization.AtPrime q.asIdeal ≃+* Localization.AtPrime p) := by
  obtain ⟨f, hf, q, he⟩ := (⟨p, hp⟩ : PrimeSpectrum R).exists_comap_away_of_span_eq_top hs
  have he' := congrArg PrimeSpectrum.asIdeal he
  simp only [PrimeSpectrum.comap_asIdeal] at he'
  subst p
  exact ⟨f, hf, q, ⟨(IsLocalization.algEquiv (q.asIdeal.comap (algebraMap R _)).primeCompl
    (Localization.AtPrime q.asIdeal) _).toRingEquiv⟩⟩
