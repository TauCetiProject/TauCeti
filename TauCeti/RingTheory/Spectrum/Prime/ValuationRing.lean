/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Spectrum.Prime.Topology
public import Mathlib.RingTheory.Valuation.ValuationRing
import TauCeti.Topology.Compactness.Compact
import TauCeti.RingTheory.Ideal.Chain

/-!
# The spectrum of a valuation ring

The ideals of a valuation ring `V` are totally ordered, so the points of `Spec V` form a chain for
specialization (`PrimeSpectrum.isChain_specializes`) and `Spec V` is linearly ordered by inclusion
(`PrimeSpectrum.instLinearOrder`).

Consequently every nonempty quasicompact subset of `Spec V` contains a largest prime, a point
specializing every other point of the subset (`PrimeSpectrum.exists_isGreatest_of_isCompact`); it
is unique by `IsGreatest.unique`. Applied to the range of a continuous map `g : Z → Spec V` from a
nonempty quasicompact space, which is compact by `isCompact_range`, this gives a point of the
image of `g` that is a specialization of all the others. Scholze and Weinstein use this, in proving
that perfect schemes are determined by their v-sheaves, to see that a map from the v-sheaf of the
spectrum of a valuation ring to the v-sheaf of a scheme factors through that of an affine open.

Both hypotheses are needed: the empty set has no largest element, and in a valuation ring with
an infinite strictly increasing chain of primes whose union is the maximal ideal, that chain is
a non-quasicompact subset without a largest prime. These results hold for a `PreValuationRing`,
which need not be a domain.

For a valuation domain, the union of a chain of primes is prime, as is the intersection of a
nonempty one, so `Spec V` is a complete linear order (`PrimeSpectrum.instCompleteLinearOrder`)
with least element `0` and greatest element the maximal ideal. Its suprema are unions
(`PrimeSpectrum.asIdeal_sSup`) and the infima of nonempty sets are intersections
(`PrimeSpectrum.asIdeal_sInf`). This is the setting for induction on prime intervals
(`TauCeti.interval_induction`), which Bhatt and Mathew use to prove that the prime-splitting
covers of a valuation domain are of universal descent.

## References

* Peter Scholze and Jared Weinstein, *Berkeley Lectures on p-adic Geometry*, Lemma 18.3.2.
* B. Bhatt and A. Mathew, *The arc-topology*, Forum Math. Pi 9 (2021), Lemma 4.7.
-/

public section

namespace PrimeSpectrum

section PreValuationRing

variable {V : Type*} [CommRing V] [PreValuationRing V]

/-- The points of the prime spectrum of a valuation ring are pairwise comparable for
specialization, since its ideals are totally ordered. -/
theorem isChain_specializes (s : Set (PrimeSpectrum V)) : IsChain (· ⤳ ·) s := by
  intro p _ q _ _
  have := p.nontrivial
  simpa only [← le_iff_specializes, ← asIdeal_le_asIdeal] using
    total_of (· ≤ ·) p.asIdeal q.asIdeal

/-- A nonempty compact subset of the prime spectrum of a valuation ring has a largest prime: a
point of the subset that is a specialization of each of its points. -/
theorem exists_isGreatest_of_isCompact {K : Set (PrimeSpectrum V)} (hK : IsCompact K)
    (hne : K.Nonempty) : ∃ p, IsGreatest K p := by
  obtain ⟨p, hpK, hp⟩ := hK.exists_forall_specializes hne (isChain_specializes K)
  exact ⟨p, hpK, fun q hq ↦ (le_iff_specializes q p).2 (hp q hq)⟩

/-- The primes of a valuation ring are totally ordered, since all its ideals are. -/
noncomputable instance instLinearOrder : LinearOrder (PrimeSpectrum V) where
  le_total p q := by
    have := p.nontrivial
    exact total_of (· ≤ ·) p.asIdeal q.asIdeal
  toDecidableLE := Classical.decRel _

/-- The larger of two primes of a valuation ring is their sum. -/
@[simp]
theorem asIdeal_sup (p q : PrimeSpectrum V) : (p ⊔ q).asIdeal = p.asIdeal ⊔ q.asIdeal := by
  rcases le_total p q with h | h
  · rw [sup_of_le_right h, sup_of_le_right ((asIdeal_le_asIdeal _ _).2 h)]
  · rw [sup_of_le_left h, sup_of_le_left ((asIdeal_le_asIdeal _ _).2 h)]

/-- The smaller of two primes of a valuation ring is their intersection. -/
@[simp]
theorem asIdeal_inf (p q : PrimeSpectrum V) : (p ⊓ q).asIdeal = p.asIdeal ⊓ q.asIdeal := by
  rcases le_total p q with h | h
  · rw [inf_of_le_left h, inf_of_le_left ((asIdeal_le_asIdeal _ _).2 h)]
  · rw [inf_of_le_right h, inf_of_le_right ((asIdeal_le_asIdeal _ _).2 h)]

end PreValuationRing

section ValuationRing

variable {V : Type*} [CommRing V] [IsDomain V] [ValuationRing V]

/-- The prime spectrum of a valuation domain is a complete linear order: the supremum of a set of
primes is their union, or `0` for the empty set, and its infimum is their intersection, or the
maximal ideal for the empty set. -/
noncomputable instance instCompleteLinearOrder : CompleteLinearOrder (PrimeSpectrum V) where
  __ := instLinearOrder
  __ := LinearOrder.toLattice
  __ := (inferInstance : BoundedOrder (PrimeSpectrum V))
  __ := LinearOrder.toBiheytingAlgebra (PrimeSpectrum V)
  sSup s := ⟨sSup (asIdeal '' s), by
    rcases s.eq_empty_or_nonempty with rfl | hs
    · simpa using Ideal.isPrime_bot
    · exact Ideal.isPrime_sSup_of_isChain (hs.image _) (isChain_of_trichotomous _)
        fun _ ⟨q, _, hq⟩ ↦ hq ▸ q.isPrime⟩
  sInf s := ⟨sInf (insert (IsLocalRing.maximalIdeal V) (asIdeal '' s)),
    Ideal.sInf_isPrime_of_isChain (Set.insert_nonempty _ _) (isChain_of_trichotomous _) <| by
      rintro _ (rfl | ⟨q, _, rfl⟩)
      exacts [inferInstance, q.isPrime]⟩
  isLUB_sSup s :=
    ⟨fun p hp ↦ (asIdeal_le_asIdeal _ _).1 (le_sSup (Set.mem_image_of_mem asIdeal hp)),
      fun q hq ↦ (asIdeal_le_asIdeal _ _).1 (sSup_le (Set.forall_mem_image.2 hq))⟩
  isGLB_sInf s := by
    refine ⟨fun p hp ↦ (asIdeal_le_asIdeal _ _).1
      (sInf_le (Set.mem_insert_of_mem _ (Set.mem_image_of_mem asIdeal hp))), fun q hq ↦ ?_⟩
    refine (asIdeal_le_asIdeal _ _).1 (le_sInf ?_)
    rintro _ (rfl | ⟨p, hp, rfl⟩)
    exacts [IsLocalRing.le_maximalIdeal q.isPrime.ne_top, hq hp]

/-- The supremum of a set of primes of a valuation domain is their union, as an ideal. -/
@[simp]
theorem asIdeal_sSup (s : Set (PrimeSpectrum V)) : (sSup s).asIdeal = sSup (asIdeal '' s) := (rfl)

/-- The infimum of a nonempty set of primes of a valuation domain is their intersection. The
infimum of the empty set is the maximal ideal instead. -/
theorem asIdeal_sInf {s : Set (PrimeSpectrum V)} (hs : s.Nonempty) :
    (sInf s).asIdeal = sInf (asIdeal '' s) := by
  let P : PrimeSpectrum V := ⟨sInf (asIdeal '' s), Ideal.sInf_isPrime_of_isChain (hs.image _)
    (isChain_of_trichotomous _) fun _ ⟨q, _, hq⟩ ↦ hq ▸ q.isPrime⟩
  have hP : IsGLB s P :=
    ⟨fun p hp ↦ (asIdeal_le_asIdeal _ _).1 (sInf_le (Set.mem_image_of_mem asIdeal hp)),
      fun q hq ↦ (asIdeal_le_asIdeal _ _).1 (le_sInf (Set.forall_mem_image.2 hq))⟩
  rw [(isGLB_sInf s).unique hP]

/-- The supremum of a family of primes of a valuation domain, as an ideal. -/
@[simp]
theorem asIdeal_iSup {ι : Sort*} (f : ι → PrimeSpectrum V) :
    (⨆ i, f i).asIdeal = ⨆ i, (f i).asIdeal := by
  rw [iSup, asIdeal_sSup, ← Set.range_comp, sSup_range, Function.comp_def]

/-- The infimum of a nonempty family of primes of a valuation domain, as an ideal. -/
@[simp]
theorem asIdeal_iInf {ι : Sort*} [Nonempty ι] (f : ι → PrimeSpectrum V) :
    (⨅ i, f i).asIdeal = ⨅ i, (f i).asIdeal := by
  rw [iInf, asIdeal_sInf (Set.range_nonempty f), ← Set.range_comp, sInf_range, Function.comp_def]

end ValuationRing

end PrimeSpectrum
