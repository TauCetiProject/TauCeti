/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.HopkinsLevitzki
public import Mathlib.RingTheory.Ideal.MinimalPrime.Localization
public import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian
public import Mathlib.RingTheory.LocalProperties.Reduced
public import TauCeti.RingTheory.Ideal.MinimalPrime.Finite

import TauCeti.Algebra.GroupWithZero.Basic
import TauCeti.RingTheory.Localization.Away.Basic

/-!
# Localizations and total quotient rings of reduced rings

Every localization of a reduced ring is reduced (`IsLocalization.isReduced`). Conversely, a
primary ideal `I` is prime as soon as it is reduced after localizing at a submonoid disjoint from
it, for instance at one prime containing it (`Ideal.IsPrimary.isPrime_of_isReduced_localization`):
reducedness of a primary ideal can be checked at a single point of its zero locus.

If a family of maps from a commutative semiring to reduced ones jointly detects zero, it still does
after inverting an element `a` and its images
(`IsLocalization.Away.eq_zero_of_forall_map_eq_zero`). For rings this is joint injectivity.

A prime ideal of a reduced Noetherian ring consists of zero divisors exactly when it is minimal
(`Ideal.mem_minimalPrimes_iff_disjoint_nonZeroDivisors`). Consequently the total quotient ring
`K` of a reduced Noetherian ring `A` has Krull dimension zero. Being Noetherian too, `K` is
Artinian (`IsFractionRing.isArtinianRing_of_isReduced`), and it is reduced. Mathlib's
`IsArtinianRing.equivPi` then decomposes `K` as the finite product of its residue fields `K ⧸ m`
over its maximal ideals `m`.

## References

* The Stacks Project, Algebra, section *Zerodivisors and total rings of fractions*.
-/

public section

open scoped nonZeroDivisors

variable {A : Type*} [CommRing A]

/-- Every localization of a reduced ring is reduced. -/
theorem IsLocalization.isReduced [IsReduced A] (M : Submonoid A) (S : Type*) [CommRing S]
    [Algebra A S] [IsLocalization M S] : IsReduced S :=
  let e := IsLocalization.algEquiv M S (Localization M)
  isReduced_of_injective e e.injective

/-- **Joint detection of zero passes to localizations away from an element.** Let `g i : A → B i`
be maps of commutative semirings with `B i` reduced, such that an element of `A` is zero if all its
images are, and let `a ∈ A`. Then an element of `A[1/a]` is zero if all its images in
`(B i)[1/(g i a)]` are. For rings this says that joint injectivity passes to the localizations. -/
theorem IsLocalization.Away.eq_zero_of_forall_map_eq_zero {A : Type*} [CommSemiring A] {ι : Type*}
    {B : ι → Type*} [∀ i, CommSemiring (B i)] [∀ i, IsReduced (B i)] {g : ∀ i, A →+* B i}
    (hg : ∀ r, (∀ i, g i r = 0) → r = 0) (a : A) {S : Type*} [CommSemiring S] [Algebra A S]
    [IsLocalization.Away a S] {T : ι → Type*} [∀ i, CommSemiring (T i)] [∀ i, Algebra (B i) (T i)]
    [∀ i, IsLocalization.Away (g i a) (T i)] {x : S}
    (hx : ∀ i, IsLocalization.Away.map S (T i) (g i) a x = 0) : x = 0 := by
  obtain ⟨k, r, hr⟩ := IsLocalization.Away.surj a x
  have ha := IsLocalization.Away.algebraMap_isUnit (S := S) a
  -- `g i r` is `a`-power torsion, so `a` kills it because `B i` is reduced
  have har : r * a = 0 := hg _ fun i ↦ by
    have hr' := congrArg (IsLocalization.Away.map S (T i) (g i) a) hr
    rw [map_mul, hx i, zero_mul, IsLocalization.Away.map_eq] at hr'
    obtain ⟨⟨_, m, rfl⟩, hm⟩ :=
      (IsLocalization.map_eq_zero_iff (.powers (g i a)) (T i) _).1 hr'.symm
    rw [map_mul]
    exact TauCeti.mul_eq_zero_of_mul_pow_eq_zero ((mul_comm _ _).trans hm)
  have hr0 : algebraMap A S r = 0 := ha.mul_left_eq_zero.1 (by rw [← map_mul, har, map_zero])
  exact (ha.pow k).mul_left_eq_zero.1 (hr.trans hr0)

/-- **A primary ideal that is reduced at one point is prime.** Let `I` be a primary ideal of `A`
and `S` the localization of `A` at a submonoid `M` disjoint from `I`, for instance at a prime
containing `I`. If `S ⧸ I S` is reduced, then `I` is prime, so `I = √I`. An element of `√I` becomes
nilpotent, hence zero, in `S ⧸ I S`, and `I S` contracts to `I` since `I` is primary. -/
theorem Ideal.IsPrimary.isPrime_of_isReduced_localization {I : Ideal A} (hI : I.IsPrimary)
    (M : Submonoid A) (S : Type*) [CommRing S] [Algebra A S] [IsLocalization M S]
    (hM : Disjoint (M : Set A) I) [IsReduced (S ⧸ I.map (algebraMap A S))] : I.IsPrime := by
  refine (le_antisymm (fun g hg ↦ ?_) I.le_radical : I.radical = I) ▸ Ideal.isPrime_radical hI
  rw [← IsLocalization.under_map_of_isPrimary_disjoint M S hI hM, Ideal.under, Ideal.mem_comap]
  exact (Ideal.isRadical_iff_quotient_reduced _).2 ‹_›
    (Ideal.map_radical_le _ (Ideal.mem_map_of_mem _ hg))

namespace IsFractionRing

variable (A) (K : Type*) [CommRing K] [Algebra A K] [IsFractionRing A K]

/-- The total quotient ring of a reduced Noetherian ring is Artinian. -/
theorem isArtinianRing_of_isReduced [IsNoetherianRing A] [IsReduced A] : IsArtinianRing K := by
  have : IsNoetherianRing K := IsLocalization.isNoetherianRing A⁰ K inferInstance
  refine isArtinianRing_iff_isNoetherianRing_krullDimLE_zero.mpr ⟨inferInstance, ?_⟩
  -- Every prime of `K` contracts to a minimal prime of `A`, so every prime of `K` is minimal.
  have hmin (P : Ideal K) [P.IsPrime] : P ∈ minimalPrimes K := by
    have hP : P.comap (algebraMap A K) ∈ minimalPrimes A :=
      (Ideal.mem_minimalPrimes_iff_disjoint_nonZeroDivisors
        (minimalPrimes.finite_of_isNoetherianRing A)).mpr
        ((IsLocalization.isPrime_iff_isPrime_disjoint A⁰ K P).mp ‹_›).2.symm
    have h := IsLocalization.minimalPrimes_map A⁰ K (⊥ : Ideal A)
    rw [Ideal.map_bot] at h
    exact (Set.ext_iff.mp h P).mpr hP
  refine Ring.KrullDimLE.mk₀ fun P hP ↦ ?_
  obtain ⟨M, hM, hPM⟩ := P.exists_le_maximal hP.ne_top
  rwa [le_antisymm hPM ((hmin M).2 ⟨hP, bot_le⟩ hPM)]

end IsFractionRing
