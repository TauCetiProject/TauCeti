/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.RingTheory.KrullDimension.Basic
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.RingTheory.Spectrum.Prime.Topology
import Mathlib.RingTheory.Spectrum.Prime.Noetherian

/-!
# Rings with finitely many prime ideals

A one-dimensional local domain, such as a discrete valuation ring, has exactly two prime ideals.
In a ring with finitely many prime ideals, the localization at a prime `p` is already a
localization away from a single element `f ∉ p`: take for `f` a product of elements, one from
each prime ideal not contained in `p`, chosen outside `p`.

This turns local statements into statements about a principal open neighbourhood. For an étale
algebra `E` over a discrete valuation ring, which has finitely many primes, the localization
`E[1/f]` is then a local étale algebra and, when its closed point lies over the closed point of
the base, a discrete valuation ring étale over the base.

## Main results

* `PrimeSpectrum.finite_of_krullDimLE_one`: a local domain of Krull dimension at most one has
  finitely many prime ideals.
* `PrimeSpectrum.natCard_of_krullDimLE_one`: a local domain of Krull dimension at most one that is
  not a field has exactly two prime ideals.
* `PrimeSpectrum.natCard_le_finrank`: a finite algebra over a field has at most its dimension
  many prime ideals.
* `PrimeSpectrum.subsingleton_of_krullDimLE_zero`: a zero-dimensional ring whose spectrum is
  connected has at most one prime ideal.
* `PrimeSpectrum.exists_notMem_isLocalization_atPrime_away`: in a ring with finitely many prime
  ideals, the localization at a prime `p` is the localization away from some `f ∉ p`.
-/

public section

namespace PrimeSpectrum

variable {R : Type*} [CommRing R]

/-- A local domain of Krull dimension at most one has finitely many prime ideals: its only
primes are `0` and the maximal ideal (`IsLocalRing.Ring.KrullDimLE.eq_bot_or_eq_top`). -/
instance finite_of_krullDimLE_one [IsDomain R] [IsLocalRing R] [Ring.KrullDimLE 1 R] :
    Finite (PrimeSpectrum R) :=
  Set.finite_univ_iff.mp ((Set.toFinite {⊥, ⊤}).subset fun p _ ↦
    IsLocalRing.Ring.KrullDimLE.eq_bot_or_eq_top p)

/-- A local domain of Krull dimension at most one that is not a field (for instance, a discrete
valuation ring) has exactly two prime ideals: `(0)` and the maximal ideal. -/
theorem natCard_of_krullDimLE_one [IsDomain R] [IsLocalRing R] [Ring.KrullDimLE 1 R]
    (h : ¬IsField R) : Nat.card (PrimeSpectrum R) = 2 := by
  let pts : Bool → PrimeSpectrum R
    | false => ⊥
    | true => ⊤
  have hinj : Function.Injective pts := by
    rintro (_ | _) (_ | _) heq
    · rfl
    · exact False.elim (h (IsLocalRing.isField_iff_maximalIdeal_eq.mpr
        (congrArg PrimeSpectrum.asIdeal heq).symm))
    · exact False.elim (h (IsLocalRing.isField_iff_maximalIdeal_eq.mpr
        (congrArg PrimeSpectrum.asIdeal heq)))
    · rfl
  have hsurj : Function.Surjective pts := fun p ↦ by
    rcases IsLocalRing.Ring.KrullDimLE.eq_bot_or_eq_top p with rfl | rfl
    · exact ⟨false, rfl⟩
    · exact ⟨true, rfl⟩
  rw [Nat.card_congr (Equiv.ofBijective pts ⟨hinj, hsurj⟩).symm]
  simp

/-- The number of prime ideals in a finite algebra over a field is bounded by its dimension. -/
theorem natCard_le_finrank (K A : Type*) [Field K] [CommRing A]
    [Algebra K A] [Module.Finite K A] : Nat.card (PrimeSpectrum A) ≤ Module.finrank K A := by
  have : IsArtinianRing A := .of_finite K A
  have := Fintype.ofFinite (PrimeSpectrum A)
  rw [Nat.card_eq_fintype_card, IsArtinianRing.finrank_eq_sum_primeSpectrum (R := A) K,
    Fintype.card_eq_sum_ones]
  refine Finset.sum_le_sum fun p _ ↦ ?_
  have : Module.Finite K (Localization.AtPrime p.asIdeal) :=
    .of_surjective (Algebra.algHom K A (Localization.AtPrime p.asIdeal)).toLinearMap
      (IsArtinianRing.localization_surjective p.asIdeal.primeCompl (Localization.AtPrime p.asIdeal))
  exact Module.finrank_pos

/-- In a ring of Krull dimension zero, every principal open subset of the spectrum is also closed.
The ring need not be Noetherian, and its spectrum need not be discrete. -/
theorem isClopen_basicOpen_of_krullDimLE_zero [Ring.KrullDimLE 0 R] (x : R) :
    IsClopen (basicOpen x : Set (PrimeSpectrum R)) := by
  refine ⟨isOpen_compl_iff.mp (isOpen_iff_forall_mem_open.mpr fun p hp ↦ ?_), isOpen_basicOpen⟩
  -- If `x ∈ p`, then `s * x ^ n = 0` for some `s ∉ p`: otherwise a prime ideal avoiding all these
  -- products would be contained in `p`, hence equal to `p` as it is maximal, but not contain `x`.
  -- So `D(s)` is a neighbourhood of `p` disjoint from `D(x)`.
  have hx : x ∈ p.asIdeal := by simpa using hp
  have h0 : (0 : R) ∈ p.asIdeal.primeCompl ⊔ .powers x := by
    by_contra h
    obtain ⟨q, hq, -, hdisj⟩ := Ideal.exists_le_prime_disjoint ⊥ (p.asIdeal.primeCompl ⊔ .powers x)
      (Set.disjoint_left.mpr fun a ha ha' ↦ h (Ideal.mem_bot.mp ha ▸ ha'))
    have hle : q ≤ p.asIdeal := fun a ha ↦ not_not.mp fun hap ↦
      Set.disjoint_left.mp hdisj ha (le_sup_left (a := p.asIdeal.primeCompl) hap)
    have hqp : q = p.asIdeal := (Ideal.isMaximal_of_isPrime q).eq_of_le p.isPrime.ne_top hle
    exact Set.disjoint_left.mp hdisj (hqp ▸ hx : x ∈ q)
      (le_sup_right (a := p.asIdeal.primeCompl) (Submonoid.mem_powers x))
  obtain ⟨s, hs, _, ⟨n, rfl⟩, hn⟩ := Submonoid.mem_sup.mp h0
  refine ⟨basicOpen s, fun q hq hqx ↦ ?_, isOpen_basicOpen, hs⟩
  have h : s * x ^ n ∈ q.asIdeal := hn ▸ q.asIdeal.zero_mem
  exact (q.isPrime.mem_or_mem h).elim hq fun h ↦ hqx (q.isPrime.mem_of_pow_mem n h)

/-- A ring of Krull dimension zero whose spectrum is connected has at most one prime ideal. This
applies for instance to an integral algebra over a field, of possibly infinite dimension. -/
theorem subsingleton_of_krullDimLE_zero [Ring.KrullDimLE 0 R]
    [PreconnectedSpace (PrimeSpectrum R)] : Subsingleton (PrimeSpectrum R) := by
  refine ⟨fun p q ↦ PrimeSpectrum.ext (Ideal.ext fun x ↦ not_iff_not.mp ?_)⟩
  rw [← mem_basicOpen, ← mem_basicOpen, ← SetLike.mem_coe, ← SetLike.mem_coe]
  rcases _root_.isClopen_iff.mp (isClopen_basicOpen_of_krullDimLE_zero x) with h | h <;> simp [h]

/-- **Localizing at a prime of a ring with finitely many primes inverts a single element.** If
`R` has finitely many prime ideals, then for every prime `p` there is some `f ∉ p` such that
`R[1/f]` is the localization of `R` at `p`. In particular `R[1/f]` is a local ring whose maximal
ideal lies over `p`.

The proof adapts that of Mathlib's
`PrimeSpectrum.isLocalization_away_iff_atPrime_of_basicOpen_eq_singleton`. -/
theorem exists_notMem_isLocalization_atPrime_away [Finite (PrimeSpectrum R)]
    (p : PrimeSpectrum R) :
    ∃ f ∉ p.asIdeal, IsLocalization.AtPrime (Localization.Away f) p.asIdeal := by
  classical
  -- Choose, in every prime not contained in `p`, an element outside `p`.
  have : ∀ q : {q : PrimeSpectrum R // ¬q.asIdeal ≤ p.asIdeal}, ∃ a ∈ q.val.asIdeal, a ∉ p.asIdeal
      :=
    fun q ↦ Set.not_subset.mp q.property
  choose a ha hap using this
  have := Fintype.ofFinite {q : PrimeSpectrum R // ¬q.asIdeal ≤ p.asIdeal}
  have hf : ∏ q, a q ∉ p.asIdeal := by
    rw [Ideal.IsPrime.prod_mem_iff]
    simpa using hap
  refine ⟨∏ q, a q, hf, .of_le_of_exists_dvd (.powers _) _
    (Submonoid.powers_le.mpr hf) fun r hr ↦ ?_⟩
  -- If `r ∉ p` divided no power of `f`, some prime containing `r` would avoid `f`, so it would be
  -- contained in `p`.
  contrapose! hr
  simp_rw [← Ideal.mem_span_singleton] at hr
  obtain ⟨q, hq, hle, hdisj⟩ := Ideal.exists_le_prime_disjoint (Ideal.span {r})
    (.powers (∏ q, a q)) (Set.disjoint_right.mpr hr)
  have hqp : q ≤ p.asIdeal := by
    by_contra h
    exact Set.disjoint_right.mp hdisj (Submonoid.mem_powers _)
      (Ideal.IsPrime.prod_mem_iff.mpr ⟨⟨⟨q, hq⟩, h⟩, Finset.mem_univ _, ha ⟨⟨q, hq⟩, h⟩⟩ :
        ∏ q, a q ∈ q)
  rw [Ideal.mem_primeCompl_iff, not_not]
  exact hqp (hle (Ideal.mem_span_singleton_self r))

end PrimeSpectrum
