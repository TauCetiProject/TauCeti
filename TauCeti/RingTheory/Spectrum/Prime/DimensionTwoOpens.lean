/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
public import Mathlib.RingTheory.Spectrum.Prime.Noetherian

/-!
# Open sets in spectra of domains of dimension at least two

A nonempty open in the spectrum of a Noetherian domain of dimension at least two
is infinite. The proof constructs infinitely many height-one primes in the open.

The prime-avoidance argument adapts AxiomMath/Stacks at
`0fda22615cc667db43a1f335ab21abba659c976e`,
`StacksFrontier/RingTheory/Spectrum/Prime/DimensionTwoOpens.lean`, lines 63–121 (Apache 2.0).
-/

public section

namespace TauCeti

/-- Krull's principal ideal theorem: a prime containing a non-zero-divisor `x` is minimal over `(x)`
if and only if it has height one. -/
private theorem mem_minimalPrimes_span_singleton_iff_height_eq_one {R : Type*} [CommRing R]
    [IsNoetherianRing R] {x : R} (hx : x ∈ nonZeroDivisors R) {p : Ideal R} [p.IsPrime]
    (hxp : x ∈ p) : p ∈ (Ideal.span {x}).minimalPrimes ↔ p.height = 1 := by
  have : (Ideal.span {x}).IsPrincipal := ⟨x, rfl⟩
  have hle : Ideal.span {x} ≤ p := (Ideal.span_singleton_le_iff_mem _).mpr hxp
  have h1 : 1 ≤ (Ideal.span {x}).height :=
    Ideal.one_le_height_span_singleton_of_mem_nonZeroDivisors hx
  exact ⟨fun hp => le_antisymm (Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes _ p hp)
      (h1.trans (Ideal.height_mono hle)),
    fun hp1 => Ideal.mem_minimalPrimes_of_height_le hle (hp1 ▸ h1)⟩

/-- A Noetherian domain with a prime of height at least two has infinitely many primes of height
one: prime avoidance produces a nonzero `y` in the given prime lying outside any finite list of
them, and a minimal prime of `(y)` is one more. -/
private theorem infinite_setOf_height_eq_one {R : Type*} [CommRing R] [IsNoetherianRing R]
    [IsDomain R] {P : Ideal R} (hPproper : P ≠ ⊤) (hP : 2 ≤ P.height) :
    {p : Ideal R | p.IsPrime ∧ p.height = 1}.Infinite := by
  intro hfin
  let T := insert (⊥ : Ideal R) {p : Ideal R | p.IsPrime ∧ p.height = 1}
  have hT : T.Finite := hfin.insert _
  have hprime (q : Ideal R) (hq : q ∈ T) : q.IsPrime := by
    rcases hq with rfl | ⟨hq, -⟩
    · exact Ideal.isPrime_bot
    · exact hq
  have hn : ¬ (P : Set R) ⊆ ⋃ q ∈ T, (q : Set R) := by
    intro h
    obtain ⟨q, hq, hpq⟩ := (Ideal.subset_union_prime_finite hT (f := id) ⊥ ⊥
      (fun q hq _ _ => hprime q hq)).mp h
    have h2 := hP.trans (Ideal.height_mono hpq)
    rcases hq with rfl | ⟨-, hq1⟩
    · simp at h2
    · simp [hq1] at h2
  obtain ⟨y, hyP, hyT⟩ := Set.not_subset.mp hn
  have hy (q : Ideal R) (hq : q ∈ T) : y ∉ q := fun hyq =>
    hyT (Set.mem_iUnion₂_of_mem hq hyq)
  have hy0 : y ≠ 0 := fun h => hy ⊥ (Set.mem_insert _ _) (h ▸ Ideal.zero_mem ⊥)
  obtain ⟨⟨q, hq⟩⟩ := Ideal.nonempty_minimalPrimes (I := Ideal.span {y}) fun h =>
    hPproper (top_le_iff.mp (h ▸ (Ideal.span_singleton_le_iff_mem _).mpr hyP))
  have hqp : q.IsPrime := hq.1.1
  have hyq : y ∈ q := hq.1.2 (Ideal.mem_span_singleton_self y)
  exact hy q (Set.mem_insert_of_mem _
    ⟨hqp, (mem_minimalPrimes_span_singleton_iff_height_eq_one
      (mem_nonZeroDivisors_of_ne_zero hy0) hyq).mp hq⟩) hyq

/-- A nonempty open subset of the spectrum of a Noetherian domain of dimension at least
two is infinite. -/
theorem PrimeSpectrum.infinite_of_two_le_ringKrullDim (R : Type*) [CommRing R] [IsNoetherianRing R]
    [IsDomain R] (hR : 2 ≤ ringKrullDim R) (U : Set (PrimeSpectrum R))
    (hU : IsOpen U)
    (hU' : U.Nonempty) : U.Infinite := by
  obtain ⟨p₀, hp₀U⟩ := hU'
  obtain ⟨V, ⟨x, hx⟩, hp₀V, hVU⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open hp₀U hU
  subst hx
  have hx0 : x ≠ 0 := fun h =>
    (PrimeSpectrum.mem_basicOpen _ _).mp hp₀V (h ▸ p₀.asIdeal.zero_mem)
  have hex : ∃ P : Ideal R, P.IsPrime ∧ 2 ≤ P.height := by
    by_contra! h
    have hdim : ringKrullDim R ≤ 1 := (ringKrullDim_le_iff_height_le _).mpr fun P hP =>
      WithBot.coe_le_coe.mpr ((ENat.lt_add_one_iff (by simp)).mp (h P hP))
    exact (by decide : ¬ (2 : WithBot ℕ∞) ≤ 1) (hR.trans hdim)
  obtain ⟨P, hP, h2⟩ := hex
  refine Set.Infinite.mono hVU (Set.Infinite.of_image PrimeSpectrum.asIdeal
    (Set.Infinite.mono ?_ ((infinite_setOf_height_eq_one hP.ne_top h2).sdiff
      (Ideal.finite_minimalPrimes_of_isNoetherianRing R (Ideal.span {x})))))
  rintro p ⟨⟨hp, hp1⟩, hpm⟩
  exact ⟨⟨p, hp⟩, (PrimeSpectrum.mem_basicOpen _ _).mpr fun hxp =>
    hpm ((mem_minimalPrimes_span_singleton_iff_height_eq_one
      (mem_nonZeroDivisors_of_ne_zero hx0) hxp).mpr hp1), rfl⟩

end TauCeti
