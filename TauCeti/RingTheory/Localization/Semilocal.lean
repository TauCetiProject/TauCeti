/-
Copyright (c) 2026 GromovWitten Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GromovWitten Contributors, Codex
-/
module

import TauCeti.RingTheory.Localization.Ideal

public import Mathlib.RingTheory.Localization.Ideal
public import Mathlib.RingTheory.Ideal.Operations

/-!
# Localization away from a finite collection of primes

Localizing at elements outside a finite union of prime ideals yields a ring whose maximal
ideals are among the extensions of those primes. If the primes are pairwise incomparable,
each such extension is maximal. In particular this applies to a finite collection of distinct
height-one primes of a domain, the semilocal ring used to find rational sections that avoid
prescribed divisors in the construction of the first Chern class.

Adapted and generalized from Paul-Lez/GromovWitten,
`GromovWitten/Algebra/SemilocalMoving.lean` (Apache 2.0).
-/

public section

namespace IsLocalization

section

variable {R A : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A]
    (P : Set (Ideal R)) (hP : ∀ p ∈ P, p.IsPrime)
    [loc : IsLocalization (Ideal.sInfPrimeCompl P hP) A]

include hP loc

/-- Each prime in the family contracts back to itself after extension. -/
theorem under_map_sInfPrimeCompl {p : Ideal R} (hp : p ∈ P) :
    (p.map (algebraMap R A)).under R = p :=
  under_map_of_isPrime_disjoint (Ideal.sInfPrimeCompl P hP) A (hP p hp)
    (Set.disjoint_left.mpr fun _ hx ↦ (Ideal.mem_sInfPrimeCompl_iff P hP).mp hx p hp)

/-- Each member of the family extends to a prime ideal of the localization. -/
theorem isPrime_map_sInfPrimeCompl {p : Ideal R} (hp : p ∈ P) :
    (p.map (algebraMap R A)).IsPrime :=
  isPrime_of_isPrime_disjoint (Ideal.sInfPrimeCompl P hP) A p (hP p hp)
    (Set.disjoint_left.mpr fun _ hx ↦ (Ideal.mem_sInfPrimeCompl_iff P hP).mp hx p hp)

end

variable {R A : Type*} [CommRing R] [CommSemiring A] [Algebra R A]
    (P : Set (Ideal R)) (hP : ∀ p ∈ P, p.IsPrime)
    [loc : IsLocalization (Ideal.sInfPrimeCompl P hP) A]

include hP loc

/-- Every maximal ideal of a localization at the complement of a finite union of prime ideals
is the extension of one of these prime ideals. -/
theorem exists_eq_map_of_isMaximal_sInfPrimeCompl (hfin : P.Finite)
    {m : Ideal A} (hm : m.IsMaximal) :
    ∃ p ∈ P, m = p.map (algebraMap R A) := by
  classical
  have hd := (disjoint_under_iff (Ideal.sInfPrimeCompl P hP) A m).2 hm.ne_top
  have hsub : (m.under R : Set R) ⊆ ⋃ p ∈ P, (p : Set R) := by
    intro x hx
    by_contra hn
    exact Set.disjoint_left.mp hd ((Ideal.mem_sInfPrimeCompl_iff P hP).mpr
      fun p hp hp' ↦ hn (Set.mem_iUnion₂.mpr ⟨p, hp, hp'⟩)) hx
  obtain ⟨p, hp, hle⟩ := (Ideal.subset_union_prime_finite hfin (⊥ : Ideal R) ⊥
    (fun k hk _ _ ↦ hP k hk)).mp hsub
  have := hP p hp
  have heq : m.under R = p := hle.eq_of_not_lt fun h ↦
    not_disjoint_of_under_lt (Ideal.sInfPrimeCompl P hP) h
      (Set.disjoint_left.mpr fun _ hx ↦ (Ideal.mem_sInfPrimeCompl_iff P hP).mp hx p hp)
  exact ⟨p, hp, by rw [← heq, map_under (Ideal.sInfPrimeCompl P hP) A m]⟩

/-- A prime in a finite family which is maximal under inclusion within that family extends to
a maximal ideal after localizing at the complement of their union. -/
theorem isMaximal_map_sInfPrimeCompl (hfin : P.Finite) {p : Ideal R} (hp : p ∈ P)
    (hmax : ∀ q ∈ P, p ≤ q → p = q) : (p.map (algebraMap R A)).IsMaximal := by
  have hprime := isPrime_map_sInfPrimeCompl (A := A) P hP hp
  obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _ hprime.ne_top
  obtain ⟨q, hq, heq⟩ := exists_eq_map_of_isMaximal_sInfPrimeCompl P hP hfin hm
  have hpq : p ≤ q := by
    rw [← under_map_sInfPrimeCompl (A := A) P hP hp,
      ← under_map_sInfPrimeCompl (A := A) P hP hq, ← heq]
    exact Ideal.comap_mono hle
  rw [hmax q hq hpq, ← heq]
  exact hm

end IsLocalization
