/-
Copyright (c) 2026 GromovWitten Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GromovWitten Contributors, Codex
-/
module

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

variable {R S ι : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [Finite ι] (q : ι → Ideal R) [∀ i, (q i).IsPrime]
    [IsLocalization (⨅ i, (q i).primeCompl) S]

omit [Finite ι] in
/-- Each prime misses the intersection of all the prime complements in the family. -/
theorem Ideal.disjoint_iInf_primeCompl (i : ι) :
    Disjoint ((⨅ j, (q j).primeCompl : Submonoid R) : Set R) (q i : Set R) :=
  Set.disjoint_left.mpr fun _ hx hy ↦
    (Ideal.mem_primeCompl_iff.mp (Submonoid.mem_iInf.mp hx i)) hy

namespace IsLocalization

omit [Finite ι] in
/-- Each prime in the family contracts back to itself after extension. -/
theorem under_map_iInf_primeCompl (i : ι) :
    ((q i).map (algebraMap R S)).under R = q i :=
  under_map_of_isPrime_disjoint (⨅ j, (q j).primeCompl) S inferInstance
    (Ideal.disjoint_iInf_primeCompl q i)

/-- Every maximal ideal of a localization at the complement of a finite union of prime ideals
is the extension of one of these prime ideals. -/
theorem exists_eq_map_of_isMaximal_iInf_primeCompl {m : Ideal S} (hm : m.IsMaximal) :
    ∃ i, m = (q i).map (algebraMap R S) := by
  classical
  have hd := (disjoint_under_iff (⨅ i, (q i).primeCompl) S m).2 hm.ne_top
  have hsub : (m.under R : Set R) ⊆ ⋃ i, (q i : Set R) := by
    intro x hx
    by_contra hn
    simp only [Set.mem_iUnion, not_exists] at hn
    exact Set.disjoint_left.mp hd (Submonoid.mem_iInf.mpr fun i ↦
      Ideal.mem_primeCompl_iff.mpr (hn i)) hx
  obtain ⟨i, -⟩ := Set.mem_iUnion.mp (hsub (m.under R).zero_mem)
  have hsub' : (m.under R : Set R) ⊆ ⋃ j ∈ (Set.univ : Set ι), (q j : Set R) := by
    simpa using hsub
  obtain ⟨j, -, hj⟩ := (Ideal.subset_union_prime_finite Set.finite_univ i i
    (fun k _ _ _ ↦ inferInstance)).mp hsub'
  have hq := isPrime_of_isPrime_disjoint (⨅ i, (q i).primeCompl) S (q j)
    inferInstance (Ideal.disjoint_iInf_primeCompl q j)
  refine ⟨j, hm.eq_of_le hq.ne_top ?_⟩
  simpa only [map_under (⨅ i, (q i).primeCompl) S m] using
    Ideal.map_mono (f := algebraMap R S) hj

/-- A prime in a finite family which is maximal under inclusion within that family extends to
a maximal ideal after localizing at the complement of their union. -/
theorem isMaximal_map_iInf_primeCompl (i : ι) (hi : ∀ j, q i ≤ q j → q i = q j) :
    ((q i).map (algebraMap R S)).IsMaximal := by
  have hp := isPrime_of_isPrime_disjoint (⨅ i, (q i).primeCompl) S (q i)
    inferInstance (Ideal.disjoint_iInf_primeCompl q i)
  obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _ hp.ne_top
  obtain ⟨j, hj⟩ := exists_eq_map_of_isMaximal_iInf_primeCompl q hm
  have hq : q i ≤ q j := by
    rw [← under_map_iInf_primeCompl (S := S) q i,
      ← under_map_iInf_primeCompl (S := S) q j, ← hj]
    exact Ideal.comap_mono hle
  rw [hi j hq, ← hj]
  exact hm

end IsLocalization
