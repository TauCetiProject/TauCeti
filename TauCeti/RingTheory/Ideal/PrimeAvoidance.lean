/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Ideal.Operations

/-!
# Prime avoidance

Mathlib's `Ideal.subset_union_prime` is prime avoidance for an ideal: an ideal contained in a
finite union of primes is contained in one of them. This file proves two variants.

The first is the version for a coset `a + I` of an ideal, due to Davis: if no prime `p` of a finite
family contains both `a` and `I`, then some element of `a + I` lies outside every `p`. It is the
step used to move an element of a unimodular row outside every minimal prime of a noetherian ring by
elementary operations, which drives Bass's bound on the stable range of a commutative noetherian
ring by its Krull dimension.

The second avoids, besides the primes of a finite family, one further ideal `J` that need not be
prime. With `J` the ideal of elements vanishing at a prime `p` to order at least two, it gives an
element of `p` that vanishes there to order exactly one and lies outside finitely many other primes.
With `J = 0` it gives a nonzero element of an ideal outside finitely many primes, for instance a
denominator of a fraction. These are the approximation steps for valuations centred at the primes of
height one of a domain.

## Main results

* `Ideal.exists_mem_forall_add_notMem`: coset prime avoidance.
* `Ideal.exists_mem_notMem_of_finite`: an ideal contained neither in an ideal `J` nor in any prime
  of a finite family has an element outside all of them.

## References

* I. Kaplansky, *Commutative Rings*, revised edition, University of Chicago Press (1974),
  Theorem 124.
-/

public section

namespace Ideal

variable {R : Type*} [CommRing R]

/-- **Prime avoidance for a coset** (Davis). Let `S` be a finite set of prime ideals of a
commutative ring, `I` an ideal and `a` an element such that no `p ∈ S` contains both `a` and `I`.
Then some element `a + y` of the coset `a + I` lies outside every `p ∈ S`. -/
theorem exists_mem_forall_add_notMem {S : Set (Ideal R)} (hS : S.Finite)
    (hSp : ∀ p ∈ S, p.IsPrime) {I : Ideal R} {a : R} (h : ∀ p ∈ S, a ∈ p → ¬I ≤ p) :
    ∃ y ∈ I, ∀ p ∈ S, a + y ∉ p := by
  classical
  -- It suffices to avoid the maximal members of `S`, which are pairwise incomparable. Split them
  -- into those that contain `a` (`A`) and those that do not (`B`).
  have hM : {p | Maximal (· ∈ S) p}.Finite := hS.subset fun _ hp ↦ hp.prop
  set A := hM.toFinset.filter (a ∈ ·)
  set B := hM.toFinset.filter (a ∉ ·)
  -- Some `y ∈ I` lies in every member of `B` and outside every member of `A`: otherwise prime
  -- avoidance puts `I ⊓ ⨅ B` inside some `p ∈ A`, so `p` contains `I` or a member of `B`.
  have hJ : ¬∃ p ∈ A, I ⊓ B.inf id ≤ id p := by
    rintro ⟨p, hpA, hp⟩
    obtain ⟨hpM, hap⟩ := Finset.mem_filter.mp hpA
    have hpM := hM.mem_toFinset.mp hpM
    rcases (hSp p hpM.prop).inf_le.mp hp with hIp | hBp
    · exact h p hpM.prop hap hIp
    obtain ⟨q, hqB, hqp⟩ := (hSp p hpM.prop).inf_le'.mp hBp
    obtain ⟨hqM, haq⟩ := Finset.mem_filter.mp hqB
    exact haq ((hM.mem_toFinset.mp hqM).2 hpM.prop hqp hap)
  rw [← subset_union_prime (f := id) ⊤ ⊤
    fun p hp _ _ ↦ hSp p (hM.mem_toFinset.mp (Finset.mem_filter.mp hp).1).prop] at hJ
  obtain ⟨y, ⟨hyI, hyB⟩, hyA⟩ := Set.not_subset.mp hJ
  simp only [Set.mem_iUnion, id, SetLike.mem_coe, not_exists] at hyA
  refine ⟨y, hyI, fun p hp hayp ↦ ?_⟩
  obtain ⟨m, hpm, hm⟩ := hS.exists_le_maximal hp
  have hmM : m ∈ hM.toFinset := hM.mem_toFinset.mpr hm
  by_cases ham : a ∈ m
  · exact hyA m (Finset.mem_filter.mpr ⟨hmM, ham⟩) ((m.add_mem_iff_right ham).mp (hpm hayp))
  · exact ham ((m.add_mem_iff_left (Submodule.mem_finsetInf.mp hyB m
      (Finset.mem_filter.mpr ⟨hmM, ham⟩))).mp (hpm hayp))

/-- **Prime avoidance with one further ideal**, which need not be prime. If `I` is contained neither
in `J` nor in any of the primes `f i`, `i ∈ T`, with `T` finite, then some element of `I` lies
outside all of them. -/
theorem exists_mem_notMem_of_finite {ι : Type*} {f : ι → Ideal R} {T : Set ι} (hT : T.Finite)
    (hf : ∀ i ∈ T, (f i).IsPrime) {I J : Ideal R} (hJ : ¬I ≤ J) (hI : ∀ i ∈ T, ¬I ≤ f i) :
    ∃ a ∈ I, a ∉ J ∧ ∀ i ∈ T, a ∉ f i := by
  classical
  have h : ¬(I : Set R) ⊆ J ∪ J ∪ ⋃ p ∈ (↑(hT.toFinset.image f) : Set (Ideal R)), p := by
    refine mt (subset_union_prime' (f := id) (a := J) (b := J) ?_).mp ?_
    · simpa using hf
    · simpa [hJ] using hI
  obtain ⟨a, ha, ha'⟩ := Set.not_subset.mp h
  simp only [Set.mem_union, Set.mem_iUnion, not_or, not_exists] at ha'
  exact ⟨a, ha, ha'.1.1, fun i hi ↦ ha'.2 (f i) (by simpa using ⟨i, hi, rfl⟩)⟩

end Ideal
