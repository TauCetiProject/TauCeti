/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.RingTheory.ClassGroup.Basic
public import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas

/-!
# Prime-complement intersections and torsion ideal classes in Dedekind domains

Let `R` be a Dedekind domain and `w : IsDedekindDomain.HeightOneSpectrum R` a nonzero prime ideal.
We characterize when the ideal class `[w]` in `ClassGroup R` has finite order in terms of elements
vanishing solely at `w`, and deduce that subsets of `HeightOneSpectrum R` are separated by the
intersections of their prime complements `⨅ u (_ : P u), u.asIdeal.primeCompl`.

## Main results

* `TauCeti.HeightOneSpectrum.isOfFinOrder_classGroupMk0_iff_exists_pow_isPrincipal`: `[w]` has
  finite order in `ClassGroup R` iff some positive power `w.asIdeal ^ n` is principal.
* `TauCeti.HeightOneSpectrum.exists_ne_zero_mem_iff_eq_of_isOfFinOrder`: if `[w]` has finite
  order in `ClassGroup R`, there is a nonzero `y : R` belonging to `u.asIdeal` iff `u = w`.
* `TauCeti.HeightOneSpectrum.isOfFinOrder_classGroupMk0_iff_exists_mem_iff_eq`: `[w]` has finite
  order in `ClassGroup R` iff there exists a nonzero `y : R` belonging to `u.asIdeal` iff `u = w`.
* `TauCeti.HeightOneSpectrum.exists_ne_zero_mem_iff_mem_finset`: for any finite set `S` of
  height-one primes whose classes have finite order, there is a nonzero `y : R` belonging to
  `u.asIdeal` iff `u ∈ S`.
* `TauCeti.HeightOneSpectrum.disjoint_iInf_primeCompl_iff_of_isOfFinOrder` and
  `TauCeti.HeightOneSpectrum.iInf_primeCompl_le_primeCompl_iff_of_isOfFinOrder`: when `[w]` has
  finite order, `⨅ u (_ : P u), u.asIdeal.primeCompl` is disjoint from `w.asIdeal` (equivalently,
  contained in `w.asIdeal.primeCompl`) iff `P w` holds.
* `TauCeti.HeightOneSpectrum.disjoint_iInf_primeCompl_iff`: specialization to Dedekind domains with
  finite class group (in particular, rings of integers of number fields).
* `TauCeti.HeightOneSpectrum.iInf_primeCompl_le_iInf_primeCompl_iff` and
  `TauCeti.HeightOneSpectrum.iInf_primeCompl_injective`: when every height-one prime has finite
  order in `ClassGroup R`, subsets of `HeightOneSpectrum R` are uniquely determined by the
  intersection of their prime complements.

Adapted and generalized from `New.GaloisRep.disjoint_iInf_primeCompl_iff` in
`src/Lib/GaloisRep/Main/SeedRepresentation.lean` of [grh-lean](https://github.com/lsernau/grh-lean)
(commit `cf8d57980d503952316f62ee86a46790e7d60e8c`, Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

namespace TauCeti.HeightOneSpectrum

open IsDedekindDomain
open scoped nonZeroDivisors

variable {R : Type*} [CommRing R] [IsDedekindDomain R]

/-- The class of a height-one prime `w` in `ClassGroup R` has finite order if and only if some
positive power of `w.asIdeal` is principal. -/
theorem isOfFinOrder_classGroupMk0_iff_exists_pow_isPrincipal (w : HeightOneSpectrum R) :
    IsOfFinOrder (ClassGroup.mk0 ⟨w.asIdeal, mem_nonZeroDivisors_of_ne_zero w.ne_bot⟩) ↔
      ∃ n : ℕ, 0 < n ∧ (w.asIdeal ^ n).IsPrincipal := by
  rw [isOfFinOrder_iff_pow_eq_one]
  refine exists_congr fun n ↦ and_congr_right fun _ ↦ ?_
  rw [← map_pow, ClassGroup.mk0_eq_one_iff]
  rfl

/-- If the ideal class of `w` has finite order in `ClassGroup R`, there is a nonzero element of `R`
lying in `w.asIdeal` and in no other height-one prime ideal. -/
theorem exists_ne_zero_mem_iff_eq_of_isOfFinOrder {w : HeightOneSpectrum R}
    (hw : IsOfFinOrder (ClassGroup.mk0 ⟨w.asIdeal, mem_nonZeroDivisors_of_ne_zero w.ne_bot⟩)) :
    ∃ y : R, y ≠ 0 ∧ ∀ u : HeightOneSpectrum R, y ∈ u.asIdeal ↔ u = w := by
  obtain ⟨n, hn, ⟨y, hy⟩⟩ :=
    (isOfFinOrder_classGroupMk0_iff_exists_pow_isPrincipal w).mp hw
  refine ⟨y, fun hy0 ↦ pow_ne_zero n w.ne_bot (by simp [hy, hy0]), fun u ↦ ?_⟩
  rw [← Submodule.span_singleton_le_iff_mem, ← hy]
  refine ⟨fun hle ↦ HeightOneSpectrum.ext
    (w.isMaximal.eq_of_le u.isPrime.ne_top (u.isPrime.le_of_pow_le hle)).symm,
    fun h ↦ h ▸ Ideal.pow_le_self hn.ne'⟩

/-- The class of a height-one prime `w` has finite order in `ClassGroup R` if and only if there is a
nonzero element of `R` belonging to `w.asIdeal` and to no other height-one prime ideal. -/
theorem isOfFinOrder_classGroupMk0_iff_exists_mem_iff_eq (w : HeightOneSpectrum R) :
    IsOfFinOrder (ClassGroup.mk0 ⟨w.asIdeal, mem_nonZeroDivisors_of_ne_zero w.ne_bot⟩) ↔
      ∃ y : R, y ≠ 0 ∧ ∀ u : HeightOneSpectrum R, y ∈ u.asIdeal ↔ u = w := by
  refine ⟨exists_ne_zero_mem_iff_eq_of_isOfFinOrder, ?_⟩
  rintro ⟨y, hy0, hy⟩
  rw [isOfFinOrder_classGroupMk0_iff_exists_pow_isPrincipal]
  have hI : Ideal.span {y} ≠ ⊥ := mt Ideal.span_singleton_eq_bot.mp hy0
  have hfac :
      ∀ p ∈ UniqueFactorizationMonoid.normalizedFactors (Ideal.span {y}), p = w.asIdeal := by
    intro p hp
    have hprime := UniqueFactorizationMonoid.prime_of_normalized_factor p hp
    have hp_prime : p.IsPrime := Ideal.isPrime_of_prime hprime
    have hp_ne_bot : p ≠ ⊥ := hprime.ne_zero
    have hy_mem : y ∈ p :=
      (Ideal.span_singleton_le_iff_mem p).mp
        (Ideal.dvd_iff_le.mp (UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hp))
    exact congrArg HeightOneSpectrum.asIdeal ((hy ⟨p, hp_prime, hp_ne_bot⟩).mp hy_mem)
  set n := (UniqueFactorizationMonoid.normalizedFactors (Ideal.span {y})).card
  have hpow : Ideal.span {y} = w.asIdeal ^ n := by
    rw [← Ideal.prod_normalizedFactors_eq_self hI,
      Multiset.eq_replicate_card.mpr hfac, Multiset.prod_replicate]
  refine ⟨n, Nat.pos_of_ne_zero fun hn ↦ ?_, ⟨y, hpow.symm⟩⟩
  rw [hn, pow_zero, Ideal.one_eq_top] at hpow
  exact w.isPrime.ne_top
    (eq_top_iff.mpr (hpow ▸ (Ideal.span_singleton_le_iff_mem w.asIdeal).mpr ((hy w).mpr rfl)))

/-- For any finite set `S` of height-one primes whose classes have finite order in `ClassGroup R`,
there is a nonzero element of `R` belonging to `u.asIdeal` if and only if `u ∈ S`. -/
theorem exists_ne_zero_mem_iff_mem_finset {S : Finset (HeightOneSpectrum R)}
    (hS : ∀ w ∈ S,
      IsOfFinOrder (ClassGroup.mk0 ⟨w.asIdeal, mem_nonZeroDivisors_of_ne_zero w.ne_bot⟩)) :
    ∃ y : R, y ≠ 0 ∧ ∀ u : HeightOneSpectrum R, y ∈ u.asIdeal ↔ u ∈ S := by
  classical
  choose f hf0 hf using fun w : S ↦ exists_ne_zero_mem_iff_eq_of_isOfFinOrder (hS w w.property)
  refine ⟨∏ w ∈ S.attach, f w, Finset.prod_ne_zero_iff.mpr fun w _ ↦ hf0 w, fun u ↦ ?_⟩
  rw [u.isPrime.prod_mem_iff]
  simp only [Finset.mem_attach, true_and, Subtype.exists, hf]
  exact ⟨fun ⟨_, hw, huw⟩ ↦ huw ▸ hw, fun hu ↦ ⟨u, hu, rfl⟩⟩

/-- When `[w]` has finite order in `ClassGroup R`, the submonoid of elements lying outside every
prime satisfying `P` is contained in `w.asIdeal.primeCompl` if and only if `P w` holds. -/
theorem iInf_primeCompl_le_primeCompl_iff_of_isOfFinOrder {P : HeightOneSpectrum R → Prop}
    {w : HeightOneSpectrum R}
    (hw : IsOfFinOrder (ClassGroup.mk0 ⟨w.asIdeal, mem_nonZeroDivisors_of_ne_zero w.ne_bot⟩)) :
    (⨅ (u : HeightOneSpectrum R) (_ : P u), u.asIdeal.primeCompl : Submonoid R) ≤
      w.asIdeal.primeCompl ↔ P w := by
  refine ⟨fun hle ↦ ?_, fun hPw ↦ iInf₂_le w hPw⟩
  by_contra hPw
  obtain ⟨y, -, hy⟩ := exists_ne_zero_mem_iff_eq_of_isOfFinOrder hw
  have hy_mem :
      y ∈ (⨅ (u : HeightOneSpectrum R) (_ : P u), u.asIdeal.primeCompl : Submonoid R) := by
    simp only [Submonoid.mem_iInf, Ideal.mem_primeCompl_iff]
    exact fun u hPu hyu ↦ hPw ((hy u).mp hyu ▸ hPu)
  exact hle hy_mem ((hy w).mpr rfl)

/-- When `[w]` has finite order in `ClassGroup R`, the submonoid of elements lying outside every
prime satisfying `P` is disjoint from `w.asIdeal` if and only if `P w` holds. -/
theorem disjoint_iInf_primeCompl_iff_of_isOfFinOrder {P : HeightOneSpectrum R → Prop}
    {w : HeightOneSpectrum R}
    (hw : IsOfFinOrder (ClassGroup.mk0 ⟨w.asIdeal, mem_nonZeroDivisors_of_ne_zero w.ne_bot⟩)) :
    Disjoint (⨅ (u : HeightOneSpectrum R) (_ : P u), u.asIdeal.primeCompl : Submonoid R).carrier
        (w.asIdeal : Set R) ↔ P w := by
  rw [Set.disjoint_left, ← iInf_primeCompl_le_primeCompl_iff_of_isOfFinOrder (P := P) hw]
  rfl

/-- In a Dedekind domain with finite class group, the submonoid of elements lying outside every
prime satisfying `P` is disjoint from `w.asIdeal` if and only if `P w` holds. -/
theorem disjoint_iInf_primeCompl_iff [Finite (ClassGroup R)]
    (P : HeightOneSpectrum R → Prop) (w : HeightOneSpectrum R) :
    Disjoint (⨅ (u : HeightOneSpectrum R) (_ : P u), u.asIdeal.primeCompl : Submonoid R).carrier
        (w.asIdeal : Set R) ↔ P w :=
  disjoint_iInf_primeCompl_iff_of_isOfFinOrder (isOfFinOrder_of_finite _)

/-- When every height-one prime class has finite order in `ClassGroup R`, inclusion of
prime-complement intersections reverses inclusion of the defining predicates. -/
theorem iInf_primeCompl_le_iInf_primeCompl_iff
    (hfin : ∀ w : HeightOneSpectrum R,
      IsOfFinOrder (ClassGroup.mk0 ⟨w.asIdeal, mem_nonZeroDivisors_of_ne_zero w.ne_bot⟩))
    {P Q : HeightOneSpectrum R → Prop} :
    (⨅ (u : HeightOneSpectrum R) (_ : P u), u.asIdeal.primeCompl : Submonoid R) ≤
      (⨅ (u : HeightOneSpectrum R) (_ : Q u), u.asIdeal.primeCompl : Submonoid R) ↔
      ∀ w, Q w → P w := by
  simp only [le_iInf_iff, iInf_primeCompl_le_primeCompl_iff_of_isOfFinOrder (hfin _)]

/-- When every height-one prime class has finite order in `ClassGroup R`, the map sending a set of
height-one primes to the intersection of their prime complements is injective. -/
theorem iInf_primeCompl_injective
    (hfin : ∀ w : HeightOneSpectrum R,
      IsOfFinOrder (ClassGroup.mk0 ⟨w.asIdeal, mem_nonZeroDivisors_of_ne_zero w.ne_bot⟩)) :
    Function.Injective fun S : Set (HeightOneSpectrum R) ↦
      (⨅ u ∈ S, u.asIdeal.primeCompl : Submonoid R) := by
  intro S T hST
  ext w
  constructor
  · exact (iInf_primeCompl_le_iInf_primeCompl_iff hfin).mp hST.ge w
  · exact (iInf_primeCompl_le_iInf_primeCompl_iff hfin).mp hST.le w

end TauCeti.HeightOneSpectrum
