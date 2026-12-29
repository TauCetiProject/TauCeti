/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.RingTheory.Spectrum.Maximal.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Nat.Choose.Sum
import TauCeti.RingTheory.Spectrum.Maximal.Units

/-!
# Rings with families of elements whose partial sums are units

A ring `R` *has unit subset sums* (`TauCeti.HasUnitSubsetSums R`) if for every `m` there are
elements `a₁, …, a_m` of `R` such that `∑_(i ∈ I) aᵢ` is a unit for every nonempty set `I` of
indices. For a commutative ring this says that `R` is an `S(m)`-ring, in the terminology of
Nesterenko and Suslin, for every `m`. Over such a ring the homology of the units of `R` with
coefficients in the positive homology of the additive group of an `R`-module vanishes; see
`TauCeti.groupHomology.isZero_groupHomology_mulAutRepresentation_succ_units`.

## Main definitions

* `TauCeti.HasUnitSubsetSums R`: the condition on `R`.

## Main results

* `TauCeti.HasUnitSubsetSums.of_infinite_divisionRing`: infinite division rings, and in particular
  infinite fields, have unit subset sums.
* `TauCeti.HasUnitSubsetSums.of_finite_maximalSpectrum`: so do the commutative rings with
  finitely many maximal ideals, all with infinite residue field.
* `TauCeti.HasUnitSubsetSums.infinite`: a nontrivial ring with unit subset sums is infinite,
  so that finite fields do not have unit subset sums.
* `TauCeti.HasUnitSubsetSums.apply_zero_eq_of_forall_units`: a function which is constant on the
  units and whose alternating sums over the partial sums of families of a fixed length vanish takes
  the same value at `0`.

## References

* Yu. P. Nesterenko, A. A. Suslin, *Homology of the full linear group over a local ring, and
  Milnor's K-theory*, Math. USSR-Izv. 34 (1990), 121–145, §1.
-/

public section

open Finset

namespace TauCeti

/-- A semiring `R` **has unit subset sums** if for every `m` there are `m` elements of `R` such
that the sum of every nonempty subfamily is a unit. In the terminology of Nesterenko and Suslin,
`R` is an `S(m)`-ring for every `m`. -/
class HasUnitSubsetSums (R : Type*) [Semiring R] : Prop where
  /-- For every `m` there are `m` elements all of whose nonempty partial sums are units. -/
  exists_fin (R) (m : ℕ) : ∃ a : Fin m → R, ∀ I : Finset (Fin m), I.Nonempty → IsUnit (∑ i ∈ I, a i)

namespace HasUnitSubsetSums

/-- In a ring with unit subset sums, every finite type indexes a family of elements all of whose
nonempty partial sums are units. -/
theorem exists_isUnit_sum (R : Type*) [Semiring R] [HasUnitSubsetSums R] (ι : Type*) [Finite ι] :
    ∃ a : ι → R, ∀ I : Finset ι, I.Nonempty → IsUnit (∑ i ∈ I, a i) := by
  obtain ⟨m, ⟨e⟩⟩ := Finite.exists_equiv_fin ι
  obtain ⟨a, ha⟩ := exists_fin R m
  refine ⟨a ∘ e, fun I hI ↦ ?_⟩
  simpa using ha (I.map e.toEmbedding) (by simpa using hI)

/-- Let `F` be a function on a ring with unit subset sums. If the alternating sums
`∑_I (-1)^|I| F(∑_(i ∉ I) aᵢ)` over families `a` indexed by a nonempty finite type vanish, and `F`
takes the value `e` at every unit, then `F 0 = e`. -/
theorem apply_zero_eq_of_forall_units {R : Type*} [Semiring R] [HasUnitSubsetSums R] {ι : Type*}
    [Fintype ι] [DecidableEq ι] [Nonempty ι] {M : Type*} [AddCommGroup M] (F : R → M)
    (hF : ∀ a : ι → R, ∑ I : Finset ι, (-1 : ℤ) ^ #I • F (∑ i ∈ Iᶜ, a i) = 0) {e : M}
    (he : ∀ c : Rˣ, F c = e) : F 0 = e := by
  -- for a family `a` with unit partial sums, all terms but the one with `I = univ` are known
  obtain ⟨a, ha⟩ := exists_isUnit_sum R ι
  have h : ∑ I : Finset ι, (-1 : ℤ) ^ #I • (F (∑ i ∈ Iᶜ, a i) - e) = 0 := by
    simp_rw [smul_sub, sum_sub_distrib, hF, ← sum_smul, ← powerset_univ]
    rw [sum_powerset_neg_one_pow_card_of_nonempty univ_nonempty, zero_smul, sub_zero]
  rw [sum_eq_single_of_mem univ (mem_univ _) fun I _ hI ↦ ?_] at h
  · simpa [sub_eq_zero, IsUnit.smul_eq_zero] using h
  · obtain ⟨c, hc⟩ := ha Iᶜ (by rwa [← ne_empty_iff_nonempty, Ne, compl_eq_empty_iff])
    rw [← hc, he, sub_self, smul_zero]

/-- The property of having unit subset sums passes along ring homomorphisms. -/
theorem of_ringHom {R S : Type*} [Semiring R] [Semiring S] [HasUnitSubsetSums R] (f : R →+* S) :
    HasUnitSubsetSums S where
  exists_fin m := by
    obtain ⟨a, ha⟩ := exists_fin R m
    exact ⟨f ∘ a, fun I hI ↦ by simpa using (ha I hI).map f⟩

/-- A nontrivial ring with unit subset sums is infinite. -/
theorem infinite (R : Type*) [Ring R] [Nontrivial R] [HasUnitSubsetSums R] : Infinite R := by
  -- if `R` had `q` elements, two of the `q + 1` sums `a₁ + ⋯ + a_j`, `0 ≤ j ≤ q`, would agree, and
  -- their difference `0` would be a unit
  refine not_finite_iff_infinite.1 fun _ ↦ ?_
  have := Fintype.ofFinite R
  obtain ⟨a, ha⟩ := exists_fin R (Fintype.card R)
  let I (j : Fin (Fintype.card R + 1)) : Finset (Fin (Fintype.card R)) := {i | i.castSucc < j}
  obtain ⟨j, l, hjl, h⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun j ↦ ∑ i ∈ I j, a i) (by simp)
  wlog hlt : j < l generalizing j l
  · exact this l j hjl.symm h.symm (hjl.lt_or_gt.resolve_left hlt)
  have hsub : I j ⊆ I l := fun i hi ↦ by
    simp only [I, mem_filter_univ] at hi ⊢
    exact hi.trans hlt
  refine not_isUnit_zero (M₀ := R) ?_
  rw [← sub_eq_zero.2 h.symm, ← sum_sdiff_eq_sub hsub]
  refine ha _ ⟨j.castLT (by omega), ?_⟩
  simpa [I] using hlt

/-- A ring `R` has unit subset sums if for every finite set `T` of elements of `R` there is `b` such
that all `b + t` with `t ∈ T` are units. -/
theorem of_forall_finset {R : Type*} [Semiring R]
    (h : ∀ T : Finset R, ∃ b, ∀ t ∈ T, IsUnit (b + t)) : HasUnitSubsetSums R where
  exists_fin m := by
    induction m with
    | zero => exact ⟨0, fun I hI ↦ (IsEmpty.false hI.choose).elim⟩
    | succ m ih =>
      classical
      obtain ⟨a, ha⟩ := ih
      obtain ⟨b, hb⟩ := h (univ.image fun I : Finset (Fin m) ↦ ∑ i ∈ I, a i)
      refine ⟨Fin.cons b a, fun I hI ↦ ?_⟩
      have hsum : ∑ i ∈ I, (Fin.cons b a : Fin (m + 1) → R) i =
          (if 0 ∈ I then b else 0) + ∑ i with i.succ ∈ I, a i := by
        rw [← sum_ite_mem_eq, Fin.sum_univ_succ, sum_filter]
        simp
      by_cases h0 : 0 ∈ I
      · simpa [hsum, h0] using hb _ (mem_image_of_mem _ (mem_univ _))
      · obtain ⟨i, hi⟩ := hI
        obtain ⟨i, rfl⟩ := Fin.exists_succ_eq_of_ne_zero (ne_of_mem_of_not_mem hi h0)
        simpa [hsum, h0] using ha {i | i.succ ∈ I} ⟨i, by simpa using hi⟩

/-- **Semilocal rings with infinite residue fields have unit subset sums.** -/
instance of_finite_maximalSpectrum {R : Type*} [CommRing R] [Finite (MaximalSpectrum R)]
    [∀ 𝔪 : MaximalSpectrum R, Infinite (R ⧸ 𝔪.asIdeal)] : HasUnitSubsetSums R :=
  of_forall_finset fun T ↦ by
    classical
    -- choose `b` that avoids the elements of `-T` modulo every maximal ideal
    obtain ⟨b, hb⟩ := (exists_forall_isUnit_add_mul_iff (ι := T) (a := fun x ↦ (x : R)) (b := 1)).2
      fun m hm ↦ by
        have : Infinite (R ⧸ m) := ‹∀ 𝔪 : MaximalSpectrum R, Infinite (R ⧸ 𝔪.asIdeal)› ⟨m, hm⟩
        obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset
          (T.image fun x ↦ Ideal.Quotient.mk m (-x))
        obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective t
        refine ⟨t, fun x hx ↦ ht (mem_image.2 ⟨x, x.property, ?_⟩)⟩
        rw [eq_comm, Ideal.Quotient.eq, sub_neg_eq_add, add_comm]
        simpa using hx
    refine ⟨b, fun x hx ↦ ?_⟩
    rw [add_comm]
    simpa using hb ⟨x, hx⟩

/-- Infinite division rings, and in particular infinite fields, have unit subset sums. -/
instance of_infinite_divisionRing {D : Type*} [DivisionRing D] [Infinite D] : HasUnitSubsetSums D :=
  of_forall_finset fun T ↦ by
    classical
    obtain ⟨b, hb⟩ := Infinite.exists_notMem_finset (T.image Neg.neg)
    exact ⟨b, fun x hx ↦ isUnit_iff_ne_zero.2 fun h ↦
      hb (mem_image.2 ⟨x, hx, (eq_neg_of_add_eq_zero_left h).symm⟩)⟩

end HasUnitSubsetSums

end TauCeti
