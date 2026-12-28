/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Ring.SumsOfSquares
public import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.RingTheory.Localization.Integer
import TauCeti.Algebra.Ring.Semireal
import TauCeti.Algebra.Ring.SumsOfSquares

/-!
# Sums of squares in a localization

An element `a` of a commutative semiring `A` becomes a sum of squares in the localization of `A`
at a submonoid `M` exactly when `m ^ 2 * a` is a sum of squares in `A` for some `m ∈ M`: the
squares in the localization have a common denominator. For a domain and its fraction field, this
says that `a` is a sum of squares of fractions exactly when `m ^ 2 * a` is a sum of squares in the
domain for some `m ≠ 0`.

## Main results

* `IsLocalization.exists_mul_sq_eq_sum_sq`: the representation in `R`, with its relation to the
  representation in `S`.
* `IsLocalization.exists_algebraMap_eq_sum_sq_iff`: an element `p` of `R` is a sum of squares
  indexed by a finite type `ι` in `S` exactly when `p * d ^ 2` is one in `R` for some `d ∈ M`.
* `Submonoid.isSumSq_algebraMap_iff`: sums of squares in a localization, without denominators.
* `TauCeti.IsFractionRing.isSumSq_algebraMap_iff`: the case of the fraction ring of a nontrivial
  semiring without zero divisors, for instance the fraction field of a domain.
* `TauCeti.IsFractionRing.exists_div_eq_sum_sq`: from the field of fractions to a larger field.
-/

public section

namespace IsLocalization

variable {R ι : Type*} [CommSemiring R] [Fintype ι] (M : Submonoid R) {S : Type*} [CommSemiring S]
  [Algebra R S] [IsLocalization M S]

/-- If the image of `p` in the localization `S` of `R` at `M` is `∑ i, vᵢ²`, then there are
`d ∈ M` and `rᵢ ∈ R` with `rᵢ / 1 = (d / 1) vᵢ` in `S` and `p d² = ∑ i, rᵢ²` in `R`. -/
theorem exists_mul_sq_eq_sum_sq {p : R} {v : ι → S} (h : algebraMap R S p = ∑ i, v i ^ 2) :
    ∃ d ∈ M, ∃ r : ι → R, (∀ i, algebraMap R S (r i) = algebraMap R S d * v i) ∧
      p * d ^ 2 = ∑ i, r i ^ 2 := by
  obtain ⟨d, hd⟩ := exist_integer_multiples_of_finite M v
  choose r hr using hd
  simp only [Algebra.smul_def] at hr
  have hsum : algebraMap R S (p * d ^ 2) = algebraMap R S (∑ i, r i ^ 2) := by
    simp only [map_mul, map_pow, map_sum, hr, mul_pow, ← Finset.mul_sum, h]
    exact mul_comm _ _
  -- The relation holds in `R` after multiplication by some `e ∈ M`, hence by `e ^ 2`.
  obtain ⟨e, he⟩ := (eq_iff_exists M S).1 hsum
  refine ⟨e * d, mul_mem e.property d.property, fun i ↦ e * r i,
    fun i ↦ by simp only [map_mul, hr, mul_assoc], ?_⟩
  calc p * (e * d) ^ 2 = e * (e * (p * d ^ 2)) := by ring
    _ = ∑ i, (e * r i) ^ 2 := by simp only [he, mul_pow, ← Finset.mul_sum, sq (e : R), mul_assoc]

/-- The image of `p` in the localization `S` of `R` at `M` is a sum of squares indexed by the finite
type `ι` exactly when `p * d ^ 2` is such a sum in `R` for some `d ∈ M`. -/
theorem exists_algebraMap_eq_sum_sq_iff {p : R} :
    (∃ v : ι → S, algebraMap R S p = ∑ i, v i ^ 2) ↔
      ∃ d ∈ M, ∃ r : ι → R, p * d ^ 2 = ∑ i, r i ^ 2 := by
  refine ⟨fun ⟨v, hv⟩ ↦ ?_, fun ⟨d, hd, r, hr⟩ ↦ ⟨fun i ↦ mk' S (r i) ⟨d, hd⟩, ?_⟩⟩
  · obtain ⟨d, hd, r, -, hr⟩ := exists_mul_sq_eq_sum_sq M hv
    exact ⟨d, hd, r, hr⟩
  · refine ((map_units S (⟨d, hd⟩ : M)).pow 2).mul_right_cancel ?_
    calc
      _ = algebraMap R S (p * d ^ 2) := by rw [map_mul, map_pow]
      _ = algebraMap R S (∑ i, r i ^ 2) := congrArg (algebraMap R S) hr
      _ = _ := by
        rw [map_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [← mul_pow, mk'_spec_mk, map_pow]

end IsLocalization

/-- The image of `a` in the localization of a commutative semiring at a submonoid `M` is a sum of
squares exactly when `m ^ 2 * a` is a sum of squares for some `m ∈ M`. -/
theorem Submonoid.isSumSq_algebraMap_iff {A : Type*} [CommSemiring A] (M : Submonoid A)
    (S : Type*) [CommSemiring S] [Algebra A S] [IsLocalization M S] {a : A} :
    IsSumSq (algebraMap A S a) ↔ ∃ m ∈ M, IsSumSq (m ^ 2 * a) := by
  simp only [TauCeti.isSumSq_iff_exists_eq_sum_sq, IsLocalization.exists_algebraMap_eq_sum_sq_iff M,
    mul_comm a]
  exact ⟨fun ⟨n, m, hm, v, hv⟩ ↦ ⟨m, hm, n, v, hv⟩, fun ⟨m, hm, n, v, hv⟩ ↦ ⟨n, m, hm, v, hv⟩⟩

/-- Let `A` be a nontrivial commutative semiring without zero divisors, for instance a commutative
domain. An element `a` of `A` is a sum of squares in the fraction ring of `A` exactly when
`m ^ 2 * a` is a sum of squares in `A` for some `m ≠ 0`. -/
theorem TauCeti.IsFractionRing.isSumSq_algebraMap_iff {A : Type*} [CommSemiring A] [Nontrivial A]
    [NoZeroDivisors A] (K : Type*) [CommSemiring K] [Algebra A K] [IsFractionRing A K] {a : A} :
    IsSumSq (algebraMap A K a) ↔ ∃ m ≠ 0, IsSumSq (m ^ 2 * a) := by
  simp only [(nonZeroDivisors A).isSumSq_algebraMap_iff K,
    mem_nonZeroDivisors_iff_ne_zero]

/-- Let `K` be a semifield of fractions of `A`, and `F` a semifield that contains `A`. If a quotient
`p / q` of elements of `A` is a sum of squares indexed by `ι` in `K`, then it is one in `F`. -/
theorem TauCeti.IsFractionRing.exists_div_eq_sum_sq {A K F ι : Type*} [CommSemiring A]
    [Semifield K] [Algebra A K] [IsFractionRing A K] [Semifield F] [Algebra A F] [FaithfulSMul A F]
    [Fintype ι] {p q : A} (h : ∃ v : ι → K, algebraMap A K p / algebraMap A K q = ∑ i, v i ^ 2) :
    ∃ v : ι → F, algebraMap A F p / algebraMap A F q = ∑ i, v i ^ 2 := by
  obtain ⟨v, hv⟩ := h
  have := (algebraMap A F).domain_nontrivial
  let g : K →+* F := IsLocalization.lift (M := nonZeroDivisors A) fun y ↦ .mk0 _ <|
    (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective A F)).2 (nonZeroDivisors.coe_ne_zero y)
  exact ⟨fun i ↦ g (v i), by simpa [g] using congrArg g hv⟩
