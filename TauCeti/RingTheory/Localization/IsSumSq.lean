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

* `Submonoid.isSumSq_algebraMap_iff`: sums of squares in a localization, without denominators.
* `TauCeti.IsFractionRing.isSumSq_algebraMap_iff`: the case of the fraction ring of a nontrivial
  semiring without zero divisors, for instance the fraction field of a domain.
* `TauCeti.IsFractionRing.exists_div_eq_sum_sq`: from the field of fractions to a larger field.
-/

public section

/-- The image of `a` in the localization of a commutative semiring at a submonoid `M` is a sum of
squares exactly when `m ^ 2 * a` is a sum of squares for some `m ∈ M`. -/
theorem Submonoid.isSumSq_algebraMap_iff {A : Type*} [CommSemiring A] (M : Submonoid A)
    (S : Type*) [CommSemiring S] [Algebra A S] [IsLocalization M S] {a : A} :
    IsSumSq (algebraMap A S a) ↔ ∃ m ∈ M, IsSumSq (m ^ 2 * a) := by
  refine ⟨fun h ↦ ?_, fun ⟨m, hm, h⟩ ↦ ?_⟩
  · obtain ⟨n, q, hq⟩ := TauCeti.isSumSq_iff_exists_eq_sum_sq.1 h
    -- Clear a common denominator `d` of the `q i`.
    obtain ⟨d, hd⟩ := IsLocalization.exist_integer_multiples_of_finite M q
    simp only [IsLocalization.IsInteger, RingHom.mem_rangeS] at hd
    choose g hg using hd
    have key : algebraMap A S (d ^ 2 * a) = algebraMap A S (∑ i, g i ^ 2) := by
      simp only [map_mul, map_pow, map_sum, hg, hq, Algebra.smul_def, mul_pow, Finset.mul_sum]
    -- The relation holds in `A` after multiplication by `c`.
    obtain ⟨c, hc⟩ := (IsLocalization.eq_iff_exists M S).1 key
    refine ⟨c * d, M.mul_mem c.property d.property, ?_⟩
    -- Of the two factors `c`, the inner one is used up by `hc`, and the outer one completes the
    -- square `c * c`, so that the product with the sum of squares is again a sum of squares.
    rw [show (c * d : A) ^ 2 * a = c * (c * (d ^ 2 * a)) by ring, hc, ← mul_assoc]
    exact (IsSumSq.mul_self _).mul (.sum_sq _ _)
  · obtain ⟨u, hu⟩ := (IsLocalization.map_units S ⟨m, hm⟩).exists_left_inv
    have key : algebraMap A S a = u * u * algebraMap A S (m ^ 2 * a) := by
      calc algebraMap A S a = (u * algebraMap A S m) ^ 2 * algebraMap A S a := by
            rw [hu, one_pow, one_mul]
        _ = u * u * algebraMap A S (m ^ 2 * a) := by
            rw [map_mul, map_pow]
            ring
    rw [key]
    exact (IsSumSq.mul_self u).mul (h.map (algebraMap A S))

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
