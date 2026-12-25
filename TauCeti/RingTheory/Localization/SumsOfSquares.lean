/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Localization.Defs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.RingTheory.Localization.Integer

/-!
# Sums of squares in a localization

Let `S` be the localization of a commutative semiring `R` at a submonoid `M`. A representation of
an element of `R` as a sum of squares in `S` becomes, after multiplication by the square of a common
denominator, a representation in `R` by the same number of squares.

## Main results

* `IsLocalization.exists_mul_sq_eq_sum_sq`: the representation in `R`, with its relation to the
  representation in `S`.
* `IsLocalization.exists_algebraMap_eq_sum_sq_iff`: an element `p` of `R` is a sum of squares
  indexed by a finite type `ι` in `S` exactly when `p * d ^ 2` is one in `R` for some `d ∈ M`.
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
