/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Valuation.Basic
import TauCeti.Algebra.Ring.GeomSum
import TauCeti.RingTheory.Valuation.Basic
import TauCeti.RingTheory.Valuation.PowSubPow

/-!
# Valuations of geometric sums of power length

In a ring `R` with a valuation `v`, an element `α` with `v α ≤ 1` satisfies
`v (α ^ k - 1) ≤ v (α - 1)` for every `k : ℕ`, so the geometric sum `∑ i ∈ Finset.range d, α ^ i`
differs from `d` by an element of valuation at most `v (α - 1)`. Hence
`v (∑ i ∈ Finset.range d, α ^ i) ≤ max (v (α - 1)) (v (d : R))`. Factoring
`∑ i ∈ Finset.range (d ^ n), α ^ i` inductively via `TauCeti.geom_sum_range_mul` yields the
`n`-th power bound `v (∑ i ∈ Finset.range (d ^ n), α ^ i) ≤ max (v (α - 1)) (v (d : R)) ^ n`,
together with its `AddValuation` counterpart and the induced divisibility criterion whenever `v`
(for example a pullback `v'.comap f`) reflects divisibility by `(d : R) ^ m`.

## Main results

* `Valuation.map_geom_sum_le_max`:
  `v (∑ i ∈ Finset.range d, α ^ i) ≤ max (v (α - 1)) (v (d : R))` when `v α ≤ 1`.
* `Valuation.map_geom_sum_pow_le`:
  `v (∑ i ∈ Finset.range (d ^ n), α ^ i) ≤ max (v (α - 1)) (v (d : R)) ^ n` when `v α ≤ 1`.
* `Valuation.pow_dvd_geom_sum_pow`: divisibility
  `(d : R) ^ m ∣ ∑ i ∈ Finset.range (d ^ n), α ^ i` whenever `v` reflects divisibility by
  `(d : R) ^ m` and `max (v (α - 1)) (v (d : R)) ^ n ≤ v (d : R) ^ m`.
* `AddValuation.min_le_map_geom_sum`, `AddValuation.nsmul_min_le_map_geom_sum_pow`, and
  `AddValuation.pow_dvd_geom_sum_pow`: additive-valuation counterparts.

## Provenance

Adapted from `New.Selmer.le_ellVal_geom_sum` in
`grh/src/Lib/General/NumberTheory/GaussValuation.lean` and `New.Selmer.pow_dvd_geom_sum` in
`grh/src/Lib/General/NumberTheory/CoefficientInclusion.lean` of https://github.com/lsernau/grh-lean
(commit `72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC),
generalized from `intQpBar ℓ` and prime `ℓ` to arbitrary valuations and additive valuations on
rings and arbitrary base `d : ℕ`.
-/

public section

namespace Valuation

variable {R Γ₀ : Type*} [Ring R] [LinearOrderedCommMonoidWithZero Γ₀]

/-- For a valuation `v` on a ring `R` and `α : R` with `v α ≤ 1`, the geometric sum of length `d`
has valuation at most `max (v (α - 1)) (v (d : R))`. -/
theorem map_geom_sum_le_max (v : Valuation R Γ₀) {α : R} (hα : v α ≤ 1) (d : ℕ) :
    v (∑ i ∈ Finset.range d, α ^ i) ≤ max (v (α - 1)) (v (d : R)) := by
  have hsplit : ∑ i ∈ Finset.range d, α ^ i = (∑ i ∈ Finset.range d, (α ^ i - 1)) + (d : R) := by
    simp
  have hdiff : v (∑ i ∈ Finset.range d, (α ^ i - 1)) ≤ v (α - 1) := by
    refine v.map_sum_le fun i _ ↦ ?_
    simpa only [one_pow, mul_one] using v.map_pow_sub_pow_le (y := 1) hα v.map_one.le i
  rw [hsplit]
  exact (v.map_add _ _).trans (max_le_max hdiff le_rfl)

/-- For a valuation `v` on a ring `R` and `α : R` with `v α ≤ 1`, the geometric sum of length
`d ^ n` has valuation at most `max (v (α - 1)) (v (d : R)) ^ n`. -/
theorem map_geom_sum_pow_le (v : Valuation R Γ₀) {α : R} (hα : v α ≤ 1) (d n : ℕ) :
    v (∑ i ∈ Finset.range (d ^ n), α ^ i) ≤ max (v (α - 1)) (v (d : R)) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hαpow : v (α ^ d ^ n) ≤ 1 := (v.map_pow α (d ^ n)).trans_le (pow_le_one' hα _)
    have hsub : v (α ^ d ^ n - 1) ≤ v (α - 1) := by
      simpa only [one_pow, mul_one] using v.map_pow_sub_pow_le (y := 1) hα v.map_one.le (d ^ n)
    have hstep : v (∑ j ∈ Finset.range d, (α ^ d ^ n) ^ j) ≤ max (v (α - 1)) (v (d : R)) :=
      (v.map_geom_sum_le_max hαpow d).trans (max_le_max hsub le_rfl)
    rw [pow_succ, TauCeti.geom_sum_range_mul, map_mul, pow_succ]
    exact mul_le_mul' ih hstep

/-- If a valuation `v` on `R` reflects divisibility by `(d : R) ^ m` and
`max (v (α - 1)) (v (d : R)) ^ n ≤ v (d : R) ^ m`, then `(d : R) ^ m` divides
`∑ i ∈ Finset.range (d ^ n), α ^ i` in `R`. -/
theorem pow_dvd_geom_sum_pow (v : Valuation R Γ₀) {α : R} {d m n : ℕ}
    (hv : ∀ z' : R, v z' ≤ v ((d : R) ^ m) → (d : R) ^ m ∣ z')
    (h : max (v (α - 1)) (v (d : R)) ^ n ≤ v (d : R) ^ m) :
    (d : R) ^ m ∣ ∑ i ∈ Finset.range (d ^ n), α ^ i := by
  refine hv _ ?_
  rw [v.map_pow]
  rcases n with _ | n
  · simpa only [pow_zero, Finset.range_one, Finset.sum_singleton, map_one] using h
  · rcases le_or_gt (v α) 1 with hα | hα
    · exact (v.map_geom_sum_pow_le hα d (n + 1)).trans h
    · have hsub : v (α - 1) = v α := v.map_sub_eq_of_lt_left (v.map_one.symm ▸ hα)
      have hmax : 1 < max (v (α - 1)) (v (d : R)) :=
        hα.trans_le (hsub ▸ le_max_left _ _)
      have hpow : 1 < max (v (α - 1)) (v (d : R)) ^ (n + 1) := by
        rw [pow_succ]
        exact hmax.trans_le (le_mul_of_one_le_left' (one_le_pow₀ hmax.le))
      exact absurd ((hpow.trans_le h).trans_le (pow_le_one' (v.map_natCast_le_one d) m))
        (lt_irrefl 1)

end Valuation

namespace AddValuation

variable {R Γ₀ : Type*} [Ring R] [LinearOrderedAddCommMonoidWithTop Γ₀]

/-- Additive-valuation form of `Valuation.map_geom_sum_le_max`: if `0 ≤ v α`, then
`min (v (α - 1)) (v (d : R)) ≤ v (∑ i ∈ Finset.range d, α ^ i)`. -/
theorem min_le_map_geom_sum (v : AddValuation R Γ₀) {α : R} (hα : 0 ≤ v α) (d : ℕ) :
    min (v (α - 1)) (v (d : R)) ≤ v (∑ i ∈ Finset.range d, α ^ i) :=
  v.toValuation.map_geom_sum_le_max hα d

/-- Additive-valuation form of `Valuation.map_geom_sum_pow_le`: if `0 ≤ v α`, then
`n • min (v (α - 1)) (v (d : R)) ≤ v (∑ i ∈ Finset.range (d ^ n), α ^ i)`. -/
theorem nsmul_min_le_map_geom_sum_pow (v : AddValuation R Γ₀) {α : R} (hα : 0 ≤ v α) (d n : ℕ) :
    n • min (v (α - 1)) (v (d : R)) ≤ v (∑ i ∈ Finset.range (d ^ n), α ^ i) :=
  v.toValuation.map_geom_sum_pow_le hα d n

/-- Additive-valuation form of `Valuation.pow_dvd_geom_sum_pow`: if `v` reflects divisibility by
`(d : R) ^ m` and `m • v (d : R) ≤ n • min (v (α - 1)) (v (d : R))`, then `(d : R) ^ m` divides
`∑ i ∈ Finset.range (d ^ n), α ^ i` in `R`. -/
theorem pow_dvd_geom_sum_pow (v : AddValuation R Γ₀) {α : R} {d m n : ℕ}
    (hv : ∀ z' : R, v ((d : R) ^ m) ≤ v z' → (d : R) ^ m ∣ z')
    (h : m • v (d : R) ≤ n • min (v (α - 1)) (v (d : R))) :
    (d : R) ^ m ∣ ∑ i ∈ Finset.range (d ^ n), α ^ i :=
  v.toValuation.pow_dvd_geom_sum_pow hv h

end AddValuation
