/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Splits
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.Valuation.Basic
import Mathlib.Data.Finset.Lattice.Fold

/-!
# Root extraction near `1` with controlled valuation

Let `R` be a commutative ring equipped with a valuation `v : Valuation R Γ₀`. For any `x : R` and
`j ≠ 0`, whenever the monic polynomial `g(X) = (X + 1) ^ j - (1 + x)` splits over `R`, it factors
into `j` linear factors whose roots have product `(-1) ^ j * (-x)`, so the product of their
valuations equals `v x`. Selecting a root `y` of minimum valuation yields `(1 + y) ^ j = 1 + x`
with `v y ^ j ≤ v x` (`Valuation.exists_one_add_pow_eq_and_pow_le_of_splits`).

When `v x ≤ 1` and `1 ≤ j ≤ m`, this automatically gives `v y ≤ 1` and `v y ^ m ≤ v x`
(`Valuation.exists_one_add_pow_eq_and_pow_le_of_le_of_splits`). Over an algebraically closed field
`K`, the splitting hypothesis holds automatically (`Valuation.exists_one_add_pow_eq_and_pow_le`,
`Valuation.exists_one_add_pow_eq_and_pow_le_of_le`), and each result has an `AddValuation`
counterpart.

## Main results

* `Valuation.exists_one_add_pow_eq_and_pow_le_of_splits`:
  for `j ≠ 0` and `x : R` with `((X + 1 : R[X]) ^ j - C (1 + x)).Splits`, there exists `y : R`
  with `(1 + y) ^ j = 1 + x` and `v y ^ j ≤ v x`.
* `Valuation.exists_one_add_pow_eq_and_pow_le_of_le_of_splits`:
  for `1 ≤ j ≤ m`, `v x ≤ 1`, and the same splitting hypothesis, there exists `y : R` with
  `(1 + y) ^ j = 1 + x`, `v y ≤ 1`, and `v y ^ m ≤ v x`.
* `Valuation.exists_one_add_pow_eq_and_pow_le` and
  `Valuation.exists_one_add_pow_eq_and_pow_le_of_le`: specializations to an algebraically closed
  field `K`.
* `AddValuation.exists_one_add_pow_eq_and_le_nsmul_of_splits`,
  `AddValuation.exists_one_add_pow_eq_and_le_nsmul_of_le_of_splits`,
  `AddValuation.exists_one_add_pow_eq_and_le_nsmul`, and
  `AddValuation.exists_one_add_pow_eq_and_le_nsmul_of_le`: additive-valuation counterparts.

## Provenance

Adapted from `New.Selmer.exists_one_add_pow_eq` in
`grh/src/Lib/General/NumberTheory/GaussValuation.lean` of https://github.com/lsernau/grh-lean
(commit `72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC),
generalized from `intQpBar ℓ` to arbitrary valuations and additive valuations on commutative rings
(when `(X + 1) ^ j - C (1 + x)` splits) and algebraically closed fields.
-/

public section

open Polynomial

namespace Valuation

section CommRing

variable {R Γ₀ : Type*} [CommRing R] [LinearOrderedCommMonoidWithZero Γ₀]

/-- In a commutative ring `R` with a valuation `v`, if `j ≠ 0` and `(X + 1) ^ j - C (1 + x)` splits
over `R`, then there exists `y : R` such that `(1 + y) ^ j = 1 + x` and `v y ^ j ≤ v x`. -/
theorem exists_one_add_pow_eq_and_pow_le_of_splits (v : Valuation R Γ₀) {j : ℕ} (hj : j ≠ 0)
    {x : R} (hs : ((X + 1 : R[X]) ^ j - C (1 + x)).Splits) :
    ∃ y : R, (1 + y) ^ j = 1 + x ∧ v y ^ j ≤ v x := by
  classical
  rcases subsingleton_or_nontrivial R with hsub | hnontriv
  · exact ⟨0, Subsingleton.elim _ _, by simp [zero_pow hj]⟩
  let g : R[X] := (X + 1) ^ j - C (1 + x)
  have h1_monic : ((X + 1 : R[X]) ^ j).Monic := (monic_X_add_C 1).pow j
  have h1_deg : ((X + 1 : R[X]) ^ j).natDegree = j := by
    rw [← C_1, (monic_X_add_C (1 : R)).natDegree_pow, natDegree_X_add_C, mul_one]
  have hlt : (C (1 + x)).natDegree < ((X + 1 : R[X]) ^ j).natDegree := by
    rw [natDegree_C, h1_deg]
    exact Nat.pos_of_ne_zero hj
  have hg_monic : g.Monic := h1_monic.sub_of_left (degree_lt_degree hlt)
  have hg_deg : g.natDegree = j := (natDegree_sub_eq_left_of_natDegree_lt hlt).trans h1_deg
  obtain ⟨s, hs_eq⟩ := (splits_iff_exists_multiset (f := g)).mp hs
  rw [hg_monic.leadingCoeff, map_one, one_mul] at hs_eq
  have hcard : s.card = j := by
    rw [← hg_deg, hs_eq, natDegree_multiset_prod_X_sub_C_eq_card]
  have hne : s.toFinset.Nonempty := by
    rw [Multiset.toFinset_nonempty, ← Multiset.card_pos, hcard]
    exact Nat.pos_of_ne_zero hj
  obtain ⟨y, hy_mem, hy_min⟩ := s.toFinset.exists_min_image v hne
  have hy_s : y ∈ s := Multiset.mem_toFinset.1 hy_mem
  have hprod : -x = (s.map fun α ↦ -α).prod := by
    have heval := congrArg (eval 0) hs_eq
    simpa only [g, eval_sub, eval_pow, eval_add, eval_X, eval_one, zero_add, one_pow, eval_C,
      sub_add_cancel_left, eval_multiset_prod, Multiset.map_map, Function.comp_def,
      zero_sub] using heval
  have hv_prod : v x = (s.map v).prod := by
    rw [← v.map_neg, hprod, map_multiset_prod, Multiset.map_map]
    simp only [Function.comp_def, Valuation.map_neg]
  have hpow_le : v y ^ j ≤ (s.map v).prod := by
    rw [← hcard]
    have hle : ∀ z ∈ s.map v, v y ≤ z := by
      intro z hz
      obtain ⟨α, hα, rfl⟩ := Multiset.mem_map.1 hz
      exact hy_min α (Multiset.mem_toFinset.2 hα)
    simpa only [Multiset.card_map] using Multiset.pow_card_le_prod hle
  refine ⟨y, ?_, hpow_le.trans_eq hv_prod.symm⟩
  have hroot : g.eval y = 0 := by
    rw [hs_eq, eval_multiset_prod]
    exact Multiset.prod_eq_zero (Multiset.mem_map.2 ⟨X - C y,
      Multiset.mem_map.2 ⟨y, hy_s, rfl⟩, by simp⟩)
  simpa only [g, eval_sub, eval_pow, eval_add, eval_X, eval_one, eval_C, sub_eq_zero,
    add_comm y 1] using hroot

/-- In a commutative ring `R` with a valuation `v`, for `1 ≤ j ≤ m` and `x : R` with `v x ≤ 1`, if
`(X + 1) ^ j - C (1 + x)` splits over `R`, then there exists `y : R` such that
`(1 + y) ^ j = 1 + x`, `v y ≤ 1`, and `v y ^ m ≤ v x`. -/
theorem exists_one_add_pow_eq_and_pow_le_of_le_of_splits (v : Valuation R Γ₀) {j m : ℕ}
    (hj : 1 ≤ j) (hjm : j ≤ m) {x : R} (hx : v x ≤ 1)
    (hs : ((X + 1 : R[X]) ^ j - C (1 + x)).Splits) :
    ∃ y : R, (1 + y) ^ j = 1 + x ∧ v y ≤ 1 ∧ v y ^ m ≤ v x := by
  obtain ⟨y, hy_eq, hy_pow⟩ :=
    v.exists_one_add_pow_eq_and_pow_le_of_splits (Nat.ne_zero_of_lt hj) hs
  have hy1 : v y ≤ 1 :=
    not_lt.1 fun h ↦ (one_lt_pow' h (Nat.ne_zero_of_lt hj)).not_ge (hy_pow.trans hx)
  exact ⟨y, hy_eq, hy1, (pow_le_pow_right_of_le_one' hy1 hjm).trans hy_pow⟩

end CommRing

section IsAlgClosed

variable {K Γ₀ : Type*} [Field K] [IsAlgClosed K] [LinearOrderedCommMonoidWithZero Γ₀]

/-- In an algebraically closed field `K` with a valuation `v`, for every `j ≠ 0` and `x : K` there
exists `y : K` such that `(1 + y) ^ j = 1 + x` and `v y ^ j ≤ v x`. -/
theorem exists_one_add_pow_eq_and_pow_le (v : Valuation K Γ₀) {j : ℕ} (hj : j ≠ 0) (x : K) :
    ∃ y : K, (1 + y) ^ j = 1 + x ∧ v y ^ j ≤ v x :=
  v.exists_one_add_pow_eq_and_pow_le_of_splits hj (IsAlgClosed.splits _)

/-- In an algebraically closed field `K` with a valuation `v`, for `1 ≤ j ≤ m` and `x : K` with
`v x ≤ 1`, there exists `y : K` such that `(1 + y) ^ j = 1 + x`, `v y ≤ 1`, and `v y ^ m ≤ v x`. -/
theorem exists_one_add_pow_eq_and_pow_le_of_le (v : Valuation K Γ₀) {j m : ℕ} (hj : 1 ≤ j)
    (hjm : j ≤ m) {x : K} (hx : v x ≤ 1) :
    ∃ y : K, (1 + y) ^ j = 1 + x ∧ v y ≤ 1 ∧ v y ^ m ≤ v x :=
  v.exists_one_add_pow_eq_and_pow_le_of_le_of_splits hj hjm hx (IsAlgClosed.splits _)

end IsAlgClosed

end Valuation

-- `AddValuation R Γ₀` is definitionally `Valuation R (Multiplicative Γ₀ᵒᵈ)`.
-- Thus `toValuation` reverses inequalities and turns additive zero and natural multiples
-- into multiplicative one and powers.
namespace AddValuation

section CommRing

variable {R Γ₀ : Type*} [CommRing R] [LinearOrderedAddCommMonoidWithTop Γ₀]

/-- Additive-valuation form of `Valuation.exists_one_add_pow_eq_and_pow_le_of_splits`: if `j ≠ 0`
and `(X + 1) ^ j - C (1 + x)` splits over `R`, there exists `y : R` with `(1 + y) ^ j = 1 + x` and
`v x ≤ j • v y`. -/
theorem exists_one_add_pow_eq_and_le_nsmul_of_splits (v : AddValuation R Γ₀) {j : ℕ} (hj : j ≠ 0)
    {x : R} (hs : ((X + 1 : R[X]) ^ j - C (1 + x)).Splits) :
    ∃ y : R, (1 + y) ^ j = 1 + x ∧ v x ≤ j • v y :=
  v.toValuation.exists_one_add_pow_eq_and_pow_le_of_splits hj hs

/-- Additive-valuation form of `Valuation.exists_one_add_pow_eq_and_pow_le_of_le_of_splits`: for
`1 ≤ j ≤ m`, `0 ≤ v x`, and `((X + 1) ^ j - C (1 + x)).Splits`, there exists `y : R` with
`(1 + y) ^ j = 1 + x`, `0 ≤ v y`, and `v x ≤ m • v y`. -/
theorem exists_one_add_pow_eq_and_le_nsmul_of_le_of_splits (v : AddValuation R Γ₀) {j m : ℕ}
    (hj : 1 ≤ j) (hjm : j ≤ m) {x : R} (hx : 0 ≤ v x)
    (hs : ((X + 1 : R[X]) ^ j - C (1 + x)).Splits) :
    ∃ y : R, (1 + y) ^ j = 1 + x ∧ 0 ≤ v y ∧ v x ≤ m • v y :=
  v.toValuation.exists_one_add_pow_eq_and_pow_le_of_le_of_splits hj hjm hx hs

end CommRing

section IsAlgClosed

variable {K Γ₀ : Type*} [Field K] [IsAlgClosed K] [LinearOrderedAddCommMonoidWithTop Γ₀]

/-- Additive-valuation form of `Valuation.exists_one_add_pow_eq_and_pow_le`: for `j ≠ 0` and
`x : K`, there exists `y : K` with `(1 + y) ^ j = 1 + x` and `v x ≤ j • v y`. -/
theorem exists_one_add_pow_eq_and_le_nsmul (v : AddValuation K Γ₀) {j : ℕ} (hj : j ≠ 0) (x : K) :
    ∃ y : K, (1 + y) ^ j = 1 + x ∧ v x ≤ j • v y :=
  v.toValuation.exists_one_add_pow_eq_and_pow_le hj x

/-- Additive-valuation form of `Valuation.exists_one_add_pow_eq_and_pow_le_of_le`: for `1 ≤ j ≤ m`
and `0 ≤ v x`, there exists `y : K` with `(1 + y) ^ j = 1 + x`, `0 ≤ v y`, and `v x ≤ m • v y`. -/
theorem exists_one_add_pow_eq_and_le_nsmul_of_le (v : AddValuation K Γ₀) {j m : ℕ} (hj : 1 ≤ j)
    (hjm : j ≤ m) {x : K} (hx : 0 ≤ v x) :
    ∃ y : K, (1 + y) ^ j = 1 + x ∧ 0 ≤ v y ∧ v x ≤ m • v y :=
  v.toValuation.exists_one_add_pow_eq_and_pow_le_of_le hj hjm hx

end IsAlgClosed

end AddValuation
