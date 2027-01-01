/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Valuation.Basic
import TauCeti.RingTheory.Valuation.Basic

/-!
# Finite products of elements congruent to one

Let `v` be a valuation. Elements `x` with `v (x - 1) < 1` are congruent to `1` modulo the elements
of value less than `1`. A finite product of such elements is again such an element. If `v x > 1`,
then `(1 - x⁻ᵐ)⁻¹` is such an element for `m ≠ 0`, and so are the finite products of these. For
example, the norms of divided powers for Lusztig's form on a half quantum algebra are such products,
where `x` is a power of the quantum parameter.

## Main results

* `Valuation.map_prod_sub_one_lt_one`: finite products of elements congruent to `1`.
* `Valuation.map_prod_inv_one_sub_inv_pow_sub_one_lt_one`: the products of factors `(1 - x⁻ᵐ)⁻¹`.
-/

public section

namespace Valuation

variable {ι : Type*} {s : Finset ι}

/-- A finite product of elements congruent to `1`, modulo elements of value less than `1`, is
congruent to `1`. -/
theorem map_prod_sub_one_lt_one {R Γ₀ : Type*} [CommRing R] [LinearOrderedCommMonoidWithZero Γ₀]
    [Nontrivial Γ₀] (v : Valuation R Γ₀) {f : ι → R} (hf : ∀ i ∈ s, v (f i - 1) < 1) :
    v (∏ i ∈ s, f i - 1) < 1 :=
  Finset.prod_induction f (fun x ↦ v (x - 1) < 1) (fun _ _ ↦ v.map_mul_sub_one_lt_one)
    (by simp) hf

/-- If `x` has value greater than `1`, then a finite product of factors `(1 - x⁻ᵐ)⁻¹` with `m ≠ 0`
is congruent to `1`, modulo elements of value less than `1`. -/
theorem map_prod_inv_one_sub_inv_pow_sub_one_lt_one {K Γ₀ : Type*} [Field K]
    [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation K Γ₀) {x : K} (hx : 1 < v x) {m : ι → ℕ}
    (hm : ∀ i ∈ s, m i ≠ 0) : v (∏ i ∈ s, (1 - (x ^ m i)⁻¹)⁻¹ - 1) < 1 := by
  refine v.map_prod_sub_one_lt_one fun i hi ↦ v.map_inv_sub_one_lt_one ?_
  rw [sub_sub_cancel_left, Valuation.map_neg, map_inv₀, map_pow]
  exact inv_lt_one_of_one_lt₀ (one_lt_pow₀ hx (hm i hi))

end Valuation
