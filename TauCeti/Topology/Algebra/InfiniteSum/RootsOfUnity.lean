/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Group.Defs
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import TauCeti.RingTheory.RootsOfUnity.Orthogonality
import TauCeti.Topology.Algebra.InfiniteSum.Basic

/-!
# Filtering a series by roots of unity

Let `ζ` be a primitive `m`-th root of unity. Twisting a series `∑ f k` by the characters
`k ↦ (ζ ^ i) ^ k`, `i < m`, and adding the twisted sums keeps exactly the terms with `m ∣ k`,
multiplied by `m`, because `∑_{i < m} (ζ ^ k) ^ i` is `m` when `m ∣ k` and `0` otherwise.

## Main results

* `IsPrimitiveRoot.hasSum_natCast_mul_apply_mul`: if `∑ₖ (ζ ^ i) ^ k f k = aᵢ` for every `i < m`,
  then `∑ⱼ m f (m j) = ∑_{i < m} aᵢ`.
* `HasSum.two_smul_apply_two_mul`, `HasSum.two_smul_apply_two_mul_add_one`: the even and the odd
  terms of a series in a module with continuous addition (for the odd terms also continuous
  negation), from the twist by the sign `(-1)ᵏ`: if `∑ₖ f k = s` and `∑ₖ (-1)ᵏ f k = t`, then
  `∑ⱼ 2 f (2j) = s + t` and `∑ⱼ 2 f (2j + 1) = s - t`.
-/

public section

open Finset

namespace IsPrimitiveRoot

variable {R : Type*} [CommSemiring R] [IsCancelMulZero R] [TopologicalSpace R] [ContinuousAdd R]

/-- **Roots-of-unity filter for series.** For a primitive `m`-th root of unity `ζ`, if the twisted
series `∑ₖ (ζ ^ i) ^ k f k` has the sum `a i` for every `i < m`, then the series of the terms
`m f (m j)` has the sum `∑_{i < m} a i`. -/
theorem hasSum_natCast_mul_apply_mul {ζ : R} {m : ℕ} (hζ : IsPrimitiveRoot ζ m)
    {f a : ℕ → R} (h : ∀ i ∈ range m, HasSum (fun k ↦ (ζ ^ i) ^ k * f k) (a i)) :
    HasSum (fun j ↦ (m : R) * f (m * j)) (∑ i ∈ range m, a i) := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp
  have hsum : HasSum (fun k ↦ if m ∣ k then (m : R) * f k else 0) (∑ i ∈ range m, a i) := by
    convert hasSum_sum h using 1
    ext k
    simp_rw [pow_right_comm ζ _ k, ← sum_mul, hζ.sum_range_pow_pow_eq, ite_mul, zero_mul]
  exact (TauCeti.hasSum_ite_dvd_iff hm (fun k ↦ (m : R) * f k) _).mpr hsum

end IsPrimitiveRoot

namespace HasSum

variable {R E : Type*} [Ring R] [AddCommGroup E] [Module R E] [TopologicalSpace E]
  {f : ℕ → E} {s t : E}

/-- **The even terms of a series**: if `∑ₖ f k = s` and `∑ₖ (-1)ᵏ f k = t`, then
`∑ⱼ 2 f (2j) = s + t`. -/
theorem two_smul_apply_two_mul [ContinuousAdd E] (h : HasSum f s)
    (h' : HasSum (fun k ↦ (-1 : R) ^ k • f k) t) :
    HasSum (fun j ↦ (2 : R) • f (2 * j)) (s + t) := by
  have hinj : Function.Injective fun j : ℕ ↦ 2 * j := mul_right_injective₀ two_ne_zero
  refine ((hinj.hasSum_iff fun k hk ↦ ?_).2 (h.add h')).congr_fun fun j ↦ ?_
  · rw [(Nat.not_even_iff_odd.1 fun hj ↦ hk <|
      (even_iff_exists_two_mul.1 hj).imp fun _ ↦ Eq.symm).neg_one_pow, neg_one_smul, add_neg_cancel]
  · rw [Function.comp_apply, (even_two_mul j).neg_one_pow, one_smul, two_smul R]

/-- **The odd terms of a series**: if `∑ₖ f k = s` and `∑ₖ (-1)ᵏ f k = t`, then
`∑ⱼ 2 f (2j + 1) = s - t`. -/
theorem two_smul_apply_two_mul_add_one [IsTopologicalAddGroup E] (h : HasSum f s)
    (h' : HasSum (fun k ↦ (-1 : R) ^ k • f k) t) :
    HasSum (fun j ↦ (2 : R) • f (2 * j + 1)) (s - t) := by
  have hinj : Function.Injective fun j : ℕ ↦ 2 * j + 1 := fun i j hij ↦ by simpa using hij
  refine ((hinj.hasSum_iff fun k hk ↦ ?_).2 (h.sub h')).congr_fun fun j ↦ ?_
  · rw [(Nat.not_odd_iff_even.1 fun ⟨j, hj⟩ ↦ hk ⟨j, hj.symm⟩).neg_one_pow, one_smul, sub_self]
  · rw [Function.comp_apply, (odd_two_mul_add_one j).neg_one_pow, neg_one_smul, sub_neg_eq_add,
      two_smul R]

end HasSum
