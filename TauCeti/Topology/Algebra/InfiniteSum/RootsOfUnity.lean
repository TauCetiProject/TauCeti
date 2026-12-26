/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import TauCeti.RingTheory.RootsOfUnity.Orthogonality

/-!
# Filtering a series by roots of unity

Let `ζ` be a primitive `m`-th root of unity. Twisting a series `∑ f k` by the characters
`k ↦ (ζ ^ i) ^ k`, `i < m`, and adding the twisted sums keeps exactly the terms with `m ∣ k`,
multiplied by `m`, because `∑_{i < m} (ζ ^ k) ^ i` is `m` when `m ∣ k` and `0` otherwise.

## Main results

* `IsPrimitiveRoot.hasSum_natCast_mul_apply_mul`: if `∑ₖ (ζ ^ i) ^ k f k = aᵢ` for every `i < m`,
  then `∑ⱼ m f (m j) = ∑_{i < m} aᵢ`.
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
    simp_rw [← pow_mul, mul_comm _ k, pow_mul, ← sum_mul, hζ.sum_range_pow_pow_eq, ite_mul,
      zero_mul]
  have hrange (k : ℕ) (hk : k ∉ Set.range (m * ·)) : (if m ∣ k then (m : R) * f k else 0) = 0 :=
    ite_eq_right_iff.2 fun ⟨j, hj⟩ ↦ absurd ⟨j, hj.symm⟩ hk
  rw [← (mul_right_injective₀ hm).hasSum_iff hrange] at hsum
  simpa [Function.comp_def] using hsum

end IsPrimitiveRoot
