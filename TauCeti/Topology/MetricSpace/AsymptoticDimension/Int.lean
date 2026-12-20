/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Instances.Int
public import TauCeti.Topology.MetricSpace.AsymptoticDimension.Basic

/-!
# The asymptotic dimension of the integers

The integers have asymptotic dimension `1`.

* At a scale `r < 1` the singletons are `r`-disjoint, so `ℤ` has dimension zero at scale `r`; at
  a scale `r ≥ 1` any two integers are joined by a chain of steps `1`, so by the
  characterization by chains `ℤ` does not have dimension zero at scale `r`
  (`Metric.hasDimZeroAtScale_univ_int_iff`). Hence `ℤ` does not have asymptotic dimension `0`.
* At a scale `r`, with an integer `R > r`, colour `m` by the parity of `⌊m / R⌋`. The patches are
  the intervals `{k R, …, k R + R - 1}`, and two patches of one colour are more than `R` apart
  (`Metric.asdimLE_int_one`).

## References

* G. Bell, *Asymptotic dimension*, Office Hour 11 of M. Clay and D. Margalit (eds.),
  *Office Hours with a Geometric Group Theorist*, Princeton University Press (2017), Exercise 7.
-/

public section

open Set
open scoped NNReal

namespace Metric

/-- The integers have dimension zero at scale `r` exactly when `r < 1`. -/
theorem hasDimZeroAtScale_univ_int_iff {r : ℝ≥0} :
    HasDimZeroAtScale (univ : Set ℤ) r ↔ r < 1 := by
  constructor
  · -- For `r ≥ 1`, every natural number is joined to `0` by a chain with steps `1`.
    intro h
    by_contra! hr
    obtain ⟨D, hD⟩ := hasDimZeroAtScale_iff_exists_dist_le_of_reflTransGen.1 h
    have hchain (n : ℕ) : Relation.ReflTransGen
        (fun a b : ℤ ↦ a ∈ univ ∧ b ∈ univ ∧ dist a b ≤ r) 0 n := by
      induction n with
      | zero => exact Relation.ReflTransGen.refl
      | succ n ih =>
        exact ih.tail ⟨trivial, trivial, by simpa [Int.dist_eq] using hr⟩
    have hn := hD 0 trivial _ trivial (hchain (⌈(D : ℝ)⌉₊ + 1))
    simp only [Int.dist_eq, Int.cast_zero, Int.cast_natCast, zero_sub, abs_neg] at hn
    rw [abs_of_nonneg (by positivity)] at hn
    push_cast at hn
    linarith [Nat.le_ceil (D : ℝ)]
  · -- For `r < 1`, the singletons are `r`-disjoint.
    intro hr
    refine hasDimZeroAtScale_iff.2 ⟨0, range fun m : ℤ ↦ {m},
      fun m _ ↦ mem_sUnion.2 ⟨{m}, mem_range_self m, rfl⟩, ?_, ?_⟩
    · rintro _ ⟨m, rfl⟩ x rfl y rfl
      simp
    · rintro _ ⟨m, rfl⟩ _ ⟨n, rfl⟩ hmn x rfl y rfl
      have hne : x ≠ y := fun h ↦ hmn (h ▸ rfl)
      exact (NNReal.coe_lt_one.2 hr).trans_le (Int.pairwise_one_le_dist hne)

/-- The integers do not have asymptotic dimension `0`. -/
theorem not_asdimLE_int_zero : ¬AsdimLE ℤ 0 := fun h ↦
  (hasDimZeroAtScale_univ_int_iff.1 (asdimLE_zero_iff.1 h 1)).false

/-- The integers whose quotient by `R` has a fixed parity have dimension zero at any scale
`r < R`: they are covered by the blocks `{k R, …, k R + R - 1}` for `k` of that parity. -/
private theorem hasDimZeroAtScale_setOf_ediv_emod_two {r : ℝ≥0} {R : ℕ} (hR : (r : ℝ) < R)
    (j : ℤ) : HasDimZeroAtScale {m : ℤ | m / R % 2 = j} r := by
  have hR0 : (0 : ℤ) < R := by exact_mod_cast (r.coe_nonneg.trans_lt hR)
  -- `m` lies in the block `m / R`, at the offset `m % R`.
  have hblock (m : ℤ) : m % R + R * (m / R) = m ∧ 0 ≤ m % R ∧ m % R < R :=
    ⟨Int.emod_add_mul_ediv m R, Int.emod_nonneg m hR0.ne', Int.emod_lt_of_pos m hR0⟩
  refine hasDimZeroAtScale_iff.2 ⟨R, (fun k ↦ {m : ℤ | m / R = k}) '' {k | k % 2 = j},
    fun m hm ↦ mem_sUnion.2 ⟨_, mem_image_of_mem _ hm, rfl⟩, ?_, ?_⟩
  · rintro _ ⟨k, -, rfl⟩ x (hx : x / R = k) y (hy : y / R = k)
    obtain ⟨hx₁, hx₂, hx₃⟩ := hblock x
    obtain ⟨hy₁, hy₂, hy₃⟩ := hblock y
    rw [hx] at hx₁
    rw [hy] at hy₁
    rw [Int.dist_eq', NNReal.coe_natCast]
    exact_mod_cast (abs_sub_le_iff.2 ⟨by omega, by omega⟩ : |x - y| ≤ (R : ℤ))
  · rintro _ ⟨k, (hk : k % 2 = j), rfl⟩ _ ⟨k', (hk' : k' % 2 = j), rfl⟩ hne
      x (hx : x / R = k) y (hy : y / R = k')
    obtain ⟨hx₁, hx₂, hx₃⟩ := hblock x
    obtain ⟨hy₁, hy₂, hy₃⟩ := hblock y
    rw [hx] at hx₁
    rw [hy] at hy₁
    have hk₂ : k + 2 ≤ k' ∨ k' + 2 ≤ k := by
      have : k ≠ k' := fun h ↦ hne (h ▸ rfl)
      omega
    -- Blocks of one parity are separated by a whole block, so their points are more than `R`
    -- apart.
    have hxy : (R : ℤ) < |x - y| := by
      rcases hk₂ with h | h
      · have := mul_le_mul_of_nonneg_left h hR0.le
        exact lt_of_lt_of_le (by linarith) (neg_le_abs (x - y))
      · have := mul_le_mul_of_nonneg_left h hR0.le
        exact lt_of_lt_of_le (by linarith) (le_abs_self (x - y))
    rw [Int.dist_eq']
    exact hR.trans (by exact_mod_cast hxy)

/-- The integers have asymptotic dimension at most `1`: at scale `r`, colour `m` by the parity
of `m / R` for an integer `R > r`. -/
theorem asdimLE_int_one : AsdimLE ℤ 1 := by
  refine asdimLE_iff.2 fun r ↦ ?_
  have hR : (r : ℝ) < (⌊(r : ℝ)⌋₊ + 1 : ℕ) := by
    simpa using Nat.lt_floor_add_one (r : ℝ)
  refine ⟨fun i ↦ {m : ℤ | m / (⌊(r : ℝ)⌋₊ + 1 : ℕ) % 2 = (i : ℕ)},
    eq_univ_of_forall fun m ↦ ?_, fun i ↦ hasDimZeroAtScale_setOf_ediv_emod_two hR _⟩
  rcases Int.emod_two_eq_zero_or_one (m / (⌊(r : ℝ)⌋₊ + 1 : ℕ)) with h | h
  exacts [mem_iUnion.2 ⟨0, h⟩, mem_iUnion.2 ⟨1, h⟩]

/-- The integers have asymptotic dimension `1`. -/
theorem asdim_int : asdim ℤ = 1 :=
  le_antisymm (by exact_mod_cast asdimLE_int_one.asdim_le)
    (Order.one_le_iff_pos.2 <| by simpa using lt_asdim_iff.2 not_asdimLE_int_zero)

end Metric
