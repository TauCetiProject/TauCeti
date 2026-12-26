/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.Filter.Finite
public import Mathlib.Topology.Algebra.Ring.Basic

/-!
# Small affine perturbations of finitely many values

Let `R` be a `T1` topological ring without zero divisors, such as `ℝ`, and let `b` and `a` be
`R`-valued functions on a finite type, with `a` injective. Then the perturbed values
`b i + t * a i` are pairwise distinct for every small nonzero `t`
(`TauCeti.eventually_nhdsNE_injective_add_mul`): two values `b i = b j` are separated by
`t * a i ≠ t * a j` as soon as `t ≠ 0`, and two values `b i ≠ b j` stay distinct for `t` near `0`.
This is the elementary step in separating the critical values of a function by
adding `t` times a function which is the constant `a i` near the `i`-th critical point.
-/

public section

open Filter Function Topology

namespace TauCeti

/-- For `a` injective on a finite type, the values `b i + t * a i` are pairwise distinct for all
small nonzero `t` in a `T1` topological ring without zero divisors. -/
theorem eventually_nhdsNE_injective_add_mul {ι R : Type*} [Finite ι] [Ring R] [NoZeroDivisors R]
    [TopologicalSpace R] [IsTopologicalRing R] [T1Space R] (b : ι → R) {a : ι → R}
    (ha : Injective a) : ∀ᶠ t in 𝓝[≠] (0 : R), Injective fun i ↦ b i + t * a i := by
  have h (i j : ι) : ∀ᶠ t in 𝓝[≠] (0 : R), b i + t * a i = b j + t * a j → i = j := by
    by_cases hb : b i = b j
    · -- Equal values are separated by the injective `a` as soon as `t ≠ 0`.
      filter_upwards [self_mem_nhdsWithin] with t ht h
      rw [hb, add_right_inj, mul_right_inj' ht] at h
      exact ha h
    · -- Distinct values stay distinct near `t = 0`.
      have hc : ContinuousAt (fun t : R ↦ b i + t * a i - (b j + t * a j)) 0 := by fun_prop
      have h0 : b i + 0 * a i - (b j + 0 * a j) ≠ 0 := by simpa [sub_eq_zero] using hb
      filter_upwards [nhdsWithin_le_nhds (hc.eventually_ne h0)] with t ht h
      exact absurd (sub_eq_zero.2 h) ht
  filter_upwards [eventually_all.2 fun i ↦ eventually_all.2 (h i)] with t ht i j hij
  exact ht i j hij

end TauCeti
