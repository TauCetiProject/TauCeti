/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Star.Basic
public import Mathlib.Topology.Algebra.Star
public import Mathlib.Topology.Algebra.TopologicallyNilpotent

/-!
# Fixed points of a congruence by a topologically nilpotent element

Let `R` be a Hausdorff topological monoid with zero and a continuous star operation, and let
`g : R` be topologically nilpotent. If `star g * s * g = s`, then `s = 0`: the equation iterates to
`star (g ^ k) * s * g ^ k = s` for every `k`, and the left side tends to zero. For a square matrix
`g`, `star g` is the conjugate transpose, so this is the uniqueness part of Stein's discrete
Lyapunov equation `Gᴴ * S * G = S`.

## Main results

* `IsTopologicallyNilpotent.eq_zero_of_star_mul_mul_eq`: if `g ^ k → 0` and
  `star g * s * g = s`, then `s = 0`.

## References

* P. Stein, *Some general theorems on iterants*, J. Research Nat. Bur. Standards 48 (1952),
  82–83.
-/

public section

open Filter Topology

variable {R : Type*} [MonoidWithZero R] [StarMul R] [TopologicalSpace R] [ContinuousMul R]
  [ContinuousStar R] [T2Space R]

/-- If `g` is topologically nilpotent, then the only fixed point `s` of the congruence
`s ↦ star g * s * g` is zero. -/
theorem IsTopologicallyNilpotent.eq_zero_of_star_mul_mul_eq {g s : R}
    (hg : IsTopologicallyNilpotent g) (hs : star g * s * g = s) : s = 0 := by
  -- `s = star (g ^ k) * s * g ^ k` for each `k`, and the right side tends to zero.
  unfold IsTopologicallyNilpotent at hg
  have hpow (k : ℕ) : star (g ^ k) * s * g ^ k = s := by
    induction k with
    | zero => simp
    | succ k ih =>
      calc star (g ^ (k + 1)) * s * g ^ (k + 1) = star (g ^ k) * (star g * s * g) * g ^ k := by
            simp only [pow_succ', star_mul, mul_assoc]
        _ = s := by rw [hs, ih]
  have hlim := ((hg.star).mul_const s).mul hg
  rw [mul_zero] at hlim
  exact (tendsto_nhds_unique (hlim.congr hpow) tendsto_const_nhds).symm
