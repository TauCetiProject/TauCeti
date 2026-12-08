/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.RingTheory.RootsOfUnity.Basic
public import TauCeti.Topology.Algebra.WeightedProjectiveSpace
import TauCeti.Algebra.GCDMonoid.Finset
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Stabilizers of the weighted scaling

The units of a field `K` act on `K^ι` by the weighted scaling `c • z = (c ^ w i * z i)_i`
(`TauCeti.weightedScale`), whose orbit space on the nonzero vectors is the weighted projective space
`ℙ_w(K)`. This file computes the stabilizer of a vector `z`: a unit `c` fixes `z` exactly when
`c ^ w i = 1` for every coordinate `z i ≠ 0` (`TauCeti.weightedScale_eq_self_iff`), that is, when
`c` is a root of unity of order dividing the greatest common divisor `d` of the weights of the
nonzero coordinates of `z` (`TauCeti.weightedScale_eq_self_iff_mem_rootsOfUnity`). Over `ℂ` the
stabilizer therefore has `d` elements (`TauCeti.natCard_weightedScale_eq_self`); when `d = 0`, for
instance for `z = 0`, it is all of `ℂˣ`, which is infinite, and both sides are `0`.

These are the isotropy groups of the orbifold `ℙ(w)`: the point `[z]` is a smooth point when
`d = 1` and an orbifold point with structure group `ℤ ⧸ d` otherwise. Two cases are singled out,
for a finite index type:

* on the coordinate hyperplane `z j = 0`, at the points with all other coordinates nonzero, the
  stabilizer has `gcd {w k | k ≠ j}` elements
  (`TauCeti.natCard_weightedScale_eq_self_of_apply_eq_zero`);
* at the coordinate point with only `z j ≠ 0` it has `w j` elements
  (`TauCeti.natCard_weightedScale_eq_self_of_apply_ne_zero`).

## Main results

* `TauCeti.weightedScale_eq_self_iff`: the stabilizer condition, coordinate by coordinate.
* `TauCeti.weightedScale_eq_self_iff_mem_rootsOfUnity`: the stabilizer is a group of roots of
  unity.
* `TauCeti.natCard_weightedScale_eq_self`: its order over `ℂ`.

## References

* I. Dolgachev, *Weighted projective varieties*, in *Group Actions and Vector Fields*,
  Lecture Notes in Mathematics 956, Springer, 1982, pp. 34–71, Section 1.
* E. Lerman and S. Tolman, *Hamiltonian torus actions on symplectic orbifolds and toric
  varieties*, Trans. Amer. Math. Soc. 349 (1997), 4201–4230, Section 9.
-/

public section

namespace TauCeti

variable {K ι : Type*} [Field K] (w : ι → ℕ)

/-- A unit fixes a vector under the weighted scaling exactly when its `w i`-th power is one for
every nonzero coordinate `z i`. -/
theorem weightedScale_eq_self_iff {c : Kˣ} {z : ι → K} :
    weightedScale w c z = z ↔ ∀ i, z i ≠ 0 → c ^ w i = 1 := by
  simp only [funext_iff, weightedScale_apply]
  refine forall_congr' fun i ↦ ?_
  rw [← Units.val_pow_eq_pow_val, ← Units.val_eq_one]
  by_cases hz : z i = 0 <;> simp [hz, mul_eq_right₀]

/-- **The stabilizer of a vector is a group of roots of unity.** If `s` is the set of indices of
the nonzero coordinates of `z`, a unit fixes `z` under the weighted scaling exactly when it is a
root of unity of order dividing the greatest common divisor of the weights `w i`, `i ∈ s`. -/
theorem weightedScale_eq_self_iff_mem_rootsOfUnity {c : Kˣ} {z : ι → K} {s : Finset ι}
    (hs : ∀ i, i ∈ s ↔ z i ≠ 0) : weightedScale w c z = z ↔ c ∈ rootsOfUnity (s.gcd w) K := by
  simp [weightedScale_eq_self_iff, mem_rootsOfUnity, Finset.pow_gcd_eq_one, hs]

/-- **The order of a stabilizer.** If `s` is the set of indices of the nonzero coordinates of
`z : ι → ℂ`, the units of `ℂ` fixing `z` under the weighted scaling are the roots of unity of
order dividing `d = gcd {w i | i ∈ s}`, so there are `d` of them. When `d = 0` they form all of
`ℂˣ`, an infinite group, and both sides are `0`. -/
theorem natCard_weightedScale_eq_self {z : ι → ℂ} {s : Finset ι} (hs : ∀ i, i ∈ s ↔ z i ≠ 0) :
    Nat.card {c : ℂˣ // weightedScale w c z = z} = s.gcd w := by
  rw [Nat.card_congr (Equiv.subtypeEquivRight fun c ↦
    weightedScale_eq_self_iff_mem_rootsOfUnity w hs)]
  rcases eq_or_ne (s.gcd w) 0 with h | h
  · have : Infinite ℂˣ := Infinite.of_injective (fun n : ℕ ↦ Units.mk0 ((n : ℂ) + 1)
      (Nat.cast_add_one_ne_zero n)) fun m n hmn ↦ by simpa using congrArg Units.val hmn
    rw [h, rootsOfUnity_zero]
    exact (Subgroup.card_top (G := ℂˣ)).trans Nat.card_eq_zero_of_infinite
  · have : NeZero (s.gcd w) := ⟨h⟩
    exact Complex.card_rootsOfUnity _

variable [Fintype ι] [DecidableEq ι]

/-- **Isotropy along a coordinate hyperplane.** A vector `z : ι → ℂ` with `z j = 0` and all other
coordinates nonzero is fixed by exactly `gcd {w k | k ≠ j}` units of `ℂ`. -/
theorem natCard_weightedScale_eq_self_of_apply_eq_zero {z : ι → ℂ} {j : ι} (hj : z j = 0)
    (hz : ∀ k, k ≠ j → z k ≠ 0) :
    Nat.card {c : ℂˣ // weightedScale w c z = z} = (Finset.univ.erase j).gcd w :=
  natCard_weightedScale_eq_self w fun k ↦ by
    by_cases hk : k = j
    · simp [hk, hj]
    · simp [hk, hz k hk]

omit [Fintype ι] [DecidableEq ι] in
/-- **Isotropy at a coordinate point.** A vector `z : ι → ℂ` whose only nonzero coordinate is
`z j` is fixed by exactly `w j` units of `ℂ`. -/
theorem natCard_weightedScale_eq_self_of_apply_ne_zero {z : ι → ℂ} {j : ι} (hj : z j ≠ 0)
    (hz : ∀ k, k ≠ j → z k = 0) :
    Nat.card {c : ℂˣ // weightedScale w c z = z} = w j := by
  rw [natCard_weightedScale_eq_self w (s := {j}) fun k ↦ ?_, Finset.gcd_singleton, normalize_eq]
  by_cases hk : k = j
  · simp [hk, hj]
  · simp [hk, hz k hk]

end TauCeti
