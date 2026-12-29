/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.MetricSpace.CATZero
public import TauCeti.Topology.MetricSpace.Length.Dyadic

/-!
# CAT(0) spaces from points satisfying the CN inequality

`TauCeti.IsCATZeroSpace` asks for geodesics and for the CN inequality
`d(z, m)² ≤ (d(z, x)² + d(z, y)²) / 2 - d(x, y)² / 4` at every metric midpoint `m` of `x, y`.
On a complete pseudometric space much less suffices: it is enough that any two points `x, y` have
*one* point `m` satisfying the CN inequality for every `z`, or even, for every `ε > 0`, one point
satisfying it up to an error `ε`. This is the form in which Bruhat and Tits stated their condition.

A point satisfying the CN inequality for `x, y` is a metric midpoint of `x` and `y`, and every
other metric midpoint is at distance `0` from it, so the CN inequality holds at every metric
midpoint. Points satisfying the inequality up to `ε` converge to such a point as `ε → 0`, and
geodesics are built from the midpoints by `TauCeti.IsGeodesicSpace.of_exists_midpoint`.

Completeness is needed: in `ℚ` the point `(x + y) / 2` satisfies the CN inequality with equality,
but `ℚ` is not a geodesic space.

## Main results

* `TauCeti.IsCATZeroSpace.exists_dist_sq_le`: in a CAT(0) space any two points have a point
  satisfying the CN inequality.
* `TauCeti.IsCATZeroSpace.of_exists_dist_sq_le`: a complete pseudometric space in which any two
  points have a point satisfying the CN inequality is CAT(0).
* `TauCeti.dist_eq_half_of_forall_dist_sq_le`, `TauCeti.dist_eq_zero_of_forall_dist_sq_le`: a
  point satisfying the CN inequality for `x, y` is a metric midpoint of `x, y`, and every metric
  midpoint is at distance `0` from it.
* `TauCeti.isCATZeroSpace_tfae`: on a complete pseudometric space, being CAT(0), having points
  satisfying the CN inequality, and having points satisfying it up to any `ε > 0` are
  equivalent.

## References

* F. Bruhat and J. Tits, *Groupes réductifs sur un corps local*, Publ. Math. IHÉS 41 (1972),
  5--251, §3.2, Remarque 3.2.2.
* K.-T. Sturm, *Probability measures on metric spaces of nonpositive curvature*, in *Heat
  Kernels and Analysis on Manifolds, Graphs, and Metric Spaces*, Contemp. Math. 338 (2003),
  357--390; Def 2.1 and Remark 2.2 (page numbers of the author's preprint on his web page).
-/

public section

namespace TauCeti

open Filter Topology

variable {X : Type*} [PseudoMetricSpace X]

section CN

variable {x y m : X}

/-- A point satisfying the CN inequality for `x, y` up to an error `ε` has squared distance at
most `d(x, y)² / 4 + ε` from `x`. -/
private theorem dist_sq_left_le_of_forall_dist_sq_le {ε : ℝ}
    (hm : ∀ z, dist z m ^ 2 ≤ (dist z x ^ 2 + dist z y ^ 2) / 2 - dist x y ^ 2 / 4 + ε) :
    dist x m ^ 2 ≤ dist x y ^ 2 / 4 + ε := by
  have := hm x
  rw [dist_self] at this
  linarith

/-- A point satisfying the CN inequality for `x, y` up to an error `ε` has squared distance at
most `d(x, y)² / 4 + ε` from `y`. -/
private theorem dist_sq_right_le_of_forall_dist_sq_le {ε : ℝ}
    (hm : ∀ z, dist z m ^ 2 ≤ (dist z x ^ 2 + dist z y ^ 2) / 2 - dist x y ^ 2 / 4 + ε) :
    dist m y ^ 2 ≤ dist x y ^ 2 / 4 + ε := by
  have := hm y
  rw [dist_self, dist_comm y x, dist_comm y m] at this
  linarith

/-- A point satisfying the CN inequality for `x, y` is a metric midpoint of `x` and `y`. -/
theorem dist_eq_half_of_forall_dist_sq_le
    (hm : ∀ z, dist z m ^ 2 ≤ (dist z x ^ 2 + dist z y ^ 2) / 2 - dist x y ^ 2 / 4) :
    dist x m = dist x y / 2 ∧ dist m y = dist x y / 2 := by
  have hx := dist_sq_left_le_of_forall_dist_sq_le (ε := 0) (by simpa using hm)
  have hy := dist_sq_right_le_of_forall_dist_sq_le (ε := 0) (by simpa using hm)
  have e : dist x y ^ 2 / 4 = (dist x y / 2) ^ 2 := by ring
  rw [add_zero, e] at hx hy
  have hx' := (pow_le_pow_iff_left₀ dist_nonneg (by positivity) two_ne_zero).1 hx
  have hy' := (pow_le_pow_iff_left₀ dist_nonneg (by positivity) two_ne_zero).1 hy
  have := dist_triangle x m y
  constructor <;> linarith

/-- If `m` satisfies the CN inequality for `x, y`, every metric midpoint `m'` of `x, y` is at
distance `0` from `m`. -/
theorem dist_eq_zero_of_forall_dist_sq_le {m' : X}
    (hm : ∀ z, dist z m ^ 2 ≤ (dist z x ^ 2 + dist z y ^ 2) / 2 - dist x y ^ 2 / 4)
    (hx : dist x m' = dist x y / 2) (hy : dist m' y = dist x y / 2) : dist m' m = 0 := by
  have h := hm m'
  rw [dist_comm m' x, hx, hy] at h
  exact pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm (by linarith) (sq_nonneg _))

/-- Every metric midpoint `m'` of `x, y` satisfies the CN inequality for `x, y` as soon as some
point `m` does: `m'` is at distance `0` from `m`. -/
private theorem dist_sq_le_of_forall_dist_sq_le {m' : X}
    (hm : ∀ z, dist z m ^ 2 ≤ (dist z x ^ 2 + dist z y ^ 2) / 2 - dist x y ^ 2 / 4)
    (hx : dist x m' = dist x y / 2) (hy : dist m' y = dist x y / 2) (z : X) :
    dist z m' ^ 2 ≤ (dist z x ^ 2 + dist z y ^ 2) / 2 - dist x y ^ 2 / 4 := by
  rw [dist_comm z m', dist_congr_right (dist_eq_zero_of_forall_dist_sq_le hm hx hy), dist_comm m z]
  exact hm z

/-- Points satisfying the CN inequality for `x, y` up to errors `ε` and `δ` have squared distance
at most `ε + δ`. -/
private theorem dist_sq_le_add_of_forall_dist_sq_le {m' : X} {ε δ : ℝ}
    (hm : ∀ z, dist z m ^ 2 ≤ (dist z x ^ 2 + dist z y ^ 2) / 2 - dist x y ^ 2 / 4 + ε)
    (hm' : ∀ z, dist z m' ^ 2 ≤ (dist z x ^ 2 + dist z y ^ 2) / 2 - dist x y ^ 2 / 4 + δ) :
    dist m' m ^ 2 ≤ ε + δ := by
  have h := hm m'
  have hx := dist_sq_left_le_of_forall_dist_sq_le hm'
  have hy := dist_sq_right_le_of_forall_dist_sq_le hm'
  rw [dist_comm m' x] at h
  linarith

end CN

/-- In a complete space, if any two points have points satisfying the CN inequality up to any
error `ε > 0`, then they have a point satisfying it exactly. -/
private theorem exists_forall_dist_sq_le_of_forall_add [CompleteSpace X]
    (h : ∀ x y : X, ∀ ε > 0, ∃ m, ∀ z,
      dist z m ^ 2 ≤ (dist z x ^ 2 + dist z y ^ 2) / 2 - dist x y ^ 2 / 4 + ε)
    (x y : X) :
    ∃ m, ∀ z, dist z m ^ 2 ≤ (dist z x ^ 2 + dist z y ^ 2) / 2 - dist x y ^ 2 / 4 := by
  -- Points `m k` with errors `1 / (k + 1)` form a Cauchy sequence; its limit is the point.
  choose m hm using fun k : ℕ => h x y (1 / ((k : ℝ) + 1)) Nat.one_div_pos_of_nat
  have hε : Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hcauchy : CauchySeq m := by
    refine cauchySeq_of_le_tendsto_0 (fun N => √(2 * (1 / ((N : ℝ) + 1)))) (fun j k N hj hk => ?_)
      (by simpa using (hε.const_mul 2).sqrt)
    refine Real.le_sqrt_of_sq_le ((dist_sq_le_add_of_forall_dist_sq_le (hm k) (hm j)).trans ?_)
    have hN : (0 : ℝ) < N + 1 := by positivity
    have hj' : 1 / ((j : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
      one_div_le_one_div_of_le hN (by exact_mod_cast Nat.succ_le_succ hj)
    have hk' : 1 / ((k : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
      one_div_le_one_div_of_le hN (by exact_mod_cast Nat.succ_le_succ hk)
    linarith
  obtain ⟨p, hp⟩ := cauchySeq_tendsto_of_complete hcauchy
  refine ⟨p, fun z => le_of_tendsto_of_tendsto' ((tendsto_const_nhds.dist hp).pow 2) ?_
    fun k => hm k z⟩
  simpa using tendsto_const_nhds.add hε

/-- In a CAT(0) space any two points `x, y` have a point `m` satisfying the CN inequality
`d(z, m)² ≤ (d(z, x)² + d(z, y)²) / 2 - d(x, y)² / 4` for every `z`: any metric midpoint of `x`
and `y`. -/
theorem IsCATZeroSpace.exists_dist_sq_le [IsCATZeroSpace X] (x y : X) :
    ∃ m, ∀ z, dist z m ^ 2 ≤ (dist z x ^ 2 + dist z y ^ 2) / 2 - dist x y ^ 2 / 4 := by
  obtain ⟨m, hx, hy⟩ := IsGeodesicSpace.exists_dist_eq_dist_sub (by positivity)
    (half_le_self (dist_nonneg (x := x) (y := y)))
  rw [sub_half] at hy
  exact ⟨m, IsCATZeroSpace.dist_sq_le_of_dist_eq_half hx hy⟩

/-- **The CN condition of Bruhat and Tits.** A complete pseudometric space in which any two points
`x, y` have a point `m` satisfying the CN inequality
`d(z, m)² ≤ (d(z, x)² + d(z, y)²) / 2 - d(x, y)² / 4` for every `z` is CAT(0). -/
theorem IsCATZeroSpace.of_exists_dist_sq_le [CompleteSpace X]
    (h : ∀ x y : X, ∃ m, ∀ z,
      dist z m ^ 2 ≤ (dist z x ^ 2 + dist z y ^ 2) / 2 - dist x y ^ 2 / 4) :
    IsCATZeroSpace X where
  toIsGeodesicSpace := IsGeodesicSpace.of_exists_midpoint fun x y =>
    (h x y).imp fun _ => dist_eq_half_of_forall_dist_sq_le
  dist_sq_le_of_dist_eq_half {x y _} hx hy z :=
    dist_sq_le_of_forall_dist_sq_le (h x y).choose_spec hx hy z

/-- **Three forms of the CAT(0) condition.** On a complete pseudometric space the following are
equivalent:
1. the space is CAT(0);
2. any two points `x, y` have a point `m` with
   `d(z, m)² ≤ (d(z, x)² + d(z, y)²) / 2 - d(x, y)² / 4` for every `z`;
3. for every `ε > 0`, any two points `x, y` have a point `m` with
   `d(z, m)² ≤ (d(z, x)² + d(z, y)²) / 2 - d(x, y)² / 4 + ε` for every `z`. -/
theorem isCATZeroSpace_tfae [CompleteSpace X] :
    List.TFAE [IsCATZeroSpace X,
      ∀ x y : X, ∃ m, ∀ z, dist z m ^ 2 ≤ (dist z x ^ 2 + dist z y ^ 2) / 2 - dist x y ^ 2 / 4,
      ∀ x y : X, ∀ ε > 0, ∃ m, ∀ z,
        dist z m ^ 2 ≤ (dist z x ^ 2 + dist z y ^ 2) / 2 - dist x y ^ 2 / 4 + ε] := by
  tfae_have 1 → 2 := fun _ => IsCATZeroSpace.exists_dist_sq_le
  tfae_have 2 → 3 := fun h x y ε hε =>
    (h x y).imp fun _ hm z => (hm z).trans (le_add_of_nonneg_right hε.le)
  tfae_have 3 → 2 := exists_forall_dist_sq_le_of_forall_add
  tfae_have 2 → 1 := IsCATZeroSpace.of_exists_dist_sq_le
  tfae_finish

end TauCeti
