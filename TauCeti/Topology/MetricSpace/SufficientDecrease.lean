/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import TauCeti.Topology.Algebra.InfiniteSum.Real

/-!
# Sequences with sufficient decrease

Let `u` be a sequence in a pseudometric space and `e` a real sequence bounded below by `m`,
for instance the values of an energy along `u`. The *sufficient decrease condition* with
constant `c` is
`e (n + 1) + c * dist (u (n + 1)) (u n) ^ 2 ≤ e n` for every `n`.
It holds for many descent methods: proximal and gradient steps, and fixed-point iterations of a
map whose energy drops by at least half the squared step. Under it
`c * ∑' n, dist (u (n + 1)) (u n) ^ 2 ≤ e 0 - m`, and for `c > 0` the squared steps are summable
and the steps tend to `0`.

For `c ≥ 0` the sequence `e` is antitone and bounded below, so it converges to its infimum.
If `e` is the composite of an energy with `u`, then at a cluster point of `u` where the energy is
continuous, the energy equals that infimum, by `MapClusterPt.isGLB_range_of_antitone`.
Vanishing steps are the hypothesis of Ostrowski's theorem on the connectedness of the set of
cluster points of `u`.

## Main declarations

* `TauCeti.summable_dist_sq_of_add_mul_dist_sq_le`: for `c > 0`, the squared steps are summable.
* `TauCeti.mul_tsum_dist_sq_le_of_add_mul_dist_sq_le`: the bound
  `c * ∑' n, dist (u (n + 1)) (u n) ^ 2 ≤ e 0 - m`, for every `c`.
* `TauCeti.tendsto_dist_of_add_mul_dist_sq_le`: for `c > 0`, the steps tend to `0`.

## References

* H. Attouch, J. Bolte and B. F. Svaiter, *Convergence of descent methods for semi-algebraic
  and tame problems: proximal algorithms, forward-backward splitting, and regularized
  Gauss-Seidel methods*, Math. Program. 137 (2013), 91–129, condition (H1) and Section 2.3.
-/

public section

open Filter Topology

namespace TauCeti

variable {X : Type*} [PseudoMetricSpace X] {u : ℕ → X} {e : ℕ → ℝ} {c m : ℝ}

/-- Under the sufficient decrease condition with constant `c`, and for `e` bounded below by `m`,
the sum of the squared steps, weighted by `c`, is at most `e 0 - m`. For `c ≤ 0` this holds
because the left side is nonpositive. -/
theorem mul_tsum_dist_sq_le_of_add_mul_dist_sq_le
    (h : ∀ n, e (n + 1) + c * dist (u (n + 1)) (u n) ^ 2 ≤ e n) (hm : ∀ n, m ≤ e n) :
    c * ∑' n, dist (u (n + 1)) (u n) ^ 2 ≤ e 0 - m := by
  rcases le_or_gt 0 c with hc | hc
  · rw [← tsum_mul_left]
    exact (summable_and_tsum_le_sub_of_add_le (fun n ↦ by positivity) h hm).2
  · exact (mul_nonpos_of_nonpos_of_nonneg hc.le (tsum_nonneg fun n ↦ by positivity)).trans
      (sub_nonneg.2 (hm 0))

/-- Under the sufficient decrease condition with constant `c > 0`, and for `e` bounded below,
the squared steps are summable. -/
theorem summable_dist_sq_of_add_mul_dist_sq_le (hc : 0 < c)
    (h : ∀ n, e (n + 1) + c * dist (u (n + 1)) (u n) ^ 2 ≤ e n) (hm : ∀ n, m ≤ e n) :
    Summable fun n ↦ dist (u (n + 1)) (u n) ^ 2 :=
  (summable_mul_left_iff hc.ne').1
    (summable_and_tsum_le_sub_of_add_le (fun n ↦ by positivity) h hm).1

/-- Under the sufficient decrease condition with constant `c > 0`, and for `e` bounded below,
the steps of `u` tend to `0`. -/
theorem tendsto_dist_of_add_mul_dist_sq_le (hc : 0 < c)
    (h : ∀ n, e (n + 1) + c * dist (u (n + 1)) (u n) ^ 2 ≤ e n) (hm : ∀ n, m ≤ e n) :
    Tendsto (fun n ↦ dist (u (n + 1)) (u n)) atTop (𝓝 0) := by
  simpa [Real.sqrt_sq dist_nonneg] using
    (summable_dist_sq_of_add_mul_dist_sq_le hc h hm).tendsto_atTop_zero.sqrt

end TauCeti
