/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Mathlib.Topology.Order.OrderClosed

/-!
# Limits of Lipschitz maps

A limit in `C(X, M)` (compact-open topology) of maps that are `l i`-Lipschitz with `l i → L` is
`L`-Lipschitz. If the maps in a convergent family agree at two points, then so does the limit.
These statements use only pointwise convergence of the evaluations, not uniform convergence; the
hypotheses are stated for a general filter.
-/

public section

open Filter Set
open scoped Topology NNReal

namespace TauCeti

/-- A limit in `C(X, M)` (compact-open topology) of maps that are `l i`-Lipschitz with `l i → L`
is `L`-Lipschitz. -/
theorem lipschitzWith_of_tendsto {ι X M : Type*} [PseudoMetricSpace X] [PseudoMetricSpace M]
    {F : Filter ι} [NeBot F] {l : ι → ℝ} (hl : ∀ i, 0 ≤ l i) {L : ℝ} (hL : 0 ≤ L)
    {q : ι → C(X, M)} {qlim : C(X, M)} (hconv : Tendsto q F (𝓝 qlim))
    (hl_tendsto : Tendsto l F (𝓝 L))
    (hq_lip : ∀ i, LipschitzWith (NNReal.mk (l i) (hl i)) (q i)) :
    LipschitzWith (NNReal.mk L hL) qlim := by
  refine lipschitzWith_iff_dist_le_mul.mpr fun x y => ?_
  have hleft : Tendsto (fun i => dist (q i x) (q i y)) F
      (𝓝 (dist (qlim x) (qlim y))) := by
    have hc : Continuous fun f : C(X, M) => dist (f x) (f y) :=
      (continuous_eval_const x).dist (continuous_eval_const y)
    exact (hc.tendsto qlim).comp hconv
  have hright : Tendsto (fun i => l i * dist x y) F (𝓝 (L * dist x y)) :=
    hl_tendsto.mul tendsto_const_nhds
  refine le_of_tendsto_of_tendsto hleft hright (Eventually.of_forall fun i => ?_)
  have h := (hq_lip i).dist_le_mul x y
  simpa only [NNReal.coe_mk] using h

/-- If a family of maps converges in `C(X, M)` (compact-open topology) and its members agree at two
points, then the limit has the same value at the two points. -/
theorem apply_eq_of_tendsto_of_forall_eq {ι X M : Type*} [TopologicalSpace X]
    [TopologicalSpace M] [T2Space M] {F : Filter ι} [NeBot F] {q : ι → C(X, M)}
    {qlim : C(X, M)} {a b : X} (hconv : Tendsto q F (𝓝 qlim))
    (hq_eq : ∀ i, q i a = q i b) : qlim a = qlim b := by
  have hevala : Tendsto (fun i => q i a) F (𝓝 (qlim a)) :=
    ((continuous_eval_const a).tendsto qlim).comp hconv
  have hevalb : Tendsto (fun i => q i b) F (𝓝 (qlim b)) :=
    ((continuous_eval_const b).tendsto qlim).comp hconv
  have heq : (fun i => q i a) = (fun i => q i b) := funext hq_eq
  rw [heq] at hevala
  exact tendsto_nhds_unique hevala hevalb

end TauCeti
