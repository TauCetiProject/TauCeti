/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.EMetricSpace.Lipschitz
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Mathlib.Topology.Order.OrderClosed

/-!
# Limits of Lipschitz maps

A limit in `C(X, M)` (compact-open topology) of maps that are `l i`-Lipschitz with `l i → L` is
`L`-Lipschitz. This keeps Lipschitz bounds on Arzelà–Ascoli limits, for example in the free-loop
minimizer.
-/

public section

open Filter Set
open scoped Topology NNReal ENNReal

namespace TauCeti

/-- A limit in `C(X, M)` (compact-open topology) of maps that are `l i`-Lipschitz with `l i → L`
is `L`-Lipschitz. -/
theorem lipschitzWith_of_tendsto {ι X M : Type*} [PseudoMetricSpace X] [PseudoEMetricSpace M]
    {F : Filter ι} [NeBot F] {l : ι → ℝ≥0} {L : ℝ≥0}
    {q : ι → C(X, M)} {qlim : C(X, M)} (hconv : Tendsto q F (𝓝 qlim))
    (hl_tendsto : Tendsto l F (𝓝 L))
    (hq_lip : ∀ i, LipschitzWith (l i) (q i)) :
    LipschitzWith L qlim := by
  intro x y
  have hleft : Tendsto (fun i => edist (q i x) (q i y)) F
      (𝓝 (edist (qlim x) (qlim y))) := by
    have hc : Continuous fun f : C(X, M) => edist (f x) (f y) :=
      (continuous_eval_const x).edist (continuous_eval_const y)
    exact (hc.tendsto qlim).comp hconv
  have hxy_top : edist x y ≠ ⊤ := edist_ne_top x y
  have hright : Tendsto (fun i => (l i : ℝ≥0∞) * edist x y) F
      (𝓝 ((L : ℝ≥0∞) * edist x y)) :=
    ENNReal.Tendsto.mul (ENNReal.continuous_coe.tendsto L |>.comp hl_tendsto)
      (by
        by_cases hL : L = 0
        · exact Or.inr hxy_top
        · exact Or.inl (ENNReal.coe_ne_zero.mpr hL))
      tendsto_const_nhds
      (Or.inr ENNReal.coe_ne_top)
  refine le_of_tendsto_of_tendsto hleft hright (Eventually.of_forall fun i => ?_)
  exact (hq_lip i).edist_le_mul x y

end TauCeti
