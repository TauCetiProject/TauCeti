/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.EMetricSpace.Defs
public import Mathlib.Topology.UniformSpace.Cauchy

/-!
# Convergence in complete spaces by comparison of distances

If a convergent map controls the distances between the values of a second map into a complete space,
then the second map converges as well.

## Main results

* `Filter.Tendsto.exists_tendsto_of_edist_le`.
-/

public section

open Filter
open scoped Topology Uniformity

/-- If `f` converges along a filter and the distances between the values of `g` are at most those
between the values of `f`, then `g` converges along the filter if its codomain is complete. -/
theorem Filter.Tendsto.exists_tendsto_of_edist_le {ι X Y : Type*} [PseudoEMetricSpace X]
    [CompleteSpace X] [PseudoEMetricSpace Y] {f : ι → Y} {g : ι → X} {l : Filter ι} [l.NeBot]
    {c : Y} (hf : Tendsto f l (𝓝 c)) (h : ∀ x y, edist (g x) (g y) ≤ edist (f x) (f y)) :
    ∃ p, Tendsto g l (𝓝 p) := by
  refine cauchy_map_iff_exists_tendsto.1 (cauchy_map_iff'.2 ?_)
  have hc := cauchy_map_iff'.1 hf.cauchy_map
  rw [uniformity_basis_edist.tendsto_right_iff] at hc ⊢
  exact fun ε hε ↦ (hc ε hε).mono fun p hp ↦ (h p.1 p.2).trans_lt hp
