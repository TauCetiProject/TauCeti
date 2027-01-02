/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import TauCeti.Topology.MetricSpace.AsymptoticDimension.Basic

/-!
# A graph lower bound for asymptotic dimension

A preconnected graph with uniformly bounded edge lengths gives chains between all pairs
of points at a single scale. By `Metric.asdim_eq_zero_iff_boundedSpace`, this rules out
asymptotic dimension zero on an unbounded space.

## References

* G. Bell, *Asymptotic dimension*, Office Hour 11 of M. Clay and D. Margalit (eds.),
  *Office Hours with a Geometric Group Theorist*, Princeton University Press (2017),
  Exercise 14.
-/

public section

open Metric Relation
open scoped NNReal

namespace SimpleGraph

variable {X : Type*} [PseudoMetricSpace X] {G : SimpleGraph X}

/-- An unbounded space admitting a preconnected graph with uniformly bounded edge lengths
has asymptotic dimension at least one. -/
theorem Preconnected.one_le_asdim (hG : G.Preconnected) {r : ℝ≥0}
    (hadj : ∀ ⦃x y⦄, G.Adj x y → Dist.dist x y ≤ r) (hu : ¬ BoundedSpace X) :
    1 ≤ asdim X := by
  refine Order.one_le_iff_ne_zero.2 fun h ↦ hu ?_
  refine (asdim_eq_zero_iff_boundedSpace (r := r) ?_).1 h
  intro x y
  exact ReflTransGen.mono (fun _ _ hxy ↦ hadj hxy) _ _
    ((reachable_iff_reflTransGen x y).1 (hG x y))

end SimpleGraph
