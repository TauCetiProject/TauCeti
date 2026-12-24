/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.MetricSpace.Length
public import Mathlib.Topology.MetricSpace.HausdorffDistance
import TauCeti.Topology.Frontier

/-!
# Distance to the frontier of a set in a length space

In a length space, the distance from a point `x ∈ closure s` to `frontier s` equals its distance
to `sᶜ`, both in `ℝ≥0∞` (`TauCeti.IsLengthSpace.infEDist_frontier_eq_infEDist_compl`) and in `ℝ`
(`TauCeti.IsLengthSpace.infDist_frontier_eq_infDist_compl`). One inequality holds in any
pseudometric space because `frontier s ⊆ closure sᶜ`. For the other, open balls of a length space
are preconnected, so a ball about `x ∈ closure s` containing a point of `sᶜ` meets
`frontier s`. In a
proper length space the distance from `x` to a nonempty `sᶜ` is therefore attained at a point of
`frontier s` (`TauCeti.IsLengthSpace.exists_mem_frontier_infDist_compl_eq_dist`).

The identities apply to real normed spaces and to Riemannian manifolds with their Riemannian
distance (`TauCeti.Manifold.isLengthSpace`). They allow a bound stated using distance to the
frontier to be expressed using distance to the complement.
-/

public section

open Metric Set
open scoped ENNReal

namespace TauCeti.IsLengthSpace

section Extended

variable {X : Type*} [PseudoEMetricSpace X] [IsLengthSpace X] {s : Set X} {x : X}

/-- In a length space, the extended distance from a point of the closure of `s` to the frontier
of `s` equals its extended distance to the complement of `s`. -/
theorem infEDist_frontier_eq_infEDist_compl (hx : x ∈ closure s) :
    infEDist x (frontier s) = infEDist x sᶜ := by
  refine le_antisymm ?_ ?_
  · refine le_infEDist.2 fun y hy ↦ le_of_forall_gt fun c hc ↦ ?_
    obtain ⟨z, hz, hzs⟩ :=
      (IsLengthSpace.isPreconnected_eball x c).inter_frontier_nonempty
        (mem_closure_iff_nhds.mp hx _ (Metric.eball_mem_nhds x (zero_le.trans_lt hc)))
        ⟨y, by rwa [mem_eball, edist_comm], hy⟩
    exact (infEDist_le_edist_of_mem hzs).trans_lt (by rwa [mem_eball, edist_comm] at hz)
  · rw [← infEDist_closure]
    exact infEDist_anti fun _ hw ↦ by
      rw [frontier_eq_closure_inter_closure] at hw
      exact hw.2

end Extended

variable {X : Type*} [PseudoMetricSpace X] [IsLengthSpace X] {s : Set X} {x : X}

/-- In a length space, the distance from a point of the closure of `s` to the frontier of `s`
equals its distance to the complement of `s`. -/
theorem infDist_frontier_eq_infDist_compl (hx : x ∈ closure s) :
    infDist x (frontier s) = infDist x sᶜ := by
  rw [infDist, infDist, infEDist_frontier_eq_infEDist_compl hx]

/-- In a proper length space, the distance from a point of the closure of `s` to a nonempty
complement of `s` is attained at a point of the frontier of `s`. -/
theorem exists_mem_frontier_infDist_compl_eq_dist [ProperSpace X] (hx : x ∈ closure s)
    (hs : sᶜ.Nonempty) : ∃ y ∈ frontier s, infDist x sᶜ = dist x y := by
  have : Nonempty X := ⟨x⟩
  have := IsLengthSpace.pathConnectedSpace (X := X)
  have hfr := nonempty_frontier_iff.mpr ⟨closure_nonempty_iff.mp ⟨x, hx⟩, Set.nonempty_compl.mp hs⟩
  rw [← infDist_frontier_eq_infDist_compl hx]
  exact isClosed_frontier.exists_infDist_eq_dist hfr x

end TauCeti.IsLengthSpace
