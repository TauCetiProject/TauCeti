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
are preconnected, so a ball about `x ∈ s` containing a point of `sᶜ` meets `frontier s`. In a
proper length space the distance from `x` to a nonempty `sᶜ` is therefore attained at a point of
`frontier s` (`TauCeti.IsLengthSpace.exists_mem_frontier_infDist_compl_eq_dist`).

This extends `TauCeti.infDist_frontier_eq_infDist_compl` from real normed spaces to length
spaces, such as Riemannian manifolds with their Riemannian distance
(`TauCeti.Manifold.isLengthSpace`).
-/

public section

open Metric Set
open scoped ENNReal

namespace TauCeti.IsLengthSpace

variable {X : Type*} [PseudoMetricSpace X] [IsLengthSpace X] {s : Set X} {x : X}

/-- In a length space, the extended distance from a point of the closure of `s` to the frontier
of `s` equals its extended distance to the complement of `s`. -/
theorem infEDist_frontier_eq_infEDist_compl (hx : x ∈ closure s) :
    infEDist x (frontier s) = infEDist x sᶜ := by
  refine le_antisymm ?_ ?_
  · by_cases hxs : x ∈ s
    · refine le_infEDist.2 fun y hy ↦ le_of_forall_gt fun c hc ↦ ?_
      obtain ⟨z, hz, hzs⟩ :=
        (TauCeti.IsLengthSpace.isPreconnected_eball x c).inter_frontier_nonempty
          ⟨x, mem_eball_self (zero_le.trans_lt hc), hxs⟩
          ⟨y, by rwa [mem_eball, edist_comm], hy⟩
      exact (infEDist_le_edist_of_mem hzs).trans_lt (by rwa [mem_eball, edist_comm] at hz)
    · have hx_fr : x ∈ frontier s := by
        rw [frontier_eq_closure_inter_closure]
        exact ⟨hx, subset_closure (mem_compl hxs)⟩
      simp [infEDist_zero_of_mem hx_fr]
  · rw [← infEDist_closure]
    exact infEDist_anti fun _ hw ↦ by
      rw [frontier_eq_closure_inter_closure] at hw
      exact hw.2

/-- In a length space, the distance from a point of the closure of `s` to the frontier of `s`
equals its distance to the complement of `s`. -/
theorem infDist_frontier_eq_infDist_compl (hx : x ∈ closure s) :
    infDist x (frontier s) = infDist x sᶜ := by
  rw [infDist, infDist, infEDist_frontier_eq_infEDist_compl hx]

/-- In a proper length space, the distance from a point of the closure of `s` to a nonempty
complement of `s` is attained at a point of the frontier of `s`. -/
theorem exists_mem_frontier_infDist_compl_eq_dist [ProperSpace X] (hx : x ∈ closure s)
    (hs : sᶜ.Nonempty) : ∃ y ∈ frontier s, infDist x sᶜ = dist x y := by
  have hfr : (frontier s).Nonempty := by
    by_contra h
    have hclopen := isClopen_iff_frontier_eq_empty.2 (not_nonempty_iff_eq_empty.1 h)
    have : Nonempty X := ⟨x⟩
    have := IsLengthSpace.pathConnectedSpace (X := X)
    obtain ⟨y, hy⟩ := hs
    exact hy (hclopen.eq_univ (closure_nonempty_iff.1 ⟨x, hx⟩) ▸ mem_univ y)
  rw [← infDist_frontier_eq_infDist_compl hx]
  exact isClosed_frontier.exists_infDist_eq_dist hfr x

end TauCeti.IsLengthSpace
