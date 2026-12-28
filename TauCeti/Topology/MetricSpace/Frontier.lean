/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.MetricSpace.HausdorffDistance
import TauCeti.Topology.Frontier

/-!
# Distance to the frontier of a set

If the open balls about a point `x ∈ closure s` are preconnected, the distance from `x` to
`frontier s` equals its distance to `sᶜ`. For the extended distance this holds in every
pseudo-extended-metric space (`Metric.infEDist_frontier_eq_infEDist_compl`), and for the real
distance in every pseudometric space (`Metric.infDist_frontier_eq_infDist_compl`). The inequality
`infEDist x sᶜ ≤ infEDist x (frontier s)` follows from `frontier s ⊆ closure sᶜ` without any
assumption on the balls. For the reverse inequality, a preconnected ball about `x` that contains
a point of `sᶜ` also meets `s`, hence meets `frontier s`. In a proper pseudometric space, if
`sᶜ` is nonempty, some `y ∈ frontier s` therefore satisfies `dist x y = infDist x sᶜ`
(`Metric.exists_mem_frontier_dist_eq_infDist_compl`).

The assumption on balls holds in real normed spaces (`Metric.isPreconnected_eball`) and, more
generally, in length spaces (`TauCeti.IsLengthSpace.isPreconnected_eball`), such as Riemannian
manifolds with their Riemannian distance (`TauCeti.Manifold.isLengthSpace`). It does not make the
space a length space: the balls of `ℝ` with the distance `√|x - y|` are intervals. These results
allow a bound stated using the distance to the frontier to be expressed using the distance to the
complement.
-/

public section

open Set
open scoped ENNReal

namespace Metric

section Extended

variable {X : Type*} [PseudoEMetricSpace X] {s : Set X} {x : X}

/-- If the open balls about a point `x` of the closure of `s` are preconnected, the extended
distance from `x` to the frontier of `s` equals its extended distance to the complement of `s`. -/
theorem infEDist_frontier_eq_infEDist_compl (hball : ∀ r, IsPreconnected (eball x r))
    (hx : x ∈ closure s) : infEDist x (frontier s) = infEDist x sᶜ := by
  refine le_antisymm (le_infEDist.2 fun y hy ↦ le_of_forall_gt fun c hc ↦ ?_) ?_
  · obtain ⟨z, hz, hzs⟩ := (hball c).inter_frontier_nonempty
      (mem_closure_iff_nhds.1 hx _ (eball_mem_nhds x (zero_le.trans_lt hc)))
      ⟨y, mem_eball'.2 hc, hy⟩
    exact (infEDist_le_edist_of_mem hzs).trans_lt (mem_eball'.1 hz)
  · rw [← infEDist_closure (s := sᶜ), ← frontier_compl]
    exact infEDist_anti frontier_subset_closure

end Extended

variable {X : Type*} [PseudoMetricSpace X] {s : Set X} {x : X}

/-- If the open balls about a point `x` of the closure of `s` in a pseudometric space are
preconnected, the distance from `x` to the frontier of `s` equals its distance to the complement
of `s`. -/
theorem infDist_frontier_eq_infDist_compl (hball : ∀ r, IsPreconnected (eball x r))
    (hx : x ∈ closure s) : infDist x (frontier s) = infDist x sᶜ := by
  rw [infDist, infDist, infEDist_frontier_eq_infEDist_compl hball hx]

/-- Let `x` be a point of the closure of `s` in a proper pseudometric space, and let the open balls
about `x` be preconnected. If the complement of `s` is nonempty, there is a point `y` of the
frontier of `s` whose distance to `x` is the distance from `x` to the complement of `s`. For `x ∈ s`
in a finite-dimensional real normed space this is Mathlib's
`exists_mem_frontier_infDist_compl_eq_dist`. -/
theorem exists_mem_frontier_dist_eq_infDist_compl [ProperSpace X]
    (hball : ∀ r, IsPreconnected (eball x r)) (hx : x ∈ closure s) (hs : sᶜ.Nonempty) :
    ∃ y ∈ frontier s, dist x y = infDist x sᶜ := by
  have hfr : (frontier s).Nonempty := by
    rw [← ne_empty_iff_nonempty, ne_eq, ← infEDist_eq_top_iff (x := x),
      infEDist_frontier_eq_infEDist_compl hball hx]
    exact infEDist_ne_top hs
  obtain ⟨y, hy, hxy⟩ := isClosed_frontier.exists_infDist_eq_dist hfr x
  exact ⟨y, hy, by rw [← hxy, infDist_frontier_eq_infDist_compl hball hx]⟩

end Metric
