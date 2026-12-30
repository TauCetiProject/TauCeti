/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Hausdorff convergence of decreasing families of compact sets

In a metric space a decreasing family of compact sets, indexed by any preorder, converges in the
Hausdorff distance to its intersection (`Metric.tendsto_hausdorffDist_iInter_of_antitone`). For
example, the intersections of a compact set with finitely many sets from a family of closed sets
converge, along the finite subfamilies ordered by inclusion, to its intersection with all of them.
-/

public section

open Filter Set
open scoped Topology

namespace Metric

/-- **A decreasing family of compact sets converges to its intersection**: if `K i` is a family of
compact sets of a metric space, antitone in an index `i` from a preorder, then the Hausdorff
distance from `K i` to `⋂ j, K j` tends to `0` along `atTop`. If some `K i` is empty, then so
are the later ones and the intersection, and the distances are eventually `0`. If the preorder is
empty or not directed, then `atTop` is the trivial filter and the statement is empty. -/
theorem tendsto_hausdorffDist_iInter_of_antitone {X ι : Type*} [MetricSpace X] [Preorder ι]
    {K : ι → Set X} (hK : Antitone K) (hc : ∀ i, IsCompact (K i)) :
    Tendsto (fun i ↦ hausdorffDist (K i) (⋂ j, K j)) atTop (𝓝 0) := by
  -- `atTop` is trivial unless the index type is nonempty and directed
  rcases (atTop : Filter ι).eq_or_neBot with h | h
  · simp [h]
  obtain ⟨_, _⟩ := atTop_neBot_iff.1 h
  have hdir : Directed (· ⊇ ·) K := hK.directed_ge
  refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
  obtain ⟨i, hi⟩ := exists_subset_nhds_of_isCompact' hdir hc (fun i ↦ (hc i).isClosed)
    (isOpen_thickening.mem_nhdsSet.2 (self_subset_thickening (half_pos hε) (⋂ j, K j)))
  filter_upwards [eventually_ge_atTop i] with k hk
  rw [Real.dist_0_eq_abs, abs_of_nonneg hausdorffDist_nonneg]
  refine (hausdorffDist_le_of_mem_dist (half_pos hε).le (fun x hx ↦ ?_) fun x hx ↦ ?_).trans_lt
    (half_lt_self hε)
  · obtain ⟨y, hy, hxy⟩ := mem_thickening_iff.1 (hi (hK hk hx))
    exact ⟨y, hy, hxy.le⟩
  · exact ⟨x, mem_iInter.1 hx k, by simpa using (half_pos hε).le⟩

end Metric
