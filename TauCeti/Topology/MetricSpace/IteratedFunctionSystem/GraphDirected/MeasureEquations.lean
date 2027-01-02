/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.MetricSpace.IteratedFunctionSystem.GraphDirected.Basic
public import TauCeti.Topology.MetricSpace.IteratedFunctionSystem.Similarity.Basic

/-!
# The linear equations for the Hausdorff measures of graph-directed sets

Let `G : TauCeti.GraphIFS V ι X` be a graph-directed system of similarities with finitely many edges
and `K` an attractor of `G`. If, for a vertex `v`, the images `G e '' K (G.tgt e)` under the edges
`e` leaving `v` overlap in sets of `s`-dimensional Hausdorff measure zero, then

`μH[s] (K v) = ∑ e ∈ G.outEdges v, G.ratio e ^ s * μH[s] (K (G.tgt e))`

(`TauCeti.GraphIFS.IsAttractor.hausdorffMeasure_eq_sum`). So if this holds at every vertex and the
measures are finite and not all zero, they form an eigenvector for the eigenvalue `1` of the matrix
whose `(v, w)` entry is the sum of `G.ratio e ^ s` over the edges `e` from `v` to `w`.

## References

* R. D. Mauldin and S. C. Williams, *Hausdorff dimension in graph directed constructions*, Trans.
  Amer. Math. Soc. 309 (1988), 811–829.
-/

public section

open Function MeasureTheory Set
open scoped ENNReal

namespace TauCeti.GraphIFS.IsAttractor

variable {V ι X : Type*} [DecidableEq V] [Fintype ι] [MetricSpace X] [MeasurableSpace X]
  [BorelSpace X] {G : GraphIFS V ι X} {K : V → Set X} {s : ℝ}

/-- Let `K` be an attractor of a graph-directed system `G` of similarities with finitely many edges.
If the images `G e '' K (G.tgt e)` under the edges `e` leaving a vertex `v` overlap in sets of
`s`-dimensional Hausdorff measure zero, then the measure of `K v` is the sum of the measures of the
sets `K (G.tgt e)`, weighted by the powers `G.ratio e ^ s`. For `s < 0` both sides are `∞`. -/
theorem hausdorffMeasure_eq_sum (hK : G.IsAttractor K) (hG : G.IsSimilarity) {v : V}
    (hd : (G.outEdges v : Set ι).Pairwise (AEDisjoint μH[s] on fun e ↦ G e '' K (G.tgt e))) :
    μH[s] (K v) = ∑ e ∈ G.outEdges v, (G.ratio e : ℝ≥0∞) ^ s * μH[s] (K (G.tgt e)) := by
  rcases lt_or_ge s 0 with hs | hs
  · -- In negative dimensions every nonempty set has infinite measure.
    have htop (w : V) : μH[s] (K w) = ∞ :=
      (Measure.hausdorffMeasure_zero_or_top hs _).resolve_left
        (one_pos.trans_le (Measure.one_le_hausdorffMeasure_zero_of_nonempty (hK.nonempty w))).ne'
    obtain ⟨e, he⟩ := hK.surjective_src v
    rw [htop, eq_comm, ENNReal.sum_eq_top]
    exact ⟨e, by simpa using he, by rw [htop, ENNReal.mul_top (ENNReal.rpow_pos
      (ENNReal.coe_pos.2 (G.ratio_pos e)) ENNReal.coe_ne_top).ne']⟩
  have h : K v = ⋃ e ∈ G.outEdges v, G e '' K (G.tgt e) := by
    simpa using (hK.iUnion_image_eq v).symm
  rw [h, measure_biUnion_finset₀ hd fun e _ ↦
    ((hK.isCompact _).image (G.continuous e)).measurableSet.nullMeasurableSet]
  exact Finset.sum_congr rfl fun e _ ↦ hG.hausdorffMeasure_image hs e _

end TauCeti.GraphIFS.IsAttractor
