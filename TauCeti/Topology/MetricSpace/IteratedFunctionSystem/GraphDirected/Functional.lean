/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Hausdorff
public import TauCeti.Topology.MetricSpace.IteratedFunctionSystem.GraphDirected.PerronRoot

/-!
# Graph-directed systems on functional graphs

A directed multigraph is *functional* when every vertex is the source of exactly one edge, that is,
when the source map `G.src` of a graph-directed system `G : TauCeti.GraphIFS V ι X` is bijective.
A single cycle `v₀ → v₁ → ⋯ → vₙ₋₁ → v₀` is the basic example; a functional graph with finitely
many vertices consists of cycles with trees leading into them.

On a functional graph the theory of graph-directed sets degenerates.

* Every vertex has out-degree `1`, so the matrix of edge counts has spectral radius `1`, and the
  exponent at which the Perron root is `1` is `0`
  (`TauCeti.GraphIFS.perronRoot_eq_one_iff_of_bijective_src`).
* If there are finitely many vertices, every set of an attractor is a single point
  (`TauCeti.GraphIFS.IsAttractor.exists_eq_singleton_of_injective_src`): the set of a vertex is the
  image of one set of the attractor under one map, so the largest of the diameters is at most a
  ratio below `1` times itself. A family of points is an attractor exactly when the map of each edge
  sends the point of its target to the point of its source
  (`TauCeti.GraphIFS.isAttractor_singleton_iff`, for every graph in which each vertex is the source
  of an edge).
* Hence every set of an attractor has `0`-dimensional Hausdorff measure `1`
  (`TauCeti.GraphIFS.IsAttractor.hausdorffMeasure_zero_eq_one_of_injective_src`) and Hausdorff
  dimension `0` (`Set.Subsingleton.dimH_zero`). So the conclusions of the theorem of Mauldin and
  Williams, positive and finite measure and Hausdorff dimension at the exponent, hold here with no
  similarity hypothesis and no open set condition.

Finiteness of the vertex set is needed for the sets to be points: over the vertices `ℕ`, with an
edge `n → n + 1` carrying the map `x ↦ x / 2` of `ℝ` for every `n`, the intervals `[0, 2 ^ n]` form
an attractor.

## References

* R. D. Mauldin and S. C. Williams, *Hausdorff dimension in graph directed constructions*, Trans.
  Amer. Math. Soc. 309 (1988), 811–829.
-/

public section

open Function MeasureTheory Set
open scoped ENNReal NNReal

namespace TauCeti.GraphIFS

variable {V ι X : Type*} [MetricSpace X] {G : GraphIFS V ι X}

/-! ### The exponent -/

section PerronRoot

variable [DecidableEq V] [Fintype V] [Fintype ι] [Nonempty V]

/-- If every vertex is the source of exactly one edge, then the spectral radius of the matrix of
edge counts is `1`. -/
theorem perronRoot_zero_eq_one_of_bijective_src (h : Bijective G.src) : G.perronRoot 0 = 1 := by
  simpa using perronRoot_zero_eq_of_forall_outDegree_eq
    ((MultiDigraph.forall_outDegree_eq_one_iff _).2 h)

/-- If every vertex is the source of exactly one edge, then the Perron root is `1` exactly at the
exponent `0`. -/
theorem perronRoot_eq_one_iff_of_bijective_src (h : Bijective G.src) {s : ℝ} :
    G.perronRoot s = 1 ↔ s = 0 := by
  rw [← perronRoot_zero_eq_one_of_bijective_src h, (strictAnti_perronRoot h.2).injective.eq_iff]

end PerronRoot

/-! ### Attractors -/

variable {K : V → Set X}

namespace IsAttractor

/-- If every vertex is the source of at most one edge, then the set of the source of an edge is the
image of the set of its target under the map of the edge. -/
theorem image_eq_of_injective_src (hK : G.IsAttractor K) (h : Injective G.src) (e : ι) :
    G e '' K (G.tgt e) = K (G.src e) := by
  refine (hK.mapsTo e).image_subset.antisymm fun x hx ↦ ?_
  obtain ⟨e', he', y, hy, rfl⟩ := hK.mem_iff.1 hx
  obtain rfl := h he'
  exact mem_image_of_mem _ hy

/-- If there are finitely many vertices and every vertex is the source of at most one edge, then
every set of an attractor has at most one point. -/
theorem subsingleton_of_injective_src [Finite V] (hK : G.IsAttractor K) (h : Injective G.src)
    (v : V) : (K v).Subsingleton := by
  have : Nonempty V := ⟨v⟩
  -- The largest diameter, attained at the source of an edge `e`, is at most `G.ratio e` times
  -- itself.
  obtain ⟨w, hw⟩ := Finite.exists_max fun w ↦ Metric.ediam (K w)
  obtain ⟨e, rfl⟩ := hK.surjective_src w
  have hle : Metric.ediam (K (G.src e)) ≤ G.ratio e * Metric.ediam (K (G.src e)) :=
    calc Metric.ediam (K (G.src e)) = Metric.ediam (G e '' K (G.tgt e)) := by
          rw [hK.image_eq_of_injective_src h]
      _ ≤ G.ratio e * Metric.ediam (K (G.tgt e)) := (G.lipschitz e).ediam_image_le _
      _ ≤ G.ratio e * Metric.ediam (K (G.src e)) := by gcongr _ * ?_; exact hw _
  have h₀ : Metric.ediam (K (G.src e)) = 0 := by
    by_contra hne
    have htop := (hK.isCompact (G.src e)).isBounded.ediam_ne_top
    have hlt := ENNReal.mul_lt_mul_right hne htop (ENNReal.coe_lt_one_iff.2 (G.ratio_lt_one e))
    rw [mul_one, mul_comm] at hlt
    exact hle.not_gt hlt
  exact Metric.ediam_eq_zero_iff.1 (nonpos_iff_eq_zero.1 ((hw v).trans h₀.le))

/-- **The sets of an attractor over a functional graph are points.** If there are finitely many
vertices and every vertex is the source of at most one edge, then every set of an attractor is a
single point. -/
theorem exists_eq_singleton_of_injective_src [Finite V] (hK : G.IsAttractor K)
    (h : Injective G.src) (v : V) : ∃ x, K v = {x} :=
  ((hK.subsingleton_of_injective_src h v).eq_empty_or_singleton).resolve_left
    (hK.nonempty v).ne_empty

/-- If there are finitely many vertices and every vertex is the source of at most one edge, then
every set of an attractor has `0`-dimensional Hausdorff measure `1`. The exponent at which the
Perron root is `1` is then `0` (`TauCeti.GraphIFS.perronRoot_eq_one_iff_of_bijective_src`), so the
sets have positive and finite Hausdorff measure at the exponent. -/
theorem hausdorffMeasure_zero_eq_one_of_injective_src [MeasurableSpace X] [BorelSpace X] [Finite V]
    (hK : G.IsAttractor K) (h : Injective G.src) (v : V) : μH[0] (K v) = 1 := by
  obtain ⟨x, hx⟩ := hK.exists_eq_singleton_of_injective_src h v
  rw [hx, Measure.hausdorffMeasure_zero_singleton]

end IsAttractor

/-- If every vertex is the source of an edge, then a family of points is an attractor exactly when
the map of each edge sends the point of its target to the point of its source. -/
theorem isAttractor_singleton_iff (h : Surjective G.src) {p : V → X} :
    G.IsAttractor (fun v ↦ {p v}) ↔ ∀ e, G e (p (G.tgt e)) = p (G.src e) := by
  refine ⟨fun hK e ↦ hK.mapsTo e rfl, fun hp ↦ ⟨fun _ ↦ isCompact_singleton,
    fun _ ↦ singleton_nonempty _, fun v ↦ ?_⟩⟩
  ext x
  simp only [image_singleton, mem_iUnion, mem_singleton_iff, exists_prop]
  refine ⟨fun ⟨e, he, hx⟩ ↦ by rw [hx, hp, he], fun hx ↦ ?_⟩
  obtain ⟨e, rfl⟩ := h v
  exact ⟨e, rfl, hx.trans (hp e).symm⟩

end TauCeti.GraphIFS
