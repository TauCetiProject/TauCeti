/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.MultiDigraph.Walk
public import TauCeti.Topology.MetricSpace.IteratedFunctionSystem.Basic

import TauCeti.Topology.MetricSpace.HausdorffDistance

/-!
# Graph-directed systems and their attractors

A graph-directed system `G : TauCeti.GraphIFS V ι X` on a metric space `X` is a directed multigraph
with vertex type `V` and edge type `ι` together with an iterated function system indexed by the
edges: the edge `e` runs from `G.src e` to `G.tgt e`, and its map `G e : X → X` is Lipschitz with
the prescribed ratio `G.ratio e` in `(0, 1)`. The map of an edge carries the set of its target
vertex into the set of its source vertex: an attractor of `G` is a family `K : V → Set X` of
nonempty compact sets with `K v = ⋃ {G e '' K (G.tgt e) | G.src e = v}` for every vertex `v`
(`TauCeti.GraphIFS.IsAttractor`).

The structure extends `TauCeti.IFS ι X`, the system of all the maps with the graph forgotten. So
the composite `G.wordMap σ` of the maps along a list `σ` of edges, its ratio `G.wordRatio σ`, the
largest ratio `G.maxRatio`, the similarity condition `G.IsSimilarity`, and the lemmas on them are
those of iterated function systems. It also extends `TauCeti.MultiDigraph V ι`, whose walks
`G.IsWalk v w σ` are the lists of edges along which the maps are composed.

## Main results

* `TauCeti.GraphIFS.IsAttractor.surjective_src`: if a system has an attractor, then every vertex is
  the source of an edge.
* `TauCeti.GraphIFS.IsAttractor.iUnion_wordMap_image_eq`: for an attractor `K` and every `n`, the
  set `K v` is the union of the images `G.wordMap σ '' K w` over the walks `σ` of length `n` from
  `v`, where `w` is the last vertex of `σ`.
* `TauCeti.GraphIFS.IsAttractor.subset_of_isClosed`: if nonempty closed sets `C v`, one for each of
  finitely many vertices, are sent into each other by the maps of the edges, then `K v ⊆ C v` for
  every attractor `K`.
* `TauCeti.GraphIFS.isAttractor_iff_isAttractor_toIFS`: over a graph with one vertex, an attractor
  is an attractor of the iterated function system of the maps.

## References

* R. D. Mauldin and S. C. Williams, *Hausdorff dimension in graph directed constructions*, Trans.
  Amer. Math. Soc. 309 (1988), 811–829.
-/

public section

open Metric Set
open scoped NNReal

namespace TauCeti

/-- A graph-directed system on a metric space `X`: a directed multigraph with vertex type `V` and
edge type `ι`, the edge `e` running from `src e` to `tgt e`, together with a map `X → X` for each
edge, Lipschitz with a prescribed constant `ratio e` in the open interval `(0, 1)`. The map of an
edge carries the set of its target vertex into the set of its source vertex. -/
structure GraphIFS (V ι X : Type*) [MetricSpace X] extends IFS ι X, MultiDigraph V ι

namespace GraphIFS

variable {V ι X : Type*} [MetricSpace X] (G : GraphIFS V ι X)

/-- A graph-directed system is used as the family of its maps. -/
instance : CoeFun (GraphIFS V ι X) fun _ ↦ ι → X → X := ⟨fun G ↦ G.toIFS⟩

/-- Two graph-directed systems with the same graph, the same maps and the same ratios are equal. -/
@[ext]
theorem ext {G H : GraphIFS V ι X} (h : ∀ e, G e = H e) (hr : ∀ e, G.ratio e = H.ratio e)
    (hs : ∀ e, G.src e = H.src e) (ht : ∀ e, G.tgt e = H.tgt e) : G = H := by
  cases G
  cases H
  congr
  · exact IFS.ext h hr
  · exact MultiDigraph.ext (funext hs) (funext ht)

variable {G} {v w : V} {σ : List ι}

/-- If the map of each edge carries the set of its target into the set of its source, then the
composite along a walk carries the set of its last vertex into the set of its first vertex. -/
theorem mapsTo_wordMap_of_isWalk {s : V → Set X}
    (hs : ∀ e, MapsTo (G e) (s (G.tgt e)) (s (G.src e))) (h : G.IsWalk v w σ) :
    MapsTo (G.wordMap σ) (s w) (s v) := by
  induction h with
  | nil v => simpa using mapsTo_id (s v)
  | cons e _ ih => simpa using (hs e).comp ih

/-! ### Attractors -/

variable (G) in
/-- An attractor of a graph-directed system `G` is a family `K` of nonempty compact sets, one for
each vertex, such that `K v` is the union of the images `G e '' K (G.tgt e)` over the edges `e`
with source `v`. -/
structure IsAttractor (K : V → Set X) : Prop where
  /-- Every set of an attractor is compact. -/
  isCompact (v : V) : IsCompact (K v)
  /-- Every set of an attractor is nonempty. -/
  nonempty (v : V) : (K v).Nonempty
  /-- The set of a vertex is the union of the images of the sets of the targets of the edges
  leaving it. -/
  iUnion_image_eq (v : V) : ⋃ (e : ι) (_ : G.src e = v), G e '' K (G.tgt e) = K v

variable {K : V → Set X} {x : X}

namespace IsAttractor

/-- A point lies in the set of the vertex `v` when it is the image, under the map of an edge
leaving `v`, of a point of the set of the target of that edge. -/
theorem mem_iff (hK : G.IsAttractor K) :
    x ∈ K v ↔ ∃ e, G.src e = v ∧ ∃ y ∈ K (G.tgt e), G e y = x := by
  rw [← hK.iUnion_image_eq v]
  simp

/-- If a graph-directed system has an attractor, then every vertex is the source of an edge. -/
theorem surjective_src (hK : G.IsAttractor K) : Function.Surjective G.src := fun v ↦
  have ⟨_, hx⟩ := hK.nonempty v
  have ⟨e, he, _⟩ := hK.mem_iff.1 hx
  ⟨e, he⟩

theorem mapsTo (hK : G.IsAttractor K) (e : ι) : MapsTo (G e) (K (G.tgt e)) (K (G.src e)) :=
  fun y hy ↦ hK.mem_iff.2 ⟨e, rfl, y, hy, rfl⟩

/-- The composite along a walk maps the set of the last vertex into the set of the first vertex. -/
theorem mapsTo_wordMap (hK : G.IsAttractor K) (h : G.IsWalk v w σ) :
    MapsTo (G.wordMap σ) (K w) (K v) :=
  mapsTo_wordMap_of_isWalk hK.mapsTo h

/-- For every `n`, each point of the set of a vertex `v` is the image, under the composite along a
walk of length `n` from `v`, of a point of the set of the last vertex of the walk. -/
theorem exists_isWalk_mem_wordMap_image (hK : G.IsAttractor K) (hx : x ∈ K v) (n : ℕ) :
    ∃ w σ, G.IsWalk v w σ ∧ σ.length = n ∧ x ∈ G.wordMap σ '' K w := by
  induction n generalizing v x with
  | zero => exact ⟨v, [], .nil v, rfl, by simpa using hx⟩
  | succ n ih =>
    obtain ⟨e, rfl, y, hy, rfl⟩ := hK.mem_iff.1 hx
    obtain ⟨w, σ, hσ, hn, hyσ⟩ := ih hy
    refine ⟨w, e :: σ, .cons e hσ, by simp [hn], ?_⟩
    rw [IFS.wordMap_cons, image_comp]
    exact mem_image_of_mem _ hyσ

/-- For every `n`, the set of a vertex `v` is the union, over the walks of length `n` from `v`, of
the images of the sets of their last vertices. -/
theorem iUnion_wordMap_image_eq (hK : G.IsAttractor K) (v : V) (n : ℕ) :
    ⋃ (w : V) (σ : List ι) (_ : G.IsWalk v w σ ∧ σ.length = n), G.wordMap σ '' K w = K v := by
  refine Subset.antisymm ?_ fun x hx ↦ ?_
  · simp only [iUnion_subset_iff]
    exact fun w σ h ↦ (hK.mapsTo_wordMap h.1).image_subset
  · obtain ⟨w, σ, hσ, hn, hxσ⟩ := hK.exists_isWalk_mem_wordMap_image hx n
    simp only [mem_iUnion]
    exact ⟨w, σ, ⟨hσ, hn⟩, hxσ⟩

/-- Let `C` be a family of nonempty closed sets, one for each of finitely many vertices, such that
the map of each edge sends the set of its target into the set of its source. Then every attractor
lies in `C`, vertex by vertex. The proof adapts the maximum-distance argument first given in Tau
Ceti for iterated function systems, as `TauCeti.IFS.IsAttractor.subset_of_isClosed`. -/
theorem subset_of_isClosed [Finite V] (hK : G.IsAttractor K) {C : V → Set X}
    (hC : ∀ v, IsClosed (C v)) (hne : ∀ v, (C v).Nonempty)
    (hinv : ∀ e, MapsTo (G e) (C (G.tgt e)) (C (G.src e))) (v : V) : K v ⊆ C v := by
  have : Nonempty V := ⟨v⟩
  -- A positive maximum over all vertices of the distance to `C` would strictly decrease from a
  -- preimage.
  choose x hx hmax using fun v ↦ (hK.isCompact v).exists_isMaxOn (hK.nonempty v)
    (continuous_infDist_pt (C v)).continuousOn
  obtain ⟨u, hu⟩ := Finite.exists_max fun v ↦ infDist (x v) (C v)
  obtain ⟨e, rfl, y, hy, hyx⟩ := hK.mem_iff.1 (hx u)
  intro z hz
  by_contra hzC
  have hpos := (((hC v).notMem_iff_infDist_pos (hne v)).1 hzC).trans_le ((hmax v hz).trans (hu v))
  have hlt : (G.ratio e : ℝ) < 1 := mod_cast G.ratio_lt_one e
  refine lt_irrefl (infDist (x (G.src e)) (C (G.src e))) <| calc
    infDist (x (G.src e)) (C (G.src e)) ≤ G.ratio e * infDist y (C (G.tgt e)) :=
      hyx ▸ (G.lipschitz e).infDist_le_mul_infDist_of_mapsTo (hinv e) (hne _) y
    _ ≤ G.ratio e * infDist (x (G.src e)) (C (G.src e)) :=
      mul_le_mul_of_nonneg_left ((hmax _ hy).trans (hu _)) (G.ratio e).coe_nonneg
    _ < infDist (x (G.src e)) (C (G.src e)) := mul_lt_of_lt_one_left hpos hlt

end IsAttractor

/-- Over a graph with one vertex, on which every edge is a loop, an attractor of the
graph-directed system is an attractor of the iterated function system of its maps. -/
theorem isAttractor_iff_isAttractor_toIFS [Subsingleton V] (v : V) :
    G.IsAttractor K ↔ G.toIFS.IsAttractor (K v) := by
  have h (w : V) : ⋃ (e : ι) (_ : G.src e = w), G e '' K (G.tgt e) = ⋃ e, G e '' K v :=
    iUnion_congr fun e ↦ by simp [Subsingleton.elim (G.src e) w, Subsingleton.elim (G.tgt e) v]
  refine ⟨fun hK ↦ ⟨hK.isCompact v, hK.nonempty v, (h v).symm.trans (hK.iUnion_image_eq v)⟩,
    fun hK ↦ ⟨fun w ↦ ?_, fun w ↦ ?_, fun w ↦ (h w).trans ?_⟩⟩ <;>
  rw [Subsingleton.elim w v]
  exacts [hK.isCompact, hK.nonempty, hK.iUnion_image_eq]

end GraphIFS

end TauCeti
