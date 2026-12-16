/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.MetricSpace.IteratedFunctionSystem.Basic
public import TauCeti.Topology.MetricSpace.IteratedFunctionSystem.Similarity.Basic

/-!
# Graph-directed iterated function systems and their attractors

A graph-directed system `G : TauCeti.GraphIFS V ι X` on a metric space `X` is a directed
multigraph with vertex type `V` and edge type `ι`, each edge `e` running from `G.src e` to
`G.tgt e`, together with a map `G e : X → X` for each edge that is Lipschitz with a prescribed
ratio `G.ratio e` in the open interval `(0, 1)`. An attractor of `G` is a family `K : V → Set X`
of nonempty compact sets with `K v = ⋃ {G e '' K (G.tgt e) | G.src e = v}` for every vertex `v`
(`TauCeti.GraphIFS.IsAttractor`), and `G` is a similarity system if each map multiplies every
distance by its ratio (`TauCeti.GraphIFS.IsSimilarity`).

Forgetting the graph gives the iterated function system `G.toIFS` with the same maps and ratios,
so the maps of words, their ratios and their Lipschitz bounds are those of `TauCeti.IFS`. A path
from a vertex `v` is a list of edges `σ = [e₁, ..., eₖ]` with `G.src e₁ = v` and
`G.src eⱼ₊₁ = G.tgt eⱼ` (`TauCeti.GraphIFS.IsPathFrom`), and `TauCeti.GraphIFS.pathEnd` gives
its last vertex. Paths are lists and not Mathlib's `Quiver.Path`: the edges form one flat type
with source and target maps, and lists are the index type of `TauCeti.IFS.wordMap`.

For an attractor `K`, every `K v` is the union of the images
`G.toIFS.wordMap σ '' K (G.pathEnd v σ)` over the paths `σ` from `v` of each fixed length
(`TauCeti.GraphIFS.IsAttractor.iUnion_wordMap_image_eq`).

An iterated function system is the graph-directed system with one vertex and all edges loops
(`TauCeti.IFS.toGraphIFS`): the attractors and the similarity conditions of the two agree
(`TauCeti.IFS.isAttractor_toGraphIFS_iff`, `TauCeti.IFS.isSimilarity_toGraphIFS_iff`). A vertex
that is the source of no edge has no attractor
(`TauCeti.GraphIFS.not_isAttractor_of_forall_src_ne`).

## References

* R. Daniel Mauldin and S. C. Williams, Hausdorff dimension in graph directed constructions,
  Transactions of the American Mathematical Society 309 (1988), 811-829: the setting (p. 811)
  and equation (3) (p. 812).
-/

public section

open Function Set
open scoped NNReal

namespace TauCeti

/-- A graph-directed system on a metric space `X`: a directed multigraph with vertex type `V`
and edge type `ι` (each edge `e` runs from `src e` to `tgt e`), and for each edge a map
`toFun e : X → X` with a Lipschitz bound `ratio e ∈ (0, 1)`. The map of an edge `e` carries the set
of its target vertex into the set of its source vertex. -/
structure GraphIFS (V : Type*) (ι : Type*) (X : Type*) [MetricSpace X] where
  /-- The source vertex of each edge. -/
  src : ι → V
  /-- The target vertex of each edge. -/
  tgt : ι → V
  /-- The map of each edge. -/
  toFun : ι → X → X
  /-- The prescribed contraction ratios. -/
  ratio : ι → ℝ≥0
  /-- Every ratio is positive. -/
  ratio_pos : ∀ e, 0 < ratio e
  /-- Every ratio is less than one. -/
  ratio_lt_one : ∀ e, ratio e < 1
  /-- Each map is Lipschitz with its prescribed ratio. -/
  lipschitz : ∀ e, LipschitzWith (ratio e) (toFun e)

namespace GraphIFS

variable {V ι X : Type*} [MetricSpace X]

attribute [coe] toFun

/-- A graph-directed system is used as the family of its maps. -/
instance : CoeFun (GraphIFS V ι X) fun _ => ι → X → X := ⟨GraphIFS.toFun⟩

/-- An attractor of `G` is a family of nonempty compact sets `K v`, one for each vertex, with
`K v = ⋃ {G e '' K (tgt e) | src e = v}` for every vertex `v`. -/
def IsAttractor (G : GraphIFS V ι X) (K : V → Set X) : Prop :=
  ∀ v, IsCompact (K v) ∧ (K v).Nonempty ∧ ⋃ (e : ι) (_ : G.src e = v), G e '' K (G.tgt e) = K v

/-- The maps are similarities with exactly the prescribed ratios. -/
def IsSimilarity (G : GraphIFS V ι X) : Prop :=
  ∀ e x y, dist (G e x) (G e y) = G.ratio e * dist x y

variable (G : GraphIFS V ι X)

/-- The iterated function system of the maps and the ratios of `G`, without the graph. Its words
give the maps `G.toIFS.wordMap σ` and the ratios `G.toIFS.wordRatio σ` of the paths `σ` of `G`:
`TauCeti.IFS.lipschitzWith_wordMap` says that the map of a word is Lipschitz with the ratio of
the word, and `TauCeti.IFS.wordRatio_le_maxRatio_pow` bounds the ratio of a word of length `k` by
the `k`-th power of the largest ratio. -/
def toIFS : IFS ι X where
  toFun := G.toFun
  ratio := G.ratio
  ratio_pos := G.ratio_pos
  ratio_lt_one := G.ratio_lt_one
  lipschitz := G.lipschitz

@[simp]
theorem coe_toIFS : ⇑G.toIFS = ⇑G :=
  (rfl)

@[simp]
theorem ratio_toIFS : G.toIFS.ratio = G.ratio :=
  (rfl)

/-! ### Paths -/

/-- `G.IsPathFrom v σ`: the list of edges `σ = [e₁, ..., eₖ]` is a path from the vertex `v`, that
is `G.src e₁ = v` and `G.src eⱼ₊₁ = G.tgt eⱼ` for each `j`. The empty list is a path from every
vertex. -/
def IsPathFrom : V → List ι → Prop
  | _, [] => True
  | v, e :: σ => G.src e = v ∧ IsPathFrom (G.tgt e) σ

/-- The last vertex of the list of edges `σ` read as a path from `v`: the target of the last
edge, and `v` for the empty list. -/
def pathEnd : V → List ι → V
  | v, [] => v
  | _, e :: σ => pathEnd (G.tgt e) σ

@[simp]
theorem isPathFrom_nil (v : V) : G.IsPathFrom v [] :=
  trivial

@[simp]
theorem isPathFrom_cons (v : V) (e : ι) (σ : List ι) :
    G.IsPathFrom v (e :: σ) ↔ G.src e = v ∧ G.IsPathFrom (G.tgt e) σ :=
  Iff.rfl

@[simp]
theorem pathEnd_nil (v : V) : G.pathEnd v [] = v :=
  (rfl)

@[simp]
theorem pathEnd_cons (v : V) (e : ι) (σ : List ι) : G.pathEnd v (e :: σ) = G.pathEnd (G.tgt e) σ :=
  (rfl)

/-! ### Attractors -/

variable {G} {K : V → Set X}

/-- A vertex that is the source of no edge has an empty union of images, so `G` has no
attractor. -/
theorem not_isAttractor_of_forall_src_ne {v : V} (hv : ∀ e, G.src e ≠ v) (K : V → Set X) :
    ¬ G.IsAttractor K := by
  intro hK
  obtain ⟨-, ⟨x, hx⟩, hKv⟩ := hK v
  rw [← hKv, mem_iUnion₂] at hx
  obtain ⟨e, he, -⟩ := hx
  exact hv e he

namespace IsAttractor

/-- The map of an edge sends the set of its target vertex into the set of its source vertex. -/
theorem image_subset (hK : G.IsAttractor K) (e : ι) : G e '' K (G.tgt e) ⊆ K (G.src e) := by
  rw [← (hK (G.src e)).2.2]
  exact subset_iUnion₂ (s := fun e' (_ : G.src e' = G.src e) ↦ G e' '' K (G.tgt e')) e rfl

/-- The map of a path from `v` sends the set of its last vertex into `K v`. -/
theorem wordMap_image_subset (hK : G.IsAttractor K) {v : V} {σ : List ι}
    (hσ : G.IsPathFrom v σ) : G.toIFS.wordMap σ '' K (G.pathEnd v σ) ⊆ K v := by
  induction σ generalizing v with
  | nil =>
    rw [IFS.wordMap_nil, image_id, pathEnd_nil]
  | cons e σ ih =>
    obtain ⟨rfl, hσ'⟩ := (G.isPathFrom_cons v e σ).1 hσ
    rw [IFS.wordMap_cons, image_comp, pathEnd_cons, coe_toIFS]
    exact (image_mono (ih hσ')).trans (hK.image_subset e)

/-- Every point of `K v` lies in the image of the set of the last vertex under the map of some
path from `v` of each given length. -/
theorem exists_mem_wordMap_image (hK : G.IsAttractor K) {v : V} {x : X} (hx : x ∈ K v) (k : ℕ) :
    ∃ σ : List ι, G.IsPathFrom v σ ∧ σ.length = k ∧
      x ∈ G.toIFS.wordMap σ '' K (G.pathEnd v σ) := by
  induction k generalizing v x with
  | zero =>
    refine ⟨[], G.isPathFrom_nil v, List.length_nil, ?_⟩
    rwa [IFS.wordMap_nil, image_id, pathEnd_nil]
  | succ k ih =>
    rw [← (hK v).2.2, mem_iUnion₂] at hx
    obtain ⟨e, rfl, y, hy, rfl⟩ := hx
    obtain ⟨σ, hσ, hlen, hyσ⟩ := ih hy
    refine ⟨e :: σ, (G.isPathFrom_cons _ e σ).2 ⟨rfl, hσ⟩, by rw [List.length_cons, hlen], ?_⟩
    rw [IFS.wordMap_cons, image_comp, pathEnd_cons, coe_toIFS]
    exact mem_image_of_mem _ hyσ

/-- For an attractor `K` and each `k`, the set `K v` is the union of the images
`G.toIFS.wordMap σ '' K (G.pathEnd v σ)` over the paths `σ` from `v` of length `k`
(Mauldin and Williams 1988, equation (3) applied `k` times). -/
theorem iUnion_wordMap_image_eq (hK : G.IsAttractor K) (k : ℕ) (v : V) :
    ⋃ (σ : List ι) (_ : G.IsPathFrom v σ ∧ σ.length = k),
      G.toIFS.wordMap σ '' K (G.pathEnd v σ) = K v := by
  refine (iUnion₂_subset fun σ hσ ↦ hK.wordMap_image_subset hσ.1).antisymm fun x hx ↦ ?_
  obtain ⟨σ, hσ, hlen, hxσ⟩ := hK.exists_mem_wordMap_image hx k
  exact mem_iUnion₂.2 ⟨σ, ⟨hσ, hlen⟩, hxσ⟩

end IsAttractor

end GraphIFS

/-! ### Iterated function systems as graph-directed systems -/

namespace IFS

variable {ι X : Type*} [MetricSpace X] (F : IFS ι X)

/-- An iterated function system as the graph-directed system with the one vertex `()` and each
map a loop at it, with the same maps and ratios. -/
def toGraphIFS : GraphIFS Unit ι X where
  src _ := ()
  tgt _ := ()
  toFun := F.toFun
  ratio := F.ratio
  ratio_pos := F.ratio_pos
  ratio_lt_one := F.ratio_lt_one
  lipschitz := F.lipschitz

@[simp]
theorem coe_toGraphIFS : ⇑F.toGraphIFS = ⇑F :=
  (rfl)

@[simp]
theorem ratio_toGraphIFS : F.toGraphIFS.ratio = F.ratio :=
  (rfl)

@[simp]
theorem toIFS_toGraphIFS : F.toGraphIFS.toIFS = F :=
  (rfl)

/-- A set `K` is an attractor of `F` exactly when the constant family `K` is an attractor of the
one-vertex system `F.toGraphIFS`. -/
@[simp]
theorem isAttractor_toGraphIFS_iff {K : Set X} :
    F.toGraphIFS.IsAttractor (fun _ ↦ K) ↔ F.IsAttractor K := by
  simp only [GraphIFS.IsAttractor, coe_toGraphIFS, iUnion_true, forall_const,
    isAttractor_iff]

/-- `F` is a similarity system exactly when the one-vertex system `F.toGraphIFS` is one. -/
@[simp]
theorem isSimilarity_toGraphIFS_iff : F.toGraphIFS.IsSimilarity ↔ F.IsSimilarity := by
  rw [GraphIFS.IsSimilarity, coe_toGraphIFS, ratio_toGraphIFS]
  exact ⟨fun h ↦ ⟨h⟩, fun h ↦ h.dist_image⟩

end IFS

end TauCeti
