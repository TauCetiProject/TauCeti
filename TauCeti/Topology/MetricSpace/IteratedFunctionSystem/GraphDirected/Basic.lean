/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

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

The structure extends `TauCeti.IFS ι X`, and forgetting the graph gives the iterated function
system `G.toIFS` with the same maps and ratios. So the maps `G.toIFS.wordMap σ` of words, their
ratios `G.toIFS.wordRatio σ` and their Lipschitz bounds are those of `TauCeti.IFS`:
`TauCeti.IFS.lipschitzWith_wordMap` says that the map of a word is Lipschitz with the ratio of the
word, and `TauCeti.IFS.wordRatio_le_maxRatio_pow` bounds the ratio of a word of length `k` by the
`k`-th power of the supremum of the edge ratios (`G.toIFS.maxRatio`). A path
from a vertex `v` is a list of edges `σ = [e₁, ..., eₖ]` with `G.src e₁ = v` and
`G.src eⱼ₊₁ = G.tgt eⱼ` (`TauCeti.GraphIFS.IsPathFrom`), and `TauCeti.GraphIFS.pathEnd` gives
its last vertex. Paths are lists and not Mathlib's `Quiver.Path`: the edges form one flat type
with source and target maps, and lists are the index type of `TauCeti.IFS.wordMap`.

For an attractor `K`, every `K v` is the union of the images
`G.toIFS.wordMap σ '' K (G.pathEnd v σ)` over the paths `σ` from `v` of each fixed length
(`TauCeti.GraphIFS.IsAttractor.iUnion_wordMap_image_eq`). The three proofs of this decomposition
have the same structure as the proofs of `TauCeti.IFS.IsAttractor.wordMap_image_subset`,
`TauCeti.IFS.IsAttractor.exists_mem_wordMap_image` and
`TauCeti.IFS.IsAttractor.iUnion_wordMap_image_eq` for an iterated function system. The inclusion
of the images holds for every family of sets that the maps of the edges preserve
(`TauCeti.GraphIFS.wordMap_image_subset`).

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

open Set

namespace TauCeti

/-- A graph-directed system on a metric space `X`: a directed multigraph with vertex type `V`
and edge type `ι` (each edge `e` runs from `src e` to `tgt e`), and for each edge a map
`toFun e : X → X` with a Lipschitz bound `ratio e ∈ (0, 1)`. The maps and the ratios form the
iterated function system `toIFS`. For an attractor `K` of a system `G`, the map of an edge `e`
carries the set `K (G.tgt e)` into the set `K (G.src e)`. -/
structure GraphIFS (V : Type*) (ι : Type*) (X : Type*) [MetricSpace X] extends IFS ι X where
  /-- The source vertex of each edge. -/
  src : ι → V
  /-- The target vertex of each edge. -/
  tgt : ι → V

namespace GraphIFS

variable {V ι X : Type*} [MetricSpace X]

/-- A graph-directed system is used as the family of the maps of its iterated function system. -/
instance : CoeFun (GraphIFS V ι X) fun _ => ι → X → X := ⟨fun G ↦ ⇑G.toIFS⟩

/-- Two graph-directed systems with the same maps, the same ratios, and the same source and target
of each edge are equal. -/
@[ext]
theorem ext {G G' : GraphIFS V ι X} (h : ∀ e, G e = G' e) (hr : ∀ e, G.ratio e = G'.ratio e)
    (hs : ∀ e, G.src e = G'.src e) (ht : ∀ e, G.tgt e = G'.tgt e) : G = G' := by
  cases G
  cases G'
  congr
  · exact IFS.ext h hr
  · exact funext hs
  · exact funext ht

/-- An attractor of `G` is a family of nonempty compact sets `K v`, one for each vertex, with
`K v = ⋃ {G e '' K (tgt e) | src e = v}` for every vertex `v`. -/
def IsAttractor (G : GraphIFS V ι X) (K : V → Set X) : Prop :=
  ∀ v, IsCompact (K v) ∧ (K v).Nonempty ∧ ⋃ (e : ι) (_ : G.src e = v), G e '' K (G.tgt e) = K v

/-- The maps are similarities with exactly the prescribed ratios: the iterated function system
`G.toIFS` is a similarity system. -/
abbrev IsSimilarity (G : GraphIFS V ι X) : Prop :=
  G.toIFS.IsSimilarity

/-- The defining property of an attractor of `G`. -/
theorem isAttractor_iff {G : GraphIFS V ι X} {K : V → Set X} :
    G.IsAttractor K ↔ ∀ v, IsCompact (K v) ∧ (K v).Nonempty ∧
      ⋃ (e : ι) (_ : G.src e = v), G e '' K (G.tgt e) = K v :=
  Iff.rfl

/-- The defining property of a similarity system. -/
theorem isSimilarity_iff {G : GraphIFS V ι X} :
    G.IsSimilarity ↔ ∀ e x y, dist (G e x) (G e y) = G.ratio e * dist x y :=
  ⟨fun h ↦ h.dist_image, fun h ↦ ⟨h⟩⟩

variable (G : GraphIFS V ι X)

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

/-- The empty list is a path from every vertex. -/
@[simp]
theorem isPathFrom_nil (v : V) : G.IsPathFrom v [] :=
  trivial

/-- The list `e :: σ` is a path from `v` exactly when `e` leaves `v` and `σ` is a path from the
target of `e`. -/
@[simp]
theorem isPathFrom_cons (v : V) (e : ι) (σ : List ι) :
    G.IsPathFrom v (e :: σ) ↔ G.src e = v ∧ G.IsPathFrom (G.tgt e) σ :=
  Iff.rfl

/-- The empty path from `v` ends at `v`. -/
@[simp]
theorem pathEnd_nil (v : V) : G.pathEnd v [] = v :=
  (rfl)

/-- The path `e :: σ` ends where the path `σ` from the target of `e` ends. -/
@[simp]
theorem pathEnd_cons (v : V) (e : ι) (σ : List ι) : G.pathEnd v (e :: σ) = G.pathEnd (G.tgt e) σ :=
  (rfl)

/-- The list `σ ++ τ` is a path from `v` exactly when `σ` is a path from `v` and `τ` is a path from
the last vertex of `σ`. -/
@[simp]
theorem isPathFrom_append (v : V) (σ τ : List ι) :
    G.IsPathFrom v (σ ++ τ) ↔ G.IsPathFrom v σ ∧ G.IsPathFrom (G.pathEnd v σ) τ := by
  induction σ generalizing v with
  | nil => simp
  | cons e σ ih => simp [ih, and_assoc]

/-- The path `σ ++ τ` from `v` ends where the path `τ` from the last vertex of `σ` ends. -/
@[simp]
theorem pathEnd_append (v : V) (σ τ : List ι) :
    G.pathEnd v (σ ++ τ) = G.pathEnd (G.pathEnd v σ) τ := by
  induction σ generalizing v with
  | nil => simp
  | cons e σ ih => simp [ih]

variable {G}

/-- Let `U` be a family of sets, one for each vertex. If the map of each edge sends the set of its
target vertex into the set of its source vertex, then the map of a path from `v` sends the set of
its last vertex into `U v`. -/
theorem wordMap_image_subset {U : V → Set X} (hU : ∀ e, G e '' U (G.tgt e) ⊆ U (G.src e)) {v : V}
    {σ : List ι} (hσ : G.IsPathFrom v σ) : G.toIFS.wordMap σ '' U (G.pathEnd v σ) ⊆ U v := by
  induction σ generalizing v with
  | nil =>
    rw [IFS.wordMap_nil, image_id, pathEnd_nil]
  | cons e σ ih =>
    obtain ⟨rfl, hσ'⟩ := (G.isPathFrom_cons v e σ).1 hσ
    rw [IFS.wordMap_cons, image_comp, pathEnd_cons]
    exact (image_mono (ih hσ')).trans (hU e)

/-! ### Attractors -/

variable {K : V → Set X}

namespace IsAttractor

/-- Each set `K v` of an attractor `K` is compact. -/
theorem isCompact (hK : G.IsAttractor K) (v : V) : IsCompact (K v) :=
  (hK v).1

/-- Each set `K v` of an attractor `K` is nonempty. -/
theorem nonempty (hK : G.IsAttractor K) (v : V) : (K v).Nonempty :=
  (hK v).2.1

/-- Each set `K v` of an attractor is the union of the images `G e '' K (G.tgt e)` over the edges
`e` from `v`. -/
theorem iUnion_image_eq (hK : G.IsAttractor K) (v : V) :
    ⋃ (e : ι) (_ : G.src e = v), G e '' K (G.tgt e) = K v :=
  (hK v).2.2

/-- For an attractor `K`, the map of an edge sends the set of its target vertex into the set of
its source vertex. -/
theorem image_subset (hK : G.IsAttractor K) (e : ι) : G e '' K (G.tgt e) ⊆ K (G.src e) := by
  rw [← hK.iUnion_image_eq (G.src e)]
  exact subset_iUnion₂ (s := fun e' (_ : G.src e' = G.src e) ↦ G e' '' K (G.tgt e')) e rfl

/-- For an attractor `K`, the map of a path from `v` sends the set of its last vertex into `K v`. -/
theorem wordMap_image_subset (hK : G.IsAttractor K) {v : V} {σ : List ι}
    (hσ : G.IsPathFrom v σ) : G.toIFS.wordMap σ '' K (G.pathEnd v σ) ⊆ K v :=
  GraphIFS.wordMap_image_subset hK.image_subset hσ

/-- For an attractor `K`, every point of `K v` lies in the image of the set of the last vertex
under the map of some path from `v` of each given length. -/
theorem exists_mem_wordMap_image (hK : G.IsAttractor K) {v : V} {x : X} (hx : x ∈ K v) (k : ℕ) :
    ∃ σ : List ι, G.IsPathFrom v σ ∧ σ.length = k ∧
      x ∈ G.toIFS.wordMap σ '' K (G.pathEnd v σ) := by
  induction k generalizing v x with
  | zero =>
    refine ⟨[], G.isPathFrom_nil v, List.length_nil, ?_⟩
    rwa [IFS.wordMap_nil, image_id, pathEnd_nil]
  | succ k ih =>
    rw [← hK.iUnion_image_eq v, mem_iUnion₂] at hx
    obtain ⟨e, rfl, y, hy, rfl⟩ := hx
    obtain ⟨σ, hσ, hlen, hyσ⟩ := ih hy
    refine ⟨e :: σ, (G.isPathFrom_cons _ e σ).2 ⟨rfl, hσ⟩, by rw [List.length_cons, hlen], ?_⟩
    rw [IFS.wordMap_cons, image_comp, pathEnd_cons]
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

/-- A vertex that is the source of no edge has an empty union of images, so `G` has no
attractor. -/
theorem not_isAttractor_of_forall_src_ne {v : V} (hv : ∀ e, G.src e ≠ v) (K : V → Set X) :
    ¬ G.IsAttractor K := by
  intro hK
  obtain ⟨x, hx⟩ := hK.nonempty v
  rw [← hK.iUnion_image_eq v, mem_iUnion₂] at hx
  obtain ⟨e, he, -⟩ := hx
  exact hv e he

end GraphIFS

/-! ### Iterated function systems as graph-directed systems -/

namespace IFS

variable {ι X : Type*} [MetricSpace X] (F : IFS ι X)

/-- An iterated function system as the graph-directed system with the one vertex `()` and each
map a loop at it, with the same maps and ratios. -/
def toGraphIFS : GraphIFS Unit ι X where
  toIFS := F
  src _ := ()
  tgt _ := ()

/-- Forgetting the graph of `F.toGraphIFS` gives `F` back. -/
@[simp]
theorem toIFS_toGraphIFS : F.toGraphIFS.toIFS = F :=
  (rfl)

/-- Every list of indices is a path from the one vertex of `F.toGraphIFS`. -/
@[simp]
theorem isPathFrom_toGraphIFS (σ : List ι) : F.toGraphIFS.IsPathFrom () σ := by
  induction σ with
  | nil => exact F.toGraphIFS.isPathFrom_nil ()
  | cons i σ ih => exact (F.toGraphIFS.isPathFrom_cons () i σ).2 ⟨rfl, ih⟩

/-- A set `K` is an attractor of `F` exactly when the constant family `K` is an attractor of the
one-vertex system `F.toGraphIFS`. -/
@[simp]
theorem isAttractor_toGraphIFS_iff {K : Set X} :
    F.toGraphIFS.IsAttractor (fun _ ↦ K) ↔ F.IsAttractor K := by
  simp only [GraphIFS.isAttractor_iff, toIFS_toGraphIFS, iUnion_true, forall_const,
    isAttractor_iff]

/-- `F` is a similarity system exactly when the one-vertex system `F.toGraphIFS` is one. -/
@[simp]
theorem isSimilarity_toGraphIFS_iff : F.toGraphIFS.IsSimilarity ↔ F.IsSimilarity := by
  rw [GraphIFS.IsSimilarity, toIFS_toGraphIFS]

/-- A common fixed point `x` of the maps of `F`, for a nonempty family of maps, gives the
attractor `{x}` at the one vertex of `F.toGraphIFS`. -/
example [Nonempty ι] {x : X} (hx : ∀ i, F i x = x) : F.toGraphIFS.IsAttractor fun _ ↦ {x} :=
  F.isAttractor_toGraphIFS_iff.2 (isAttractor_singleton_iff.2 hx)

end IFS

end TauCeti
