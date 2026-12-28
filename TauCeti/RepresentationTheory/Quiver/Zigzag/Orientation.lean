/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import TauCeti.Combinatorics.Quiver.Reorient
public import TauCeti.Combinatorics.Quiver.UnderlyingGraph
public import TauCeti.Combinatorics.SimpleGraph.AdditiveFunction
public import TauCeti.Combinatorics.SimpleGraph.Maps
public import TauCeti.RepresentationTheory.Quiver.Zigzag.Basic
public import TauCeti.RepresentationTheory.Quiver.Acyclic.Basic
public import TauCeti.RepresentationTheory.Quiver.Symmetrify
import Mathlib.Combinatorics.Quiver.Cast
import Mathlib.Order.Extension.Linear

/-!
# Orienting a simple graph and recovering its doubled quiver

An orientation of a simple graph chooses exactly one dart over every edge. The chosen darts form a
quiver with one arrow over each edge, and symmetrifying that quiver recovers the doubled quiver of
the graph. This file constructs mutually inverse, reversal-preserving prefunctors which implement
that identification.

The definition keeps the choice of orientation separate from the doubled quiver. In particular,
the comparison does not impose an ordering on the graph's vertices: a linear order merely supplies
one convenient witness that every graph admits an orientation.

## Main definitions

* `TauCeti.DoubledQuiver.Orientation`: a choice of one dart from each reversed pair.
* `TauCeti.DoubledQuiver.Orientation.ofLinearOrder`: orient every edge from its smaller endpoint
  to its larger endpoint.
* `TauCeti.DoubledQuiver.Orientation.comap`: pull an orientation back along a graph homomorphism.
  It is functorial (`comap_id`, `comap_comp`).
* `TauCeti.DoubledQuiver.Orientation.sumDartEquiv`: every dart is a chosen dart or the reversal
  of one, so a sum over the darts splits into the chosen darts and their reversals
  (`TauCeti.DoubledQuiver.Orientation.sum_add_sum_symm`).
* `TauCeti.DoubledQuiver.Orientation.edgeEquiv`: the chosen darts correspond to the edges, so an
  orientation has as many darts as the graph has edges
  (`TauCeti.DoubledQuiver.Orientation.card_carrier`).
* `SimpleGraph.Coloring.sourceSink`: direct every edge toward the `true` endpoint of a
  two-colouring.
* `TauCeti.DoubledQuiver.OrientedQuiver`: the quiver of the chosen darts.
* `TauCeti.DoubledQuiver.Orientation.vertices_length_le_card_of_nodup`: a path without repeated
  vertices visits at most as many vertices as the graph has.
* `TauCeti.DoubledQuiver.OrientedQuiver.homEquiv`: its arrows over a pair of graph vertices are
  exactly the adjacency proofs whose dart the orientation selects.
* `TauCeti.DoubledQuiver.OrientedQuiver.underlyingGraphIso`: the graph underlying the oriented
  quiver is the graph itself.
* `TauCeti.DoubledQuiver.OrientedQuiver.map`: a graph homomorphism that sends chosen darts to
  chosen darts maps one oriented quiver to the other. It is functorial (`map_id`, `map_comp`) and
  commutes with `forget` (`map_comp_forget`).
* `TauCeti.DoubledQuiver.OrientedQuiver.card_hom_ofLinearOrder`,
  `TauCeti.DoubledQuiver.OrientedQuiver.lt_of_path_of_length_pos_ofLinearOrder`,
  `TauCeti.DoubledQuiver.OrientedQuiver.le_of_path_ofLinearOrder`, and
  `TauCeti.DoubledQuiver.OrientedQuiver.isAcyclic_ofLinearOrder`: arrow counts, path monotonicity,
  and acyclicity for the linear-order orientation.
* `TauCeti.DoubledQuiver.OrientedQuiver.isAcyclic_iff_exists_ofLinearOrder_eq`: the acyclic
  orientations are exactly those of the linear orders on the vertices.
* `TauCeti.DoubledQuiver.OrientedQuiver.card_symmetrify_hom`: symmetrifying an orientation
  recovers the adjacency counts of the graph.
* `TauCeti.DoubledQuiver.OrientedQuiver.sum_card_hom_add_card_hom_mul`: a vertex weight summed
  against the arrow counts of an orientation in both directions is its neighbour sum, via which a
  positive superadditive weight on the oriented quiver excludes isolated vertices
  (`TauCeti.DoubledQuiver.OrientedQuiver.exists_adj_of_pos_two_mul_le_sum`).
* `TauCeti.DoubledQuiver.symmetrifyMap`: the canonical prefunctor from the symmetrification of an
  oriented graph to its doubled quiver.
* `TauCeti.DoubledQuiver.unsymmetrifyMap`: its inverse prefunctor.
* `TauCeti.exists_forall_exists_nonempty_reorient_hom`: a neighbour choice without mutual choices
  gives a reorientation of any orientation with no sinks.

## References

The comparison uses Mathlib's universal property `Quiver.Symmetrify.lift`.
-/

public section

namespace TauCeti

open _root_.Quiver

universe u

namespace DoubledQuiver

variable {V : Type u} (G : SimpleGraph V)

/-- An orientation of a simple graph is a set of darts containing exactly one dart over each
edge. The displayed condition says that a reversed dart is chosen exactly when the original dart
is not chosen. -/
structure Orientation where
  /-- The set of darts belonging to the orientation. -/
  carrier : Set G.Dart
  symm_mem_iff_notMem : ∀ d, d.symm ∈ carrier ↔ d ∉ carrier

namespace Orientation

instance : SetLike (Orientation G) G.Dart where
  coe := Orientation.carrier
  coe_injective := by
    rintro ⟨s, hs⟩ ⟨t, ht⟩ h
    congr

variable {G} in
@[ext]
theorem ext {o₁ o₂ : Orientation G} (h : ∀ d, d ∈ o₁ ↔ d ∈ o₂) : o₁ = o₂ := by
  apply SetLike.ext
  exact h

attribute [simp] Orientation.symm_mem_iff_notMem

variable {G} in
/-- A reversed dart is not chosen exactly when the original dart is chosen. -/
@[simp]
theorem symm_notMem_iff_mem (o : Orientation G) (d : G.Dart) : d.symm ∉ o ↔ d ∈ o := by
  constructor
  · intro h
    by_contra hd
    exact h ((o.symm_mem_iff_notMem d).2 hd)
  · intro hd hs
    exact ((o.symm_mem_iff_notMem d).1 hs) hd

/-- The orientation induced by a linear order, with each edge directed from its smaller endpoint
to its larger endpoint. -/
def ofLinearOrder [LinearOrder V] : Orientation G where
  carrier := {d | d.fst < d.snd}
  symm_mem_iff_notMem d := by
    -- `Dart.symm` stores the swapped endpoint pair, which reduces the orientation law to
    -- asymmetry and totality of the chosen linear order.
    change d.snd < d.fst ↔ ¬d.fst < d.snd
    constructor
    · exact fun h h' => (asymm h h')
    · intro h
      exact lt_of_le_of_ne (le_of_not_gt h) d.snd_ne_fst

/-- A dart belongs to the linear-order orientation exactly when its source is smaller than its
target. -/
@[simp]
theorem mem_ofLinearOrder_iff [LinearOrder V] (d : G.Dart) :
    d ∈ ofLinearOrder G ↔ d.fst < d.snd :=
  Iff.rfl

variable {G} {W : Type*} {H : SimpleGraph W}

/-- The pullback of an orientation of `H` along a graph homomorphism `f : G →g H`: a dart of `G`
is chosen exactly when its image under `f` is chosen. -/
def comap (f : G →g H) (o : Orientation H) : Orientation G where
  carrier := {d | f.mapDart d ∈ o}
  symm_mem_iff_notMem d := by
    simp only [Set.mem_ofPred_eq, f.mapDart_symm]
    exact o.symm_mem_iff_notMem _

/-- A dart belongs to the pulled-back orientation exactly when its image belongs to the
orientation. -/
@[simp]
theorem mem_comap_iff (f : G →g H) (o : Orientation H) (d : G.Dart) :
    d ∈ o.comap f ↔ f.mapDart d ∈ o :=
  Iff.rfl

/-- Pulling an orientation back along the identity homomorphism gives the same orientation. -/
@[simp]
theorem comap_id (o : Orientation G) : o.comap SimpleGraph.Hom.id = o := by
  ext d
  rw [mem_comap_iff, SimpleGraph.Hom.mapDart_id]

/-- Pulling an orientation back along a composite homomorphism pulls it back along each factor in
turn. -/
@[simp]
theorem comap_comp {X : Type*} {I : SimpleGraph X} (g : H →g I) (f : G →g H)
    (o : Orientation I) : o.comap (g.comp f) = (o.comap g).comap f := by
  ext d
  rw [mem_comap_iff, mem_comap_iff, mem_comap_iff, SimpleGraph.Hom.mapDart_comp]

/-! ### Chosen darts, reversed darts and edges -/

variable (o : Orientation G)

/-- Every dart is either a chosen dart or the reversal of a chosen dart, and not both: the left
summand is sent to the chosen darts and the right summand to their reversals. -/
noncomputable def sumDartEquiv : o.carrier ⊕ o.carrier ≃ G.Dart where
  toFun := Sum.elim Subtype.val fun d => d.val.symm
  invFun d := by
    classical
    exact if h : d ∈ o then .inl ⟨d, h⟩ else .inr ⟨d.symm, (o.symm_mem_iff_notMem d).2 h⟩
  left_inv := by
    rintro (d | d)
    · simp
    · have hd : d.val.symm ∉ o := (o.symm_notMem_iff_mem d.val).2 d.property
      simp [hd]
  right_inv d := by
    by_cases h : d ∈ o <;> simp [h]

/-- A chosen dart in the left summand is sent to itself. -/
@[simp]
theorem sumDartEquiv_inl (d : o.carrier) : o.sumDartEquiv (.inl d) = d.val :=
  (rfl)

/-- A chosen dart in the right summand is sent to its reversal. -/
@[simp]
theorem sumDartEquiv_inr (d : o.carrier) : o.sumDartEquiv (.inr d) = d.val.symm :=
  (rfl)

/-- A sum over all darts is the sum over the chosen darts plus the sum over their reversals. -/
theorem sum_add_sum_symm [Fintype G.Dart] [Fintype o.carrier] {M : Type*} [AddCommMonoid M]
    (f : G.Dart → M) : ∑ d : o.carrier, f d.val + ∑ d : o.carrier, f d.val.symm = ∑ d, f d := by
  have h := Fintype.sum_equiv o.sumDartEquiv (fun s => f (o.sumDartEquiv s)) f fun _ => rfl
  simpa only [Fintype.sum_sum_type, sumDartEquiv_inl, sumDartEquiv_inr] using h

/-- Taking the underlying edge is a bijection from the chosen darts of an orientation onto the
edges of the graph. -/
noncomputable def edgeEquiv : o.carrier ≃ G.edgeSet :=
  Equiv.ofBijective (fun d => ⟨d.val.edge, d.val.edge_mem⟩) <| by
    refine ⟨fun d₁ d₂ h => ?_, fun e => ?_⟩
    · rcases (SimpleGraph.dart_edge_eq_iff d₁.val d₂.val).1 (congrArg Subtype.val h) with h | h
      · exact Subtype.ext h
      · exact absurd (h ▸ d₁.property) ((o.symm_notMem_iff_mem d₂.val).2 d₂.property)
    · obtain ⟨⟨x, y⟩, he⟩ := e
      have hxy : G.Adj x y := G.mem_edgeSet.1 he
      by_cases hd : (⟨(x, y), hxy⟩ : G.Dart) ∈ o
      · exact ⟨⟨_, hd⟩, rfl⟩
      · exact ⟨⟨_, (o.symm_mem_iff_notMem _).2 hd⟩, Subtype.ext Sym2.eq_swap⟩

/-- A chosen dart is sent to its underlying edge. -/
@[simp]
theorem coe_edgeEquiv_apply (d : o.carrier) : (o.edgeEquiv d : Sym2 V) = d.val.edge :=
  (rfl)

/-- Distinct chosen darts lie over distinct edges. -/
theorem edge_injective : Function.Injective fun d : o.carrier => d.val.edge := fun _ _ h =>
  o.edgeEquiv.injective (Subtype.ext (by rwa [coe_edgeEquiv_apply, coe_edgeEquiv_apply]))

/-- The chosen dart over an edge lies over that edge. -/
@[simp]
theorem edge_edgeEquiv_symm_apply (e : G.edgeSet) : (o.edgeEquiv.symm e).val.edge = e := by
  rw [← coe_edgeEquiv_apply, Equiv.apply_symm_apply]

/-- A sum over the chosen darts of a function of their edges is the sum over the edges. -/
theorem sum_edge [Fintype G.edgeSet] [Fintype o.carrier] {M : Type*}
    [AddCommMonoid M] (f : Sym2 V → M) :
    ∑ d : o.carrier, f d.val.edge = ∑ e ∈ G.edgeFinset, f e := by
  rw [← Finset.sum_coe_sort G.edgeFinset]
  exact Fintype.sum_equiv (o.edgeEquiv.trans (Equiv.subtypeEquivRight fun _ => by simp)) _ _
    fun _ => rfl

/-- An orientation chooses as many darts as the graph has edges. -/
theorem card_carrier [Fintype G.edgeSet] [Fintype o.carrier] :
    Fintype.card o.carrier = G.edgeFinset.card := by
  rw [Fintype.card_congr o.edgeEquiv, SimpleGraph.edgeFinset_card]

end Orientation

/-- The quiver obtained by retaining only the darts selected by an orientation. -/
@[expose]
def OrientedQuiver (_o : Orientation G) := V

namespace OrientedQuiver

variable (o : Orientation G)

/-- Include a graph vertex into the oriented quiver. -/
def vertex (v : V) : OrientedQuiver G o := v

/-- The graph vertices and the vertices of an oriented quiver are canonically equivalent. -/
def vertexEquiv : V ≃ OrientedQuiver G o where
  toFun := vertex G o
  invFun := fun v => v
  left_inv _ := rfl
  right_inv _ := rfl

@[simp]
theorem vertexEquiv_apply (v : V) : vertexEquiv G o v = vertex G o v :=
  (rfl)

@[simp]
theorem vertexEquiv_symm_vertex (v : V) :
    (vertexEquiv G o).symm (vertex G o v) = v := by
  rw [← vertexEquiv_apply]
  exact (vertexEquiv G o).symm_apply_apply v

instance : _root_.Quiver (OrientedQuiver G o) where
  Hom i j := {h : G.Adj ((vertexEquiv G o).symm i) ((vertexEquiv G o).symm j) //
    ⟨((vertexEquiv G o).symm i, (vertexEquiv G o).symm j), h⟩ ∈ o}

instance : Quiver.IsThin (OrientedQuiver G o) := fun _ _ =>
  ⟨fun e f => Subtype.ext (Subsingleton.elim e.val f.val)⟩

instance [Finite V] : Finite (OrientedQuiver G o) :=
  Finite.of_equiv V (vertexEquiv G o)

/-- The oriented quiver has finitely many vertices when the graph does. -/
noncomputable instance [Finite V] : Fintype (OrientedQuiver G o) :=
  Fintype.ofFinite _

instance (i j : OrientedQuiver G o) : Finite (i ⟶ j) :=
  Finite.of_subsingleton

/-- The arrows of an oriented simple graph form a finite type between any two vertices. -/
noncomputable instance (i j : OrientedQuiver G o) : Fintype (i ⟶ j) :=
  Fintype.ofFinite _

/-- The oriented-quiver arrow corresponding to a chosen dart. -/
def arrow {i j : V} (h : G.Adj i j) (ho : (⟨(i, j), h⟩ : G.Dart) ∈ o) :
    vertex G o i ⟶ vertex G o j :=
  ⟨by simpa only [vertexEquiv_symm_vertex] using h,
    by simpa only [vertexEquiv_symm_vertex] using ho⟩

/-- The arrows of the oriented quiver between two graph vertices are exactly the adjacency proofs
whose dart is selected by the orientation. This is the characteristic description of the quiver
structure, so consumers never need to unfold the `Quiver` instance. -/
def homEquiv (i j : V) :
    (vertex G o i ⟶ vertex G o j) ≃ {h : G.Adj i j // (⟨(i, j), h⟩ : G.Dart) ∈ o} where
  toFun e := ⟨e.val, e.property⟩
  invFun p := arrow G o p.val p.property
  left_inv _ := Subsingleton.elim _ _
  right_inv _ := Subtype.ext rfl

/-- The characteristic description of the oriented-quiver arrows reads off the adjacency proof
underlying the arrow of a selected dart. -/
@[simp]
theorem homEquiv_arrow {i j : V} (h : G.Adj i j) (ho : (⟨(i, j), h⟩ : G.Dart) ∈ o) :
    homEquiv G o i j (arrow G o h ho) = ⟨h, ho⟩ :=
  Subtype.ext rfl

/-- The characteristic description of the oriented-quiver arrows sends a selected dart back to its
arrow. -/
@[simp]
theorem homEquiv_symm_apply {i j : V} (h : G.Adj i j) (ho : (⟨(i, j), h⟩ : G.Dart) ∈ o) :
    (homEquiv G o i j).symm ⟨h, ho⟩ = arrow G o h ho :=
  Subsingleton.elim _ _

/-- Every arrow of the oriented quiver comes from a dart selected by the orientation. -/
theorem exists_eq_arrow {i j : V} (e : vertex G o i ⟶ vertex G o j) :
    ∃ (h : G.Adj i j) (ho : (⟨(i, j), h⟩ : G.Dart) ∈ o), e = arrow G o h ho :=
  ⟨(homEquiv G o i j e).val, (homEquiv G o i j e).property, Subsingleton.elim _ _⟩

/-- Two vertices are adjacent in the graph underlying an oriented quiver exactly when they are
adjacent in the graph: one of the two darts over each edge is chosen. -/
@[simp high]
theorem underlyingGraph_adj_vertex {i j : V} :
    (Quiver.underlyingGraph (OrientedQuiver G o)).Adj (vertex G o i) (vertex G o j) ↔
      G.Adj i j := by
  refine ⟨fun h ↦ ?_, fun h ↦ Quiver.underlyingGraph_adj.mpr ⟨?_, ?_⟩⟩
  · obtain ⟨-, e | e⟩ := Quiver.underlyingGraph_adj.mp h
    · exact (exists_eq_arrow G o e.some).1
    · exact (exists_eq_arrow G o e.some).1.symm
  · simpa [← vertexEquiv_apply] using h.ne
  · by_cases ho : (⟨(i, j), h⟩ : G.Dart) ∈ o
    · exact .inl ⟨arrow G o h ho⟩
    · exact .inr ⟨arrow G o h.symm ((o.symm_mem_iff_notMem _).2 ho)⟩

/-- The graph underlying the oriented quiver of an orientation of `G` is `G`. -/
def underlyingGraphIso : G ≃g Quiver.underlyingGraph (OrientedQuiver G o) where
  toEquiv := vertexEquiv G o
  map_rel_iff' := underlyingGraph_adj_vertex G o

@[simp]
theorem underlyingGraphIso_apply (i : V) : underlyingGraphIso G o i = vertex G o i :=
  (rfl)

@[simp]
theorem underlyingGraphIso_symm_vertex (i : V) : (underlyingGraphIso G o).symm (vertex G o i) = i :=
  vertexEquiv_symm_vertex G o i

/-- For the linear-order orientation, there is one arrow from `i` to `j` exactly when `i < j`
and the vertices are adjacent. -/
-- Keep `Nat.card` so this statement does not depend on a choice of finiteness enumeration.
theorem card_hom_ofLinearOrder [LinearOrder V] (i j : V) [Decidable (i < j ∧ G.Adj i j)] :
    Nat.card (vertex G (Orientation.ofLinearOrder G) i ⟶
        vertex G (Orientation.ofLinearOrder G) j) =
      if i < j ∧ G.Adj i j then 1 else 0 := by
  rw [Nat.card_congr (homEquiv G (Orientation.ofLinearOrder G) i j)]
  simp only [Orientation.mem_ofLinearOrder_iff]
  split_ifs with h
  · exact Nat.card_eq_one_iff_unique.2 ⟨⟨fun _ _ ↦ Subtype.ext rfl⟩, ⟨⟨h.2, h.1⟩⟩⟩
  · exact @Nat.card_of_isEmpty _ ⟨fun p ↦ h ⟨p.property, p.val⟩⟩

/-- Along an arrow of the linear-order orientation, the source is strictly smaller than the
target. -/
private theorem lt_of_hom_ofLinearOrder [LinearOrder V]
    {b c : OrientedQuiver G (Orientation.ofLinearOrder G)} (e : b ⟶ c) :
    (vertexEquiv G (Orientation.ofLinearOrder G)).symm b <
      (vertexEquiv G (Orientation.ofLinearOrder G)).symm c := by
  have he' := (homEquiv G (Orientation.ofLinearOrder G)
    ((vertexEquiv G (Orientation.ofLinearOrder G)).symm b)
    ((vertexEquiv G (Orientation.ofLinearOrder G)).symm c)
    (by simpa only [← vertexEquiv_apply, Equiv.apply_symm_apply] using e)).property
  simpa only [Orientation.mem_ofLinearOrder_iff] using he'

/-- Along any positive-length path in the linear-order orientation, the start vertex is strictly
smaller than the end vertex. -/
theorem lt_of_path_of_length_pos_ofLinearOrder [LinearOrder V]
    {a b : OrientedQuiver G (Orientation.ofLinearOrder G)}
    (p : _root_.Quiver.Path a b) (hp : 0 < p.length) :
    (vertexEquiv G (Orientation.ofLinearOrder G)).symm a <
      (vertexEquiv G (Orientation.ofLinearOrder G)).symm b :=
  OrderDual.toDual_lt_toDual.1 (p.lt_of_forall_hom_lt
    (f := fun a ↦ OrderDual.toDual ((vertexEquiv G (Orientation.ofLinearOrder G)).symm a))
    (fun _ _ e ↦ OrderDual.toDual_lt_toDual.2 (lt_of_hom_ofLinearOrder G e)) hp)

/-- Along any path in the linear-order orientation, the start vertex is at most the end vertex. -/
theorem le_of_path_ofLinearOrder [LinearOrder V]
    {a b : OrientedQuiver G (Orientation.ofLinearOrder G)}
    (p : _root_.Quiver.Path a b) :
    (vertexEquiv G (Orientation.ofLinearOrder G)).symm a ≤
      (vertexEquiv G (Orientation.ofLinearOrder G)).symm b := by
  rcases Nat.eq_zero_or_pos p.length with h0 | hpos
  · rw [Path.eq_of_length_zero p h0]
  · exact (lt_of_path_of_length_pos_ofLinearOrder G p hpos).le

/-- Orienting every edge of a graph from the smaller vertex to the larger makes an acyclic
quiver. -/
theorem isAcyclic_ofLinearOrder [LinearOrder V] :
    TauCeti.Quiver.IsAcyclic (OrientedQuiver G (Orientation.ofLinearOrder G)) :=
  TauCeti.Quiver.isAcyclic_of_forall_hom_lt
    (f := fun a ↦ OrderDual.toDual ((vertexEquiv G (Orientation.ofLinearOrder G)).symm a))
    fun _ _ e ↦ OrderDual.toDual_lt_toDual.2 (lt_of_hom_ofLinearOrder G e)

/-- **Linear extensions of an acyclic orientation.** An orientation of a graph, finite or infinite,
is acyclic exactly when it directs every edge from the smaller to the larger end for some linear
order on the vertices. -/
theorem isAcyclic_iff_exists_ofLinearOrder_eq :
    TauCeti.Quiver.IsAcyclic (OrientedQuiver G o) ↔
      ∃ _ : LinearOrder V, Orientation.ofLinearOrder G = o := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · -- Extend the reachability order of the oriented quiver to a linear order.
    let _ : PartialOrder V :=
      { le a b := Nonempty (Path (vertex G o a) (vertex G o b))
        le_refl _ := ⟨.nil⟩
        le_trans _ _ _ := fun ⟨p⟩ ⟨q⟩ ↦ ⟨p.comp q⟩
        le_antisymm _ _ := fun ⟨p⟩ ⟨q⟩ ↦ (vertexEquiv G o).injective (h.eq_of_paths p q) }
    -- By definition of this order, `a ≤ b` means that there is a path from `a` to `b`.
    have hle (d : G.Dart) (hd : d ∈ o) : d.fst ≤ d.snd := Nonempty.intro (arrow G o d.adj hd).toPath
    -- `LinearExtension V` is a type synonym of `V`, and `toLinearExtension` is the identity map.
    have hinj : Function.Injective (toLinearExtension (α := V)) := fun _ _ h ↦ h
    have hlt (d : G.Dart) (hd : d ∈ o) : toLinearExtension d.fst < toLinearExtension d.snd :=
      (toLinearExtension.monotone (hle d hd)).lt_of_ne (hinj.ne d.fst_ne_snd)
    -- The order lifted along `toLinearExtension` compares images, by definition.
    have hmem (d : G.Dart) :
        d ∈ @Orientation.ofLinearOrder V G (LinearOrder.lift' toLinearExtension hinj) ↔
          toLinearExtension d.fst < toLinearExtension d.snd :=
      @Orientation.mem_ofLinearOrder_iff V G (LinearOrder.lift' toLinearExtension hinj) d
    refine ⟨LinearOrder.lift' toLinearExtension hinj, Orientation.ext fun d ↦ (hmem d).trans ?_⟩
    refine ⟨fun hd ↦ by_contra fun hdo ↦ ?_, hlt d⟩
    exact lt_asymm hd (hlt d.symm ((o.symm_mem_iff_notMem d).2 hdo))
  · rintro ⟨_, rfl⟩
    exact isAcyclic_ofLinearOrder G

/-- An orientation has one arrow, in total across the two directions, over each edge. -/
theorem card_hom_add_card_hom [DecidableRel G.Adj] (i j : V) :
    Nat.card (vertex G o i ⟶ vertex G o j) +
        Nat.card (vertex G o j ⟶ vertex G o i) =
      if G.Adj i j then 1 else 0 := by
  rw [Nat.card_congr (homEquiv G o i j), Nat.card_congr (homEquiv G o j i)]
  split_ifs with h
  · by_cases ho : (⟨(i, j), h⟩ : G.Dart) ∈ o
    · have ho' : (⟨(j, i), h.symm⟩ : G.Dart) ∉ o := (o.symm_notMem_iff_mem _).2 ho
      have h1 : Nat.card {h' : G.Adj i j // (⟨(i, j), h'⟩ : G.Dart) ∈ o} = 1 :=
        Nat.card_eq_one_iff_unique.2 ⟨⟨fun _ _ => Subtype.ext rfl⟩, ⟨⟨h, ho⟩⟩⟩
      have h2 : Nat.card {h' : G.Adj j i // (⟨(j, i), h'⟩ : G.Dart) ∈ o} = 0 :=
        @Nat.card_of_isEmpty _ ⟨fun p => ho' p.property⟩
      rw [h1, h2]
    · have ho' : (⟨(j, i), h.symm⟩ : G.Dart) ∈ o := (o.symm_mem_iff_notMem _).2 ho
      have h1 : Nat.card {h' : G.Adj i j // (⟨(i, j), h'⟩ : G.Dart) ∈ o} = 0 :=
        @Nat.card_of_isEmpty _ ⟨fun p => ho p.property⟩
      have h2 : Nat.card {h' : G.Adj j i // (⟨(j, i), h'⟩ : G.Dart) ∈ o} = 1 :=
        Nat.card_eq_one_iff_unique.2 ⟨⟨fun _ _ => Subtype.ext rfl⟩, ⟨⟨h.symm, ho'⟩⟩⟩
      rw [h1, h2]
  · have h1 : Nat.card {h' : G.Adj i j // (⟨(i, j), h'⟩ : G.Dart) ∈ o} = 0 :=
      @Nat.card_of_isEmpty _ ⟨fun p => h p.val⟩
    have h2 : Nat.card {h' : G.Adj j i // (⟨(j, i), h'⟩ : G.Dart) ∈ o} = 0 :=
      @Nat.card_of_isEmpty _ ⟨fun p => h p.val.symm⟩
    rw [h1, h2]

/-- The symmetrification of an oriented graph has one arrow between two vertices exactly when they
are adjacent: the chosen arrow over the edge or its formal reverse. -/
theorem card_symmetrify_hom [DecidableRel G.Adj] (i j : V) :
    Fintype.card (Symmetrify.of.obj (vertex G o i) ⟶ Symmetrify.of.obj (vertex G o j)) =
      if G.Adj i j then 1 else 0 := by
  rw [TauCeti.card_symmetrify_hom, Fintype.card_eq_nat_card, Fintype.card_eq_nat_card,
    card_hom_add_card_hom G o i j]

/-- **A weight on a graph read on an orientation**: for every vertex `i`, the multigraph sum
`∑_j (#(i ⟶ j) + #(j ⟶ i)) δ_j` over the vertices of the oriented quiver is the neighbour sum
`∑_{j ∼ i} δ_j`, since an orientation has exactly one arrow over each edge. -/
theorem sum_card_hom_add_card_hom_mul [Fintype V] [DecidableRel G.Adj] {S : Type*}
    [NonAssocSemiring S] (δ : V → S) (i : V) :
    ∑ j : OrientedQuiver G o, ((Fintype.card (vertex G o i ⟶ j) +
        Fintype.card (j ⟶ vertex G o i) : ℕ) : S) * δ ((vertexEquiv G o).symm j) =
      ∑ j ∈ G.neighborFinset i, δ j := by
  have hc (j : V) :
      ((Fintype.card (vertex G o i ⟶ vertex G o j) + Fintype.card (vertex G o j ⟶ vertex G o i) :
        ℕ) : S) = if G.Adj i j then 1 else 0 := by
    rw [Fintype.card_eq_nat_card, Fintype.card_eq_nat_card, card_hom_add_card_hom G o i j]
    split_ifs <;> simp
  have hsum :
      ∑ j ∈ G.neighborFinset i, δ j = ∑ j : V, (if G.Adj i j then (1 : S) else 0) * δ j := by
    simp [SimpleGraph.neighborFinset_eq_filter, Finset.sum_filter, ite_mul]
  refine (hsum.trans (Fintype.sum_equiv (vertexEquiv G o) _ _ fun j => ?_)).symm
  simp only [vertexEquiv_apply, vertexEquiv_symm_vertex, hc j]

/-- **A positive superadditive weight on an oriented graph excludes isolated vertices.** Let `δ`
be a weight on the vertices of an orientation of a finite simple graph, valued in a
non-associative semiring whose addition is ordered, positive at every vertex, with
`2 δ_i ≤ ∑_j (#(i ⟶ j) + #(j ⟶ i)) δ_j` at every vertex of the oriented quiver. Then every vertex
of the graph has a neighbour. -/
theorem exists_adj_of_pos_two_mul_le_sum [Finite V]
    {S : Type*} [NonAssocSemiring S] [PartialOrder S] [IsOrderedAddMonoid S]
    (δ : OrientedQuiver G o → S) (hδ : ∀ i, 0 < δ i)
    (hδle : ∀ i, 2 * δ i ≤
      ∑ j, ((Fintype.card (i ⟶ j) + Fintype.card (j ⟶ i) : ℕ) : S) * δ j)
    (i : V) : ∃ j, G.Adj i j := by
  classical
  have : Fintype V := Fintype.ofFinite V
  -- The multigraph sum in the superadditivity condition is the neighbour sum.
  have hδle' : ∀ j : V, 2 * δ (vertex G o j) ≤ ∑ j' ∈ G.neighborFinset j, δ (vertex G o j') :=
    fun j => (hδle (vertex G o j)).trans
      (sum_card_hom_add_card_hom_mul G o (fun j => δ (vertex G o j)) j).le
  exact SimpleGraph.exists_adj_of_pos_two_mul_le_sum
    (fun j => δ (vertex G o j)) (fun j => hδ (vertex G o j)) hδle' i

/-- Forgetting the choice of orientation includes the oriented quiver into the doubled quiver. -/
def forget : OrientedQuiver G o ⥤q DoubledQuiver G where
  obj i := DoubledQuiver.vertexEquiv G ((vertexEquiv G o).symm i)
  map e := Quiver.homOfEq (DoubledQuiver.arrow G e.val)
    (DoubledQuiver.vertexEquiv_apply G _).symm
    (DoubledQuiver.vertexEquiv_apply G _).symm

private theorem forget_obj_eq (i : OrientedQuiver G o) :
    (forget G o).obj i = DoubledQuiver.vertexEquiv G ((vertexEquiv G o).symm i) :=
  (rfl)

@[simp]
theorem forget_obj (i : V) :
    (forget G o).obj (vertex G o i) = DoubledQuiver.vertex G i := by
  simp only [forget_obj_eq, vertexEquiv_symm_vertex, DoubledQuiver.vertexEquiv_apply]

@[simp]
theorem forget_arrow {i j : V} (h : G.Adj i j) (ho : (⟨(i, j), h⟩ : G.Dart) ∈ o) :
    (forget G o).map (arrow G o h ho) =
      Quiver.homOfEq (DoubledQuiver.arrow G h)
        (forget_obj G o i).symm (forget_obj G o j).symm := by
  apply Subsingleton.elim

section map

variable {G} {W : Type*} {H : SimpleGraph W} (f : G →g H) {o₁ : Orientation G}
  {o₂ : Orientation H}

/-- A graph homomorphism `f : G →g H` that sends each dart chosen by `o₁` to a dart chosen by
`o₂` maps the oriented quiver of `o₁` to the oriented quiver of `o₂`, sending each vertex `v` to
`f v`. For example, `f` maps the quiver of `o₂.comap f` to the quiver of `o₂`. -/
def map (h : ∀ d ∈ o₁, f.mapDart d ∈ o₂) : OrientedQuiver G o₁ ⥤q OrientedQuiver H o₂ where
  obj i := vertex H o₂ (f ((vertexEquiv G o₁).symm i))
  map e := arrow H o₂ (f.map_adj e.val)
    (by simpa only [SimpleGraph.Hom.mapDart_apply, Prod.map_apply] using h _ e.property)

/-- The prefunctor `OrientedQuiver.map f h` acts on vertices by `f`. -/
@[simp]
theorem map_obj (h : ∀ d ∈ o₁, f.mapDart d ∈ o₂) (i : OrientedQuiver G o₁) :
    (map f h).obj i = vertex H o₂ (f ((vertexEquiv G o₁).symm i)) :=
  (rfl)

/-- The prefunctor `OrientedQuiver.map f h` sends the arrow of a chosen dart from `i` to `j` to the
arrow from `f i` to `f j`. -/
@[simp]
theorem map_arrow (h : ∀ d ∈ o₁, f.mapDart d ∈ o₂) {i j : V} (hij : G.Adj i j)
    (ho : (⟨(i, j), hij⟩ : G.Dart) ∈ o₁) :
    (map f h).map (arrow G o₁ hij ho) =
      Quiver.homOfEq (arrow H o₂ (f.map_adj hij)
          (by simpa only [SimpleGraph.Hom.mapDart_apply, Prod.map_apply] using h _ ho))
        (by rw [map_obj, vertexEquiv_symm_vertex]) (by rw [map_obj, vertexEquiv_symm_vertex]) := by
  apply Subsingleton.elim

/-- The identity homomorphism maps an oriented quiver to itself by the identity prefunctor. -/
@[simp]
theorem map_id (o : Orientation G) :
    map SimpleGraph.Hom.id (fun d hd ↦ by rwa [SimpleGraph.Hom.mapDart_id]) =
      Prefunctor.id (OrientedQuiver G o) := by
  refine Prefunctor.ext (fun i ↦ ?_) fun _ _ _ ↦ Subsingleton.elim _ _
  obtain ⟨v, rfl⟩ := (vertexEquiv G o).surjective i
  simp

/-- A composite homomorphism maps oriented quivers by the composite of the two prefunctors. -/
theorem map_comp {X : Type*} {I : SimpleGraph X} (g : H →g I) {o₃ : Orientation I}
    (hf : ∀ d ∈ o₁, f.mapDart d ∈ o₂) (hg : ∀ d ∈ o₂, g.mapDart d ∈ o₃) :
    map (g.comp f) (fun d hd ↦ by rw [SimpleGraph.Hom.mapDart_comp]; exact hg _ (hf d hd)) =
      map f hf ⋙q map g hg := by
  refine Prefunctor.ext (fun i ↦ ?_) fun _ _ _ ↦ Subsingleton.elim _ _
  obtain ⟨v, rfl⟩ := (vertexEquiv G o₁).surjective i
  simp

/-- Forgetting the orientations turns `OrientedQuiver.map f h` into the doubled-quiver map of
`f`. -/
theorem map_comp_forget (h : ∀ d ∈ o₁, f.mapDart d ∈ o₂) :
    map f h ⋙q forget H o₂ = forget G o₁ ⋙q DoubledQuiver.map f := by
  refine Prefunctor.ext (fun i ↦ ?_) fun _ _ _ ↦ Subsingleton.elim _ _
  obtain ⟨v, rfl⟩ := (vertexEquiv G o₁).surjective i
  simp

end map

end OrientedQuiver

variable (o : Orientation G)

/-- Symmetrifying an oriented graph and forgetting the orientation maps to the doubled quiver. -/
def symmetrifyMap : Symmetrify (OrientedQuiver G o) ⥤q DoubledQuiver G :=
  Symmetrify.lift (OrientedQuiver.forget G o)

@[simp]
theorem symmetrifyMap_obj (i : V) :
    (symmetrifyMap G o).obj (OrientedQuiver.vertex G o i) = DoubledQuiver.vertex G i := by
  exact OrientedQuiver.forget_obj G o i

/-- The comparison sends the positive copy of an oriented arrow to the doubled-quiver arrow of
the selected dart. -/
@[simp]
theorem symmetrifyMap_toPos {i j : V} (h : G.Adj i j)
    (ho : (⟨(i, j), h⟩ : G.Dart) ∈ o) :
    (symmetrifyMap G o).map (Sum.inl (OrientedQuiver.arrow G o h ho)) =
      Quiver.homOfEq (DoubledQuiver.arrow G h)
        (symmetrifyMap_obj G o i).symm (symmetrifyMap_obj G o j).symm := by
  apply Subsingleton.elim

/-- The comparison sends the negative copy of an oriented arrow to the doubled-quiver arrow of
the reversed dart. -/
@[simp]
theorem symmetrifyMap_toNeg {i j : V} (h : G.Adj i j)
    (ho : (⟨(i, j), h⟩ : G.Dart) ∈ o) :
    (symmetrifyMap G o).map (Sum.inr (OrientedQuiver.arrow G o h ho)) =
      Quiver.homOfEq (DoubledQuiver.arrow G h.symm)
        (symmetrifyMap_obj G o j).symm (symmetrifyMap_obj G o i).symm := by
  apply Subsingleton.elim

/-- The comparison from a symmetrified orientation to the doubled quiver preserves reversal. -/
instance symmetrifyMapMapReverse : Prefunctor.MapReverse (symmetrifyMap G o) where
  map_reverse' e := Symmetrify.lift_reverse _ e

/-- The inverse comparison sends a doubled arrow to the positive copy when its dart was chosen,
and to the negative copy of the oppositely oriented arrow otherwise. -/
noncomputable def unsymmetrifyMap : DoubledQuiver G ⥤q Symmetrify (OrientedQuiver G o) where
  obj i := OrientedQuiver.vertexEquiv G o ((DoubledQuiver.vertexEquiv G).symm i)
  map {i j} e := by
    let d : G.Dart :=
      ⟨((DoubledQuiver.vertexEquiv G).symm i, (DoubledQuiver.vertexEquiv G).symm j), e.down⟩
    by_cases hd : d ∈ o
    · exact Quiver.homOfEq (Sum.inl (OrientedQuiver.arrow G o d.adj hd))
        (OrientedQuiver.vertexEquiv_apply G o _).symm
        (OrientedQuiver.vertexEquiv_apply G o _).symm
    · exact Quiver.homOfEq (Sum.inr (OrientedQuiver.arrow G o d.adj.symm
          ((o.symm_mem_iff_notMem d).2 hd)))
        (OrientedQuiver.vertexEquiv_apply G o _).symm
        (OrientedQuiver.vertexEquiv_apply G o _).symm

private theorem unsymmetrifyMap_obj_eq (i : DoubledQuiver G) :
    (unsymmetrifyMap G o).obj i =
      OrientedQuiver.vertexEquiv G o ((DoubledQuiver.vertexEquiv G).symm i) :=
  (rfl)

@[simp]
theorem unsymmetrifyMap_obj (i : V) :
    (unsymmetrifyMap G o).obj (DoubledQuiver.vertex G i) =
      OrientedQuiver.vertex G o i := by
  simp only [unsymmetrifyMap_obj_eq, DoubledQuiver.vertexEquiv_symm_vertex,
    OrientedQuiver.vertexEquiv_apply]
  rfl

/-- The symmetrification of an oriented simple graph is thin, as it has exactly one arrow in each
direction over every graph edge. -/
instance instIsThinSymmetrifyOrientedQuiver :
    Quiver.IsThin (Symmetrify (OrientedQuiver G o)) := fun i j => by
  constructor
  intro e f
  cases e with
  | inl e =>
      cases f with
      | inl f => exact congrArg Sum.inl (Subtype.ext (Subsingleton.elim e.val f.val))
      | inr f =>
          exfalso
          exact ((o.symm_mem_iff_notMem
            ⟨((OrientedQuiver.vertexEquiv G o).symm i,
              (OrientedQuiver.vertexEquiv G o).symm j), e.val⟩).1 f.property) e.property
  | inr e =>
      cases f with
      | inl f =>
          exfalso
          exact ((o.symm_mem_iff_notMem
            ⟨((OrientedQuiver.vertexEquiv G o).symm i,
              (OrientedQuiver.vertexEquiv G o).symm j), f.val⟩).1 e.property) f.property
      | inr f => exact congrArg Sum.inr (Subtype.ext (Subsingleton.elim e.val f.val))

/-- On a chosen dart, the inverse comparison returns the positive copy of the corresponding
oriented-quiver arrow. -/
@[simp]
theorem unsymmetrifyMap_arrow_of_mem {i j : V} (h : G.Adj i j)
    (ho : (⟨(i, j), h⟩ : G.Dart) ∈ o) :
    (unsymmetrifyMap G o).map (DoubledQuiver.arrow G h) =
      Quiver.homOfEq (Sum.inl (OrientedQuiver.arrow G o h ho))
        (unsymmetrifyMap_obj G o i).symm (unsymmetrifyMap_obj G o j).symm := by
  apply Subsingleton.elim

/-- On a dart not selected by the orientation, the inverse comparison returns the negative copy
of the oppositely oriented arrow. -/
@[simp]
theorem unsymmetrifyMap_arrow_of_not_mem {i j : V} (h : G.Adj i j)
    (ho : (⟨(i, j), h⟩ : G.Dart) ∉ o) :
    (unsymmetrifyMap G o).map (DoubledQuiver.arrow G h) =
      Quiver.homOfEq
        (Sum.inr (OrientedQuiver.arrow G o h.symm
          ((o.symm_mem_iff_notMem ⟨(i, j), h⟩).2 ho)))
        (unsymmetrifyMap_obj G o i).symm (unsymmetrifyMap_obj G o j).symm := by
  apply Subsingleton.elim

/-- Forgetting after restoring an orientation is the identity doubled-quiver prefunctor. -/
@[simp]
theorem unsymmetrifyMap_comp_symmetrifyMap :
    unsymmetrifyMap G o ⋙q symmetrifyMap G o = Prefunctor.id (DoubledQuiver G) := by
  refine Prefunctor.ext (fun i => ?_) ?_
  · simp only [Prefunctor.comp_obj, unsymmetrifyMap, symmetrifyMap, Symmetrify.lift,
      OrientedQuiver.forget, Prefunctor.id_obj, Equiv.symm_apply_apply,
      Equiv.apply_symm_apply]
  intro i j e
  apply Subsingleton.elim

/-- Restoring the orientation after forgetting it is the identity on the symmetrified oriented
quiver. -/
@[simp]
theorem symmetrifyMap_comp_unsymmetrifyMap :
    symmetrifyMap G o ⋙q unsymmetrifyMap G o =
      Prefunctor.id (Symmetrify (OrientedQuiver G o)) := by
  refine Prefunctor.ext (fun i => ?_) ?_
  · simp only [Prefunctor.comp_obj, unsymmetrifyMap, symmetrifyMap, Symmetrify.lift,
      OrientedQuiver.forget, Prefunctor.id_obj, Equiv.symm_apply_apply]
    exact (OrientedQuiver.vertexEquiv G o).apply_symm_apply i
  intro i j e
  apply Subsingleton.elim

/-- The inverse comparison also preserves arrow reversal. -/
instance unsymmetrifyMapMapReverse : Prefunctor.MapReverse (unsymmetrifyMap G o) where
  map_reverse' _ := Subsingleton.elim _ _

/-- The comparison from a doubled graph to a symmetrified orientation is a quiver covering. In
fact it is an isomorphism of quivers, but the covering interface is the part needed to transport
sums over the arrows incident to a vertex. -/
theorem unsymmetrifyMap_isCovering : (unsymmetrifyMap G o).IsCovering := by
  apply Prefunctor.isCovering_of_bijective_star
  intro i
  let φ := unsymmetrifyMap G o
  let ψ := symmetrifyMap G o
  have hφψ : φ ⋙q ψ = Prefunctor.id (DoubledQuiver G) :=
    unsymmetrifyMap_comp_symmetrifyMap G o
  have hψφ : ψ ⋙q φ = Prefunctor.id (Symmetrify (OrientedQuiver G o)) :=
    symmetrifyMap_comp_unsymmetrifyMap G o
  have hφ_inj : Function.Injective (φ.star i) := by
    intro x y hxy
    have h := congrArg (ψ.star (φ.obj i)) hxy
    -- `Prefunctor.star_comp` is definitional, but Lean does not otherwise recognize this
    -- application of the two successive star maps as the star map of the composite prefunctor.
    change (φ ⋙q ψ).star i x = (φ ⋙q ψ).star i y at h
    rw [hφψ] at h
    exact h
  refine ⟨hφ_inj, ?_⟩
  intro y
  have hobj : ψ.obj (φ.obj i) = i := congrArg (fun F => F.obj i) hφψ
  let z : Quiver.Star i :=
    ⟨ψ.obj y.1, Quiver.homOfEq (ψ.map y.2) hobj rfl⟩
  refine ⟨z, ?_⟩
  let htarget := congrArg (fun F => F.obj y.1) hψφ
  apply Sigma.ext htarget
  exact (Quiver.Hom.cast_heq rfl htarget _).symm.trans
    (heq_of_eq (Subsingleton.elim _ _))

/-- The canonical comparison from a symmetrified orientation to the doubled graph is also a quiver
covering. -/
theorem symmetrifyMap_isCovering : (symmetrifyMap G o).IsCovering := by
  let φ := unsymmetrifyMap G o
  let ψ := symmetrifyMap G o
  have hφ : φ.IsCovering := unsymmetrifyMap_isCovering G o
  have hcomp : (φ ⋙q ψ).IsCovering := by
    rw [unsymmetrifyMap_comp_symmetrifyMap G o]
    exact ⟨fun _ => Function.bijective_id, fun _ => Function.bijective_id⟩
  exact Prefunctor.IsCovering.of_comp_left (φ := φ) (ψ := ψ) hφ hcomp
    (φ.obj_bijective_of_comp_eq_id ψ (unsymmetrifyMap_comp_symmetrifyMap G o)
      (symmetrifyMap_comp_unsymmetrifyMap G o)).2

end DoubledQuiver

open DoubledQuiver

variable {V : Type u} {G : SimpleGraph V}

namespace DoubledQuiver.Orientation

/-- A directed path without repeated vertices visits at most `Fintype.card V` vertices. -/
theorem vertices_length_le_card_of_nodup [Fintype V] (o : Orientation G) {a b : OrientedQuiver G o}
    {p : Quiver.Path a b} (hp : p.vertices.Nodup) : p.vertices.length ≤ Fintype.card V :=
  hp.length_le_card.trans_eq (Fintype.card_congr (OrientedQuiver.vertexEquiv G o).symm)

end DoubledQuiver.Orientation

/-- If `f` chooses a neighbour at every vertex of `G` with no two vertices choosing each other, then
some reorientation of any orientation of `G` has no sinks: turning around the arrows `j ⟶ i` with
`f i = j` leaves every vertex `u` with the outgoing arrow `u ⟶ f u`. -/
theorem exists_forall_exists_nonempty_reorient_hom (o : Orientation G) {f : V → V}
    (hf : ∀ u, G.Adj u (f u) ∧ f (f u) ≠ u) :
    ∃ σ : ∀ ⦃i j : OrientedQuiver G o⦄, (i ⟶ j) → Bool,
      ∀ u, ∃ w, Nonempty (reorientVertex σ u ⟶ reorientVertex σ w) := by
  classical
  let φ := (OrientedQuiver.vertexEquiv G o).symm
  refine ⟨fun i j _ => decide (f (φ j) = φ i), fun u => ?_⟩
  obtain ⟨u, rfl⟩ := (OrientedQuiver.vertexEquiv G o).surjective u
  obtain ⟨hadj, hne⟩ := hf u
  refine ⟨OrientedQuiver.vertex G o (f u), ?_⟩
  rw [OrientedQuiver.vertexEquiv_apply]
  by_cases ho : (⟨(u, f u), hadj⟩ : G.Dart) ∈ o
  · -- The edge is oriented `u ⟶ f u`, and `f (f u) ≠ u` keeps it.
    refine ⟨reorientKeep _ (OrientedQuiver.arrow G o hadj ho) ?_⟩
    simpa only [φ, OrientedQuiver.vertexEquiv_symm_vertex, decide_eq_true_eq] using hne
  · -- The edge is oriented `f u ⟶ u`, and is turned around.
    have ho' : (⟨(f u, u), hadj.symm⟩ : G.Dart) ∈ o := (o.symm_mem_iff_notMem _).2 ho
    refine ⟨reorientFlip _ (OrientedQuiver.arrow G o hadj.symm ho') ?_⟩
    simp only [φ, OrientedQuiver.vertexEquiv_symm_vertex, decide_true]

end TauCeti

namespace SimpleGraph.Coloring

open TauCeti.DoubledQuiver

variable {V : Type*} {G : SimpleGraph V}

/-- The **source--sink orientation** supplied by a two-colouring: an edge is directed toward its
endpoint of colour `true`. -/
def sourceSink (C : G.Coloring Bool) : Orientation G where
  carrier := {d | C d.snd = true}
  symm_mem_iff_notMem d := by
    -- Unfolding membership exposes the two endpoint colours, which `C.valid` says are unequal.
    change C d.fst = true ↔ C d.snd ≠ true
    have h := C.valid d.adj
    cases hi : C d.fst <;> cases hj : C d.snd <;> simp_all

/-- A dart belongs to the source--sink orientation exactly when its target has colour `true`. -/
@[simp]
theorem mem_sourceSink_iff (C : G.Coloring Bool) (d : G.Dart) :
    d ∈ C.sourceSink ↔ C d.snd = true :=
  Iff.rfl

end SimpleGraph.Coloring
