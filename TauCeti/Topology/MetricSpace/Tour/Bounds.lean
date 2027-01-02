/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Hamiltonian
public import Mathlib.Combinatorics.SimpleGraph.Matching
public import Mathlib.Data.Set.Card
public import TauCeti.Combinatorics.SimpleGraph.MinSpanningForest.Basic
public import TauCeti.Topology.MetricSpace.Tour.Length
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Topology.MetricSpace.Basic

/-!
# Metric tour lower bounds: spanning trees and matchings

Given a pseudometric space `V`, every unordered pair `e : Sym2 V` has an edge length
`Sym2.edgeLength e` equal to the distance between its endpoints, and every simple graph `H` on `V`
has a total edge length `SimpleGraph.graphLength H := totalWeight Sym2.edgeLength H`, equal to
`∑ᶠ e ∈ H.edgeSet, e.edgeLength`.

This file connects `List.tourLength` to graph and walk lengths, constructs the Hamiltonian cycle of
a tour on at least three vertices, and proves the two classical lower bounds on closed routes in a
pseudometric space:

1. **Spanning tree lower bound** (`SimpleGraph.exists_isTree_graphLength_le_tourLength`): every
   closed route visiting all points of a nonempty pseudometric space is at least as long as some
   spanning tree.
2. **Perfect matching lower bound**
   (`SimpleGraph.exists_isMatching_two_mul_graphLength_le_tourLength`): for any set `U` of even
   cardinality, every closed route visiting every point of `U` is at least twice as long as some
   matching of the complete graph with vertex set `U`.

## Main definitions

* `Sym2.edgeLength e`: the distance between the two endpoints of `e : Sym2 V`.
* `SimpleGraph.graphLength H`: the sum `∑ᶠ e ∈ H.edgeSet, e.edgeLength` over the edges of `H`,
  defined as `SimpleGraph.totalWeight Sym2.edgeLength H`.

## Main statements

* `SimpleGraph.Walk.tourLength_support`, `SimpleGraph.Walk.tourLength_support_closed`,
  `SimpleGraph.Walk.tourLength_support_tail`: relate `List.tourLength` of a walk's support (and its
  tail for a closed walk) to the sum of `Sym2.edgeLength` over `p.edges`.
* `SimpleGraph.Walk.IsTrail.graphLength_toSubgraph_spanningCoe`,
  `SimpleGraph.Walk.graphLength_toSubgraph_spanningCoe_le`,
  `SimpleGraph.Walk.graphLength_toSubgraph_spanningCoe_le_tourLength_support`: relate the graph
  length of `p.toSubgraph.spanningCoe` to `(p.edges.map Sym2.edgeLength).sum` and
  `p.support.tourLength`.
* `SimpleGraph.exists_isHamiltonianCycle_of_tour`: a nodup list of length at least `3` visiting
  every point yields a Hamiltonian cycle of the complete graph whose edge lengths sum to its tour
  length.
* `SimpleGraph.exists_isTree_graphLength_le_tourLength`: every list visiting every point of a
  nonempty pseudometric space has tour length at least `T.graphLength` for some spanning tree `T`.
* `SimpleGraph.exists_isMatching_two_mul_graphLength_le_tourLength`: for any set `U` of even
  cardinality, every list visiting all points of `U` has tour length at least
  `2 * M.spanningCoe.graphLength` for some matching `M` of `⊤` with `M.verts = U`.
* `SimpleGraph.graphLength_le_tourLength_of_forall_isTree_le` and
  `SimpleGraph.Subgraph.IsMatching.two_mul_graphLength_le_tourLength_of_forall_le`: the
  corresponding inequalities for minimum-length spanning trees and matchings.

## References

* David P. Williamson and David B. Shmoys, *The Design of Approximation Algorithms*, Cambridge
  University Press, 2011 (electronic web edition), Lemma 2.10 (p. 44) and proof of Theorem 2.13
  (pp. 46-47).
-/

public section

namespace Sym2

variable {V : Type*} [PseudoMetricSpace V]

/-- The distance between the two endpoints of an unordered pair of points. -/
noncomputable def edgeLength (e : Sym2 V) : ℝ :=
  Sym2.lift ⟨dist, dist_comm⟩ e

/-- The edge length of `s(a, b)` is `dist a b`. -/
@[simp]
theorem edgeLength_mk (a b : V) : s(a, b).edgeLength = dist a b := by
  rfl

/-- Every edge length is nonnegative. -/
theorem edgeLength_nonneg (e : Sym2 V) : 0 ≤ e.edgeLength :=
  e.ind fun _ _ ↦ dist_nonneg

/-- A diagonal unordered pair has edge length `0`. -/
theorem IsDiag.edgeLength_eq_zero {e : Sym2 V} (he : e.IsDiag) : e.edgeLength = 0 := by
  induction e using Sym2.ind with | _ a b =>
  rw [Sym2.mk_isDiag_iff] at he
  subst he
  exact dist_self a

end Sym2

namespace SimpleGraph

section PseudoMetricSpace

variable {V : Type*} [PseudoMetricSpace V]

/-! ### Graph length -/

/-- The total length of the edges of a simple graph on a pseudometric space. -/
noncomputable def graphLength (H : SimpleGraph V) : ℝ :=
  totalWeight Sym2.edgeLength H

/-- `SimpleGraph.graphLength` is `SimpleGraph.totalWeight` with edge weight `Sym2.edgeLength`. -/
theorem graphLength_eq_totalWeight (H : SimpleGraph V) :
    H.graphLength = totalWeight Sym2.edgeLength H := by
  rfl

/-- The defining formula of `SimpleGraph.graphLength`. -/
theorem graphLength_def (H : SimpleGraph V) :
    H.graphLength = ∑ᶠ e ∈ H.edgeSet, e.edgeLength := by
  rw [graphLength_eq_totalWeight, totalWeight_def]

/-- The empty graph has graph length `0`. -/
@[simp]
theorem graphLength_bot : (⊥ : SimpleGraph V).graphLength = 0 :=
  totalWeight_bot Sym2.edgeLength

/-- If `s` is a finset equal to `H.edgeSet`, then `H.graphLength` is the sum over `s`. -/
theorem graphLength_eq_sum (H : SimpleGraph V) {s : Finset (Sym2 V)}
    (hs : (s : Set (Sym2 V)) = H.edgeSet) :
    H.graphLength = ∑ e ∈ s, e.edgeLength := by
  rw [graphLength_def, ← hs]
  simp only [Finset.mem_coe, finsum_mem_finset_eq_sum]

/-- When a graph has finitely many edges, its graph length is the finite sum over `edgeFinset`. -/
theorem graphLength_eq_sum_edgeFinset (H : SimpleGraph V) [Fintype H.edgeSet] :
    H.graphLength = ∑ e ∈ H.edgeFinset, e.edgeLength :=
  totalWeight_eq_sum_edgeFinset Sym2.edgeLength H

/-- Every simple graph has nonnegative graph length. -/
theorem graphLength_nonneg (H : SimpleGraph V) : 0 ≤ H.graphLength := by
  rw [graphLength_def]
  exact finsum_nonneg fun e ↦ finsum_nonneg fun _ ↦ e.edgeLength_nonneg

/-- Adding edges to a graph with finitely many edges does not decrease its graph length. -/
theorem graphLength_mono {H₁ H₂ : SimpleGraph V} (hle : H₁ ≤ H₂) (hfin : H₂.edgeSet.Finite) :
    H₁.graphLength ≤ H₂.graphLength := by
  have hfin₁ : H₁.edgeSet.Finite := hfin.subset (edgeSet_mono hle)
  rw [graphLength_eq_sum H₁ hfin₁.coe_toFinset, graphLength_eq_sum H₂ hfin.coe_toFinset]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun e _ _ ↦ e.edgeLength_nonneg
  intro e he
  exact hfin.mem_toFinset.mpr (edgeSet_mono hle (hfin₁.mem_toFinset.mp he))

/-- The graph length of a disjoint union of two finite-edge graphs is the sum of their lengths. -/
theorem graphLength_sup_of_disjoint {H₁ H₂ : SimpleGraph V}
    (hfin₁ : H₁.edgeSet.Finite) (hfin₂ : H₂.edgeSet.Finite)
    (hdisj : Disjoint H₁.edgeSet H₂.edgeSet) :
    (H₁ ⊔ H₂).graphLength = H₁.graphLength + H₂.graphLength := by
  rw [graphLength_def, graphLength_def, graphLength_def, edgeSet_sup,
    finsum_mem_union hdisj hfin₁ hfin₂]

/-- The graph generated by a single pair `{s(a, b)}` has graph length `Dist.dist a b`. -/
@[simp]
theorem graphLength_fromEdgeSet_singleton (a b : V) :
    (SimpleGraph.fromEdgeSet {s(a, b)}).graphLength = Dist.dist a b := by
  by_cases hab : a = b
  · subst hab
    have hdiag : ({s(a, a)} : Set (Sym2 V)) \ Sym2.diagSet = ∅ :=
      Set.sdiff_eq_empty.mpr (Set.singleton_subset_iff.mpr (Sym2.mem_diagSet.mpr rfl))
    rw [graphLength_def, edgeSet_fromEdgeSet, hdiag]
    simp
  · rw [graphLength_def, edgeSet_fromEdgeSet]
    have hdiag : ({s(a, b)} : Set (Sym2 V)) \ Sym2.diagSet = {s(a, b)} := by
      simp [Sym2.mem_diagSet, hab]
    rw [hdiag, finsum_mem_singleton, Sym2.edgeLength_mk]

/-- The single-edge graph `SimpleGraph.edge a b` has graph length `Dist.dist a b`. -/
@[simp]
theorem graphLength_edge (a b : V) : (SimpleGraph.edge a b).graphLength = Dist.dist a b :=
  graphLength_fromEdgeSet_singleton a b

/-! ### Walk length identities -/

/-- Auxiliary open-walk length formula with an arbitrary closing endpoint `x`. -/
private theorem Walk.sum_zipWith_dist_support_tail_append {G : SimpleGraph V} {u v : V}
    (p : G.Walk u v) (x : V) :
    (p.support.zipWith Dist.dist (p.support.tail ++ [x])).sum =
      (p.edges.map Sym2.edgeLength).sum + Dist.dist v x := by
  induction p with
  | nil => simp
  | @cons u w v _ q ih =>
    rw [Walk.support_cons, List.tail_cons]
    nth_rw 2 [← q.cons_tail_support]
    simp only [List.cons_append, List.zipWith_cons_cons, List.sum_cons, ih,
      Walk.edges_cons, List.map_cons, Sym2.edgeLength_mk, add_assoc]

/-- The tour length of the support of a walk `p` from `u` to `v` is the sum of the edge lengths
along `p` plus the closing distance `Dist.dist v u`. -/
theorem Walk.tourLength_support {G : SimpleGraph V} {u v : V} (p : G.Walk u v) :
    p.support.tourLength = (p.edges.map Sym2.edgeLength).sum + Dist.dist v u := by
  conv_lhs => rw [← p.cons_tail_support]
  rw [List.tourLength_cons, p.cons_tail_support, p.sum_zipWith_dist_support_tail_append u]

/-- For a closed walk `p`, the tour length of `p.support` equals the sum of `Sym2.edgeLength` over
`p.edges`. -/
theorem Walk.tourLength_support_closed {G : SimpleGraph V} {u : V} (p : G.Walk u u) :
    p.support.tourLength = (p.edges.map Sym2.edgeLength).sum := by
  rw [p.tourLength_support, _root_.dist_self, add_zero]

/-- For a closed walk `p`, the tour length of `p.support.tail` equals the sum of `Sym2.edgeLength`
over `p.edges`. -/
theorem Walk.tourLength_support_tail {G : SimpleGraph V} {u : V} (p : G.Walk u u) :
    p.support.tail.tourLength = (p.edges.map Sym2.edgeLength).sum := by
  cases p with
  | nil => simp
  | cons _ q =>
    rw [Walk.support_cons, List.tail_cons, Walk.edges_cons, List.map_cons, List.sum_cons,
      Sym2.edgeLength_mk, q.tourLength_support, add_comm]

/-- For a trail `p`, the graph length of `p.toSubgraph.spanningCoe` equals the sum of
`Sym2.edgeLength` over `p.edges`. -/
theorem Walk.IsTrail.graphLength_toSubgraph_spanningCoe {G : SimpleGraph V} {u v : V}
    {p : G.Walk u v} (hp : p.IsTrail) :
    p.toSubgraph.spanningCoe.graphLength = (p.edges.map Sym2.edgeLength).sum := by
  classical
  have hedge : (p.edges.toFinset : Set (Sym2 V)) = p.toSubgraph.spanningCoe.edgeSet := by
    ext e
    simp [Subgraph.edgeSet_spanningCoe]
  rw [graphLength_eq_sum _ hedge, List.sum_toFinset _ hp.edges_nodup]

/-- The graph length of a walk's subgraph is at most the sum of `Sym2.edgeLength` over `p.edges`. -/
theorem Walk.graphLength_toSubgraph_spanningCoe_le {G : SimpleGraph V} {u v : V}
    (p : G.Walk u v) :
    p.toSubgraph.spanningCoe.graphLength ≤ (p.edges.map Sym2.edgeLength).sum := by
  classical
  have hedge : (p.edges.dedup.toFinset : Set (Sym2 V)) = p.toSubgraph.spanningCoe.edgeSet := by
    ext e
    simp [Subgraph.edgeSet_spanningCoe]
  rw [graphLength_eq_sum _ hedge, List.sum_toFinset _ (List.nodup_dedup _)]
  exact ((List.dedup_sublist p.edges).map Sym2.edgeLength).sum_le_sum fun _ hr ↦ by
    rcases List.mem_map.mp hr with ⟨e, _, rfl⟩
    exact e.edgeLength_nonneg

/-- The graph length of a walk's subgraph is at most the tour length of its support. -/
theorem Walk.graphLength_toSubgraph_spanningCoe_le_tourLength_support {G : SimpleGraph V} {u v : V}
    (p : G.Walk u v) :
    p.toSubgraph.spanningCoe.graphLength ≤ p.support.tourLength := by
  rw [p.tourLength_support]
  exact p.graphLength_toSubgraph_spanningCoe_le.trans (le_add_of_nonneg_right dist_nonneg)

/-! ### Hamiltonian cycle of a tour -/

/-- A nodup list of length at least `3` visiting every point of a pseudometric space yields a
Hamiltonian cycle of the complete graph whose support is `l ++ [a]` at its base vertex `a` and
whose edge lengths sum to `l.tourLength`. -/
theorem exists_isHamiltonianCycle_of_tour [DecidableEq V] {l : List V} (hnd : l.Nodup)
    (hl : ∀ v, v ∈ l) (h3 : 3 ≤ l.length) :
    ∃ (a : V) (p : (⊤ : SimpleGraph V).Walk a a),
      p.IsHamiltonianCycle ∧ p.support = l ++ [a] ∧
        l.tourLength = (p.edges.map Sym2.edgeLength).sum := by
  match l with
  | [] | [_] | [_, _] => simp at h3
  | a :: b :: c :: t =>
    have hchain : (a :: b :: c :: t).IsChain (⊤ : SimpleGraph V).Adj :=
      hnd.isChain.imp fun _ _ h ↦ (top_adj _ _).mpr h
    let w : (⊤ : SimpleGraph V).Walk a ((a :: b :: c :: t).getLast (List.cons_ne_nil _ _)) :=
      (Walk.ofSupport (G := ⊤) (a :: b :: c :: t) (List.cons_ne_nil _ _) hchain).copy
        List.head_cons rfl
    have hw_supp : w.support = a :: b :: c :: t := by
      rw [Walk.support_copy, Walk.support_ofSupport]
    have hza : (⊤ : SimpleGraph V).Adj ((a :: b :: c :: t).getLast (List.cons_ne_nil _ _)) a := by
      refine (top_adj _ _).mpr fun h ↦ ?_
      obtain ⟨ha_not, _⟩ := List.nodup_cons.mp hnd
      exact ha_not (h ▸ List.mem_cons_of_mem b (List.getLast_mem (List.cons_ne_nil c t)))
    have hw_path : w.IsPath := Walk.IsPath.mk' (hw_supp.symm ▸ hnd)
    have hsupp : (w.concat hza).support = (a :: b :: c :: t) ++ [a] := by
      rw [Walk.support_concat, hw_supp]
    have hcyc : (w.concat hza).IsCycle := by
      refine Walk.isCycle_iff_isPath_dropLast_and_le_length.mpr ⟨?_, ?_⟩
      · rw [Walk.dropLast_concat, Walk.isPath_copy]
        exact hw_path
      · rw [Walk.length_concat, Walk.length_copy, Walk.length_ofSupport]
        simp only [List.length_cons] at h3 ⊢
        omega
    refine ⟨a, w.concat hza, ?_, hsupp, ?_⟩
    · exact Walk.isHamiltonianCycle_iff_isCycle_and_forall_mem_support.mpr
        ⟨hcyc, fun v ↦ by rw [hsupp]; exact List.mem_append_left _ (hl v)⟩
    · have hrot : (w.concat hza).support.tail = (a :: b :: c :: t).rotate 1 := by
        rw [hsupp]
        simp
      rw [← (w.concat hza).tourLength_support_tail, hrot, List.tourLength_rotate]

/-! ### Spanning tree lower bound -/

/-- **Spanning tree lower bound.** Every closed route visiting all points of a nonempty
pseudometric space is at least as long as some spanning tree. -/
theorem exists_isTree_graphLength_le_tourLength [Nonempty V] {l : List V} (hl : ∀ v, v ∈ l) :
    ∃ T : SimpleGraph V, T.IsTree ∧ T.graphLength ≤ l.tourLength := by
  classical
  let l' := l.dedup
  have hsub : l'.Sublist l := List.dedup_sublist l
  have hnd : l'.Nodup := List.nodup_dedup l
  have hl' : ∀ v, v ∈ l' := fun v ↦ List.mem_dedup.mpr (hl v)
  cases hl'eq : l' with
  | nil =>
    exact Nonempty.elim ‹Nonempty V› fun v ↦ by simpa [hl'eq] using hl' v
  | cons a t =>
    rw [hl'eq] at hnd hl'
    have hchain : (a :: t).IsChain (⊤ : SimpleGraph V).Adj :=
      hnd.isChain.imp fun _ _ h ↦ (top_adj _ _).mpr h
    let w := Walk.ofSupport (G := ⊤) (a :: t) (List.cons_ne_nil _ _) hchain
    have hw_supp : w.support = a :: t := Walk.support_ofSupport _ _
    have hw_path : w.IsPath := Walk.IsPath.mk' (hw_supp.symm ▸ hnd)
    refine ⟨w.toSubgraph.spanningCoe, ?_, ?_⟩
    · have hspan : w.toSubgraph.IsSpanning :=
        fun v ↦ w.mem_verts_toSubgraph.mpr (hw_supp.symm ▸ hl' v)
      exact (Iso.isTree_iff (hw_path.pathGraphIsoToSubgraph.trans
        (w.toSubgraph.spanningCoeEquivCoeOfSpanning hspan).symm)).mp
        (isTree_pathGraph_add_one w.length)
    · calc w.toSubgraph.spanningCoe.graphLength
          ≤ w.support.tourLength := w.graphLength_toSubgraph_spanningCoe_le_tourLength_support
        _ = l'.tourLength := by rw [hw_supp, hl'eq]
        _ ≤ l.tourLength := List.tourLength_le_of_sublist hsub

/-- Any graph whose length is at most that of every spanning tree has length at most that of every
closed route visiting all points. -/
theorem graphLength_le_tourLength_of_forall_isTree_le {T : SimpleGraph V}
    (hmin : ∀ T' : SimpleGraph V, T'.IsTree → T.graphLength ≤ T'.graphLength)
    {l : List V} (hl : ∀ v, v ∈ l) :
    T.graphLength ≤ l.tourLength := by
  by_cases hV : Nonempty V
  · obtain ⟨T', hT', hle⟩ := exists_isTree_graphLength_le_tourLength hl
    exact (hmin T' hT').trans hle
  · have : IsEmpty V := not_nonempty_iff.mp hV
    have hT : T = ⊥ := by
      ext u
      exact isEmptyElim u
    rw [hT, graphLength_bot]
    exact List.tourLength_nonneg l

end PseudoMetricSpace

/-! ### Perfect matching lower bound -/

section EvenPairSum

variable {V : Type*} [Dist V]

/-- Sum of distances of disjoint consecutive pairs `(l[0], l[1]), (l[2], l[3]), ...`. -/
private noncomputable def evenPairSum : List V → ℝ
  | a :: b :: t => Dist.dist a b + evenPairSum t
  | _ => 0

/-- Alternating-pair decomposition along an even-length list with arbitrary closing endpoint `e`. -/
private theorem evenPairSum_add_rotate_aux :
    ∀ (r : List V), Even r.length → ∀ a b e : V,
      evenPairSum (a :: b :: r) + evenPairSum (b :: (r ++ [e])) =
        ((a :: b :: r).zipWith Dist.dist (b :: (r ++ [e]))).sum
  | [], _, a, b, e => by simp [evenPairSum]
  | [_], hr, _, _, _ => by simp at hr
  | c :: d :: r, hr, a, b, e => by
    have hr' : Even r.length := by simpa [Nat.even_add_one] using hr
    have ih := evenPairSum_add_rotate_aux r hr' c d e
    simp only [evenPairSum, List.cons_append, List.zipWith_cons_cons, List.sum_cons] at ih ⊢
    linarith

/-- For a list of even length, the even-indexed and odd-indexed pair sums add to `l.tourLength`. -/
private theorem evenPairSum_add_rotate {l : List V} (hl : Even l.length) :
    evenPairSum l + evenPairSum (l.rotate 1) = l.tourLength := by
  match l with
  | [] => simp [evenPairSum]
  | [_] => simp at hl
  | a :: b :: r =>
    have hr : Even r.length := by simpa [Nat.even_add_one] using hl
    rw [List.rotate_cons_succ, List.rotate_zero, List.tourLength_cons]
    simpa [List.cons_append] using evenPairSum_add_rotate_aux r hr a b a

end EvenPairSum

section Matching

variable {V : Type*} [PseudoMetricSpace V]

/-- Adjoining a vertex-disjoint edge `(a, b)` to a finite-edge matching `N` preserves the matching
property and adds `Dist.dist a b` to its graph length. -/
private theorem adjoin_edge_matching {G : SimpleGraph V} {a b : V} {N : G.Subgraph}
    (hab : G.Adj a b) (ha : a ∉ N.verts) (hb : b ∉ N.verts)
    (hN_match : N.IsMatching) (hN_fin : N.spanningCoe.edgeSet.Finite) :
    (G.subgraphOfAdj hab ⊔ N).IsMatching ∧
      (G.subgraphOfAdj hab ⊔ N).verts = {a, b} ∪ N.verts ∧
      (G.subgraphOfAdj hab ⊔ N).spanningCoe.edgeSet.Finite ∧
      (G.subgraphOfAdj hab ⊔ N).spanningCoe.graphLength =
        Dist.dist a b + N.spanningCoe.graphLength := by
  let E : G.Subgraph := G.subgraphOfAdj hab
  have hE_fin : E.spanningCoe.edgeSet.Finite := by simp [E]
  have hdisj_supp : Disjoint E.support N.support := by
    refine Set.disjoint_left.mpr fun v hvE hvN ↦ ?_
    have hv1 : v ∈ E.verts := E.support_subset_verts hvE
    have hv2 : v ∈ N.verts := N.support_subset_verts hvN
    simp only [E, subgraphOfAdj_verts, Set.mem_insert_iff, Set.mem_singleton_iff] at hv1
    rcases hv1 with rfl | rfl <;> contradiction
  have hdisj_edge : Disjoint E.spanningCoe.edgeSet N.spanningCoe.edgeSet := by
    refine Set.disjoint_left.mpr fun e heE heN ↦ ?_
    simp only [E, Subgraph.edgeSet_spanningCoe, edgeSet_subgraphOfAdj,
      Set.mem_singleton_iff] at heE
    subst heE
    rw [Subgraph.edgeSet_spanningCoe] at heN
    exact ha (N.edge_vert heN)
  refine ⟨(Subgraph.IsMatching.subgraphOfAdj hab).sup hN_match hdisj_supp, by simp, ?_, ?_⟩
  · rw [Subgraph.sup_spanningCoe, edgeSet_sup]
    exact hE_fin.union hN_fin
  · rw [Subgraph.sup_spanningCoe, graphLength_sup_of_disjoint hE_fin hN_fin hdisj_edge]
    simp [E]

/-- Pair consecutive entries of a nodup even-length list into a matching of the complete graph. -/
private theorem exists_matching_of_nodup_even :
    ∀ (l : List V), l.Nodup → Even l.length →
      ∃ M : (⊤ : SimpleGraph V).Subgraph,
        M.IsMatching ∧ M.verts = {v | v ∈ l} ∧ M.spanningCoe.edgeSet.Finite ∧
          M.spanningCoe.graphLength = evenPairSum l
  | [], _, _ => ⟨⊥, fun _ hv ↦ False.elim hv, by simp, by simp, by simp [evenPairSum]⟩
  | [_], _, hl => by simp at hl
  | a :: b :: r, hnd, hl => by
    obtain ⟨ha_not, hnd_br⟩ := List.nodup_cons.mp hnd
    obtain ⟨hb_not, hnd_r⟩ := List.nodup_cons.mp hnd_br
    have hab : (⊤ : SimpleGraph V).Adj a b :=
      (top_adj a b).mpr fun h ↦ ha_not (h ▸ List.mem_cons_self)
    have ha : a ∉ r := fun h ↦ ha_not (List.mem_cons_of_mem b h)
    have hr : Even r.length := by simpa [Nat.even_add_one] using hl
    obtain ⟨N, hN_match, hN_verts, hN_fin, hN_len⟩ := exists_matching_of_nodup_even r hnd_r hr
    obtain ⟨h1, h2, h3, h4⟩ :=
      adjoin_edge_matching hab (by rwa [hN_verts]) (by rwa [hN_verts]) hN_match hN_fin
    refine ⟨_, h1, ?_, h3, by rw [h4, hN_len, evenPairSum]⟩
    rw [h2, hN_verts]
    ext v
    simp [or_assoc]

/-- **Perfect matching lower bound.** For any set `U` of even cardinality, every closed route
visiting every point of `U` is at least twice as long as some matching of the complete graph with
vertex set `U`. -/
theorem exists_isMatching_two_mul_graphLength_le_tourLength {l : List V} {U : Set V}
    (hl : ∀ v ∈ U, v ∈ l) (hU : Even U.ncard) :
    ∃ M : (⊤ : SimpleGraph V).Subgraph, M.IsMatching ∧ M.verts = U ∧
      2 * M.spanningCoe.graphLength ≤ l.tourLength := by
  classical
  let u := l.dedup.filter (· ∈ U)
  have hsub : u.Sublist l := List.filter_sublist.trans (List.dedup_sublist l)
  have hnd : u.Nodup := (List.nodup_dedup l).filter _
  have hverts : {v | v ∈ u} = U := by
    ext v
    simp only [u, Set.mem_ofPred_eq, List.mem_filter, List.mem_dedup, decide_eq_true_eq]
    exact ⟨fun ⟨_, hv⟩ ↦ hv, fun hv ↦ ⟨hl v hv, hv⟩⟩
  have hlen : u.length = U.ncard := by
    have hcoe : (u.toFinset : Set V) = U := by
      ext v
      simp [← hverts]
    rw [← hcoe, Set.ncard_coe_finset, List.toFinset_card_of_nodup hnd]
  have hu_even : Even u.length := hlen ▸ hU
  obtain ⟨M₁, hM₁_match, hM₁_verts, _, hM₁_len⟩ := exists_matching_of_nodup_even u hnd hu_even
  obtain ⟨M₂, hM₂_match, hM₂_verts, _, hM₂_len⟩ :=
    exists_matching_of_nodup_even (u.rotate 1) (List.nodup_rotate.mpr hnd) (by simpa using hu_even)
  have hsum : M₁.spanningCoe.graphLength + M₂.spanningCoe.graphLength ≤ l.tourLength := by
    rw [hM₁_len, hM₂_len, evenPairSum_add_rotate hu_even]
    exact List.tourLength_le_of_sublist hsub
  rcases le_total M₁.spanningCoe.graphLength M₂.spanningCoe.graphLength with hle | hle
  · refine ⟨M₁, hM₁_match, hM₁_verts.trans hverts, by linarith⟩
  · refine ⟨M₂, hM₂_match, ?_, by linarith⟩
    rw [hM₂_verts, ← hverts]
    ext v
    simp [List.mem_rotate]

/-- Twice the graph length of a minimum-length matching of `⊤` with vertex set `U` is at most the
tour length of every closed route visiting every point of `U`. -/
theorem Subgraph.IsMatching.two_mul_graphLength_le_tourLength_of_forall_le {U : Set V}
    {M : (⊤ : SimpleGraph V).Subgraph} (hM : M.IsMatching) (hverts : M.verts = U)
    (hmin : ∀ M' : (⊤ : SimpleGraph V).Subgraph,
      M'.IsMatching → M'.verts = U → M.spanningCoe.graphLength ≤ M'.spanningCoe.graphLength)
    {l : List V} (hl : ∀ v ∈ U, v ∈ l) :
    2 * M.spanningCoe.graphLength ≤ l.tourLength := by
  have hfin : U.Finite := l.finite_toSet.subset fun v hv ↦ hl v hv
  let _ : Fintype M.verts := (hverts.symm ▸ hfin).fintype
  have hU : Even U.ncard := by
    have hev := hM.even_card
    rwa [← Set.ncard_coe_finset, Set.coe_toFinset, hverts] at hev
  obtain ⟨M', hM', hM'_verts, hle⟩ := exists_isMatching_two_mul_graphLength_le_tourLength hl hU
  linarith [hmin M' hM' hM'_verts]

/-! ### Sharpness and hypothesis necessity checks -/

/-- A matching whose vertex set is `{a, b}` has spanning graph length `Dist.dist a b`. -/
private theorem Subgraph.IsMatching.graphLength_of_verts_eq_pair {G : SimpleGraph V}
    {M : G.Subgraph} (hM : M.IsMatching) {a b : V} (hverts : M.verts = {a, b}) :
    M.spanningCoe.graphLength = Dist.dist a b := by
  obtain ⟨w, haw, _⟩ := hM (show a ∈ M.verts by simp [hverts])
  have hwb : w = b :=
    (by simpa [hverts] using M.edge_vert haw.symm : w = a ∨ w = b).resolve_left haw.ne.symm
  subst hwb
  have hedge : M.spanningCoe.edgeSet = {s(a, w)} := by
    ext e
    refine Sym2.ind (fun x y ↦ ?_) e
    simp only [Subgraph.edgeSet_spanningCoe, Subgraph.mem_edgeSet, Set.mem_singleton_iff,
      Sym2.eq_iff]
    refine ⟨fun hxy ↦ ?_, fun h ↦ h.elim (fun ⟨hx, hy⟩ ↦ hx ▸ hy ▸ haw)
      (fun ⟨hx, hy⟩ ↦ hx ▸ hy ▸ haw.symm)⟩
    have hx : x = a ∨ x = w := by simpa [hverts] using M.edge_vert hxy
    have hy : y = a ∨ y = w := by simpa [hverts] using M.edge_vert hxy.symm
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact absurd hxy (M.loopless.irrefl _)
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
    · exact absurd hxy (M.loopless.irrefl _)
  rw [graphLength_def, hedge, finsum_mem_singleton, Sym2.edgeLength_mk]

end Matching

/-- Factor `2` in the matching bound is sharp: on `ℝ`, the route `[0, 1, 2, 3]` has tour length
`6`, and every matching of `⊤` with vertex set `{0, 3}` satisfies
`2 * M.spanningCoe.graphLength = ([0, 1, 2, 3]).tourLength`. -/
example :
    ([(0 : ℝ), 1, 2, 3]).tourLength = 6 ∧
      ∀ M : (⊤ : SimpleGraph ℝ).Subgraph, M.IsMatching → M.verts = {(0 : ℝ), 3} →
        2 * M.spanningCoe.graphLength = ([(0 : ℝ), 1, 2, 3]).tourLength := by
  have hlen : ([(0 : ℝ), 1, 2, 3]).tourLength = 6 := by
    simp [List.tourLength_cons, Real.dist_eq]
    norm_num
  refine ⟨hlen, fun M hM hverts ↦ ?_⟩
  rw [hM.graphLength_of_verts_eq_pair hverts, hlen, Real.dist_eq]
  norm_num

/-- `[Nonempty V]` is necessary in `exists_isTree_graphLength_le_tourLength`: on `Empty`, the empty
list visits every point, yet no graph on `Empty` is a tree. -/
example : (∀ v : Empty, v ∈ ([] : List Empty)) ∧ ¬ ∃ T : SimpleGraph Empty, T.IsTree :=
  ⟨fun v ↦ v.elim, fun ⟨_, hT⟩ ↦ hT.connected.nonempty.elim Empty.elim⟩

/-- `∀ v, v ∈ l` is necessary in `exists_isTree_graphLength_le_tourLength`: on the two-point
subspace `{0, 1} ⊆ ℝ`, no spanning tree has length at most `[0].tourLength`. -/
example :
    let W := ({(0 : ℝ), 1} : Set ℝ)
    let p₀ : W := ⟨0, Or.inl rfl⟩
    ¬ ∃ T : SimpleGraph W, T.IsTree ∧ T.graphLength ≤ [p₀].tourLength := by
  intro W p₀
  rintro ⟨T, hT, hle⟩
  let p₁ : W := ⟨1, Or.inr rfl⟩
  have h01 : p₀ ≠ p₁ := fun h ↦ by simpa [p₀, p₁] using congrArg Subtype.val h
  have hadj : T.Adj p₀ p₁ := by
    obtain ⟨w⟩ := hT.connected p₀ p₁
    have h := w.adj_snd (Walk.not_nil_of_ne h01)
    rcases w.snd.property with hb0 | hb1
    · exact False.elim (h.ne (Subtype.ext hb0.symm))
    · have : w.snd = p₁ := Subtype.ext hb1
      exact this ▸ h
  have hsub : SimpleGraph.edge p₀ p₁ ≤ T :=
    (SimpleGraph.edge_le T p₀ p₁).mpr fun e he ↦ by
      rcases Set.mem_singleton_iff.mp he.left with rfl
      exact hadj
  have hW_fin : Finite W := Set.finite_coe_iff.mpr ((Set.finite_singleton _).insert _)
  have hge := graphLength_mono hsub T.edgeSet.toFinite
  rw [graphLength_edge, Subtype.dist_eq, Real.dist_eq] at hge
  simp only [List.tourLength_singleton] at hle
  norm_num [p₀, p₁] at hge hle
  linarith

/-- `3 ≤ l.length` is necessary in `exists_isHamiltonianCycle_of_tour`: on the two-point space
`{0, 1} ⊆ ℝ`, `[p₀, p₁]` is nodup and visits every point, yet no walk is a Hamiltonian cycle. -/
example :
    let W := ({(0 : ℝ), 1} : Set ℝ)
    let p₀ : W := ⟨0, Or.inl rfl⟩
    let p₁ : W := ⟨1, Or.inr rfl⟩
    ([p₀, p₁]).Nodup ∧ (∀ v : W, v ∈ [p₀, p₁]) ∧
      ¬ ∃ (a : W) (p : (⊤ : SimpleGraph W).Walk a a), p.IsHamiltonianCycle := by
  intro W p₀ p₁
  have h01 : p₀ ≠ p₁ := fun h ↦ by simpa [p₀, p₁] using congrArg Subtype.val h
  refine ⟨by simp [h01], fun v ↦ ?_, fun ⟨_, p, hp⟩ ↦ ?_⟩
  · rcases v.property with hv | hv
    · exact List.mem_cons.mpr (Or.inl (Subtype.ext hv))
    · exact List.mem_cons.mpr (Or.inr (List.mem_singleton.mpr (Subtype.ext hv)))
  · have hcard : ENat.card W ≤ 2 := by
      rw [ENat.card_coe_set_eq, Set.encard_pair (by norm_num : (0 : ℝ) ≠ 1)]
    exact IsAcyclic.of_card_le_two hcard p hp.isCycle

/-- `Even U.ncard` is necessary in `exists_isMatching_two_mul_graphLength_le_tourLength`: a
singleton cannot be the vertex set of any matching. -/
example : ¬ ∃ M : (⊤ : SimpleGraph ℝ).Subgraph, M.IsMatching ∧ M.verts = {(0 : ℝ)} := by
  rintro ⟨M, hM, hverts⟩
  obtain ⟨w, h0w, _⟩ := hM (show (0 : ℝ) ∈ M.verts by simp [hverts])
  have hw : w = 0 := by simpa [hverts] using M.edge_vert h0w.symm
  exact M.loopless.irrefl 0 (hw ▸ h0w)

/-- `∀ v ∈ U, v ∈ l` is necessary in `exists_isMatching_two_mul_graphLength_le_tourLength`: on `ℝ`,
`U = {0, 1}` has even cardinality, yet no matching of `⊤` with vertex set `U` satisfies
`2 * M.spanningCoe.graphLength ≤ ([(0 : ℝ)]).tourLength`. -/
example :
    Even ({(0 : ℝ), 1} : Set ℝ).ncard ∧
      ¬ ∃ M : (⊤ : SimpleGraph ℝ).Subgraph, M.IsMatching ∧ M.verts = {(0 : ℝ), 1} ∧
        2 * M.spanningCoe.graphLength ≤ ([(0 : ℝ)]).tourLength := by
  refine ⟨?_, ?_⟩
  · rw [Set.ncard_pair (by norm_num : (0 : ℝ) ≠ 1)]
    exact ⟨1, rfl⟩
  · rintro ⟨M, hM, hverts, hle⟩
    rw [hM.graphLength_of_verts_eq_pair hverts, Real.dist_eq] at hle
    simp only [List.tourLength_singleton] at hle
    norm_num at hle

end SimpleGraph
