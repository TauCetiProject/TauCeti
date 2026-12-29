/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Rep.Permutation.FiberSum
public import TauCeti.RepresentationTheory.Rep.Permutation.Graph
import TauCeti.Order.Filter.TendstoCofinite

/-!
# The two-step non-backtracking operator on the chains of a bipartite graph

Let a group `G` act on a graph with vertices `V`, oriented edges `E` and equivariant source and
target maps `s t : E →[G] V` with finite fibres, and suppose that no vertex is both a source and a
target. This is the shape of a tree whose vertices come in two types, every edge being oriented
from its vertex of the second type to its vertex of the first, acted on by a type-preserving group:
the Bruhat–Tits tree of `SL₂` over a nonarchimedean local field, or the tree of an amalgam
`K₀ ∗_H K₁` (`TauCeti.amalgamEndpoint`).

On the augmented chain sequence `k[E] ⟶ k[V] ⟶ k` of the graph (`TauCeti.graphChainSequence`)
we construct an endomorphism `(ℰ, F, 𝟙)` (`TauCeti.graphTwoStepChainMap`). Write `v₁ ⟶ v₀` for an
edge `e` from `v₁ = s e` to `v₀ = t e`.

* The edge map `ℰ` (`TauCeti.graphTwoStepEdge`) sends `e` to the sum of the edges `e₃ : w ⟶ u`
  over the paths `e, e₂, e₃` of length three that start with `e`, end with `e₃` and never use an
  edge twice in a row: `e₂ : w ⟶ v₀` with `e₂ ≠ e`, and `e₃` with source `w` and `e₃ ≠ e₂`
  (`TauCeti.graphTwoStepEdge_hom_single`). If every source vertex has `q + 1` outgoing edges and
  every target vertex has `p + 1` incoming edges, there are `p q` such paths, so `q²` when every
  vertex has `q + 1` edges (`TauCeti.graphTwoStepEdge_comp_permutationAugmentation`).
* The vertex map `F` (`TauCeti.graphTwoStepVertex`) sends a source vertex `v₁` with `q + 1`
  outgoing edges to `A₁(v₁) - q v₁`, where `A₁(v₁)` is the sum of the other endpoints of its
  edges (`TauCeti.graphTwoStepVertex_hom_single_of_notMem_range_target`). It sends a target vertex
  `v₀` to `A₂(v₀) - q A₁(v₀) + v₀`, where `A₁(v₀)` is the sum of the other endpoints of its edges
  and `A₂(v₀)` the sum of the endpoints of the paths of length two from `v₀` that do not use an
  edge twice, provided the sources of the edges at `v₀` have `q + 1` outgoing edges
  (`TauCeti.graphTwoStepVertex_hom_single_of_notMem_range_source`). In a tree, `A₁(v)` and `A₂(v)`
  are the sums of the vertices at distance one and two from `v`.

The boundary of `ℰ e` is `F v₀ - F v₁` (`TauCeti.graphTwoStepEdge_comp_graphBoundary`), and `F`
preserves the augmentation (`TauCeti.graphTwoStepVertex_comp_permutationAugmentation`): in a
`(q + 1)`-regular graph the augmentations of `F v₁` and `F v₀` are `(q + 1) - q = 1` and
`q (q + 1) - q (q + 1) + 1 = 1`. Both maps are `G`-equivariant, being morphisms of
representations, and both are defined for every graph whose endpoint maps have finite fibres; the
hypotheses on the graph enter only into the chain map property and into the explicit formulas.

The endomorphism is homotopic to the identity, through the homotopy
`TauCeti.graphTwoStepHomotopy` `h : k[V] ⟶ k[E]`: `F = 𝟙 + h ≫ ∂` by definition, and
`ℰ = 𝟙 + ∂ ≫ h` (`TauCeti.graphTwoStepEdge_eq_id_add`). It is nevertheless not the identity on the
individual terms of the sequence.

Applying `Homₖ(-, M)` gives an endomorphism of the coefficient sequence
`0 ⟶ M ⟶ Homₖ(k[V], M) ⟶ Homₖ(k[E], M) ⟶ 0` of a representation `M`
(`TauCeti.graphTwoStepCoefficientMap`), which is the identity on `M`. Through Shapiro's lemma the
cohomology sequence of the coefficient sequence of a tree is the Mayer–Vietoris sequence of its
vertex and edge stabilizers (`Rep.exact_stabilizerDiff_treeδ`; for an amalgam, the Lyndon sequence
`Rep.exact_amalgamRes_amalgamDiff`), so the coefficient map acts on that whole sequence, and on its
terms `Hⁿ(G, M)` as the identity. For the tree of `SL₂` at a place of norm `q`, it is intended as
a chain-level model of the squared Hecke operator at that place used by Calegari and Geraghty in
their comparison of cohomology at Taylor–Wiles level; that identification is not proved here.

## Main definitions

* `TauCeti.graphTwoStepEdge`: the edge map `ℰ`.
* `TauCeti.graphTwoStepHomotopy`: the homotopy `h`.
* `TauCeti.graphTwoStepVertex`: the vertex map `F = 𝟙 + h ≫ ∂`.
* `TauCeti.graphTwoStepChainMap`: the endomorphism `(ℰ, F, 𝟙)` of the chain sequence.
* `TauCeti.graphTwoStepCoefficientMap`: the induced endomorphism of the coefficient sequence.

## Main results

* `TauCeti.graphTwoStepEdge_eq_id_add`: `ℰ = 𝟙 + ∂ ≫ h` when no vertex is both a source and a
  target.
* `TauCeti.graphTwoStepEdge_comp_graphBoundary`: the chain map property `ℰ ≫ ∂ = ∂ ≫ F`.
* `TauCeti.graphTwoStepVertex_comp_permutationAugmentation`: `F ≫ ε = ε`.
* `TauCeti.graphTwoStepEdge_hom_single`,
  `TauCeti.graphTwoStepVertex_hom_single_of_notMem_range_target`,
  `TauCeti.graphTwoStepVertex_hom_single_of_notMem_range_source`: the maps on basis vectors.
* `TauCeti.graphCoefficientSequenceMap_comp_graphTwoStepCoefficientMap`: the operator on the
  coefficient sequence is natural in the coefficients.

## References

* F. Calegari and D. Geraghty, *Modularity lifting beyond the Taylor–Wiles method*,
  Invent. Math. 211 (2018), proof of Lemma 9.6.
* J.-P. Serre, *Trees*, Springer, 1980, Chapter II, §1.4 and §2.8.
-/

public section

noncomputable section

open CategoryTheory _root_.Rep Filter.TendstoCofinite

namespace TauCeti

universe u

section Chains

variable (k : Type u) [Ring k] {G : Type u} [Group G] {V E : Type u} [MulAction G V]
  [MulAction G E] (s t : E →[G] V) [Filter.TendstoCofinite s] [Filter.TendstoCofinite t]

/-- **The edge map of the two-step non-backtracking operator.** The morphism `k[E] ⟶ k[E]` sending
an edge `e` to the sum of the edges `e₃ ≠ e₂` with the source of `e₂`, over the edges `e₂ ≠ e` with
the target of `e` (`TauCeti.graphTwoStepEdge_hom_single`). When no vertex is both a source and a
target, these are the terminal edges of the non-backtracking paths of length three starting
with `e`. -/
def graphTwoStepEdge : Rep.ofMulAction k G E ⟶ Rep.ofMulAction k G E :=
  (t.toRepRes (φ := MonoidHom.id G) ≫ t.toRepFiberSum k - 𝟙 _) ≫
    (s.toRepRes (φ := MonoidHom.id G) ≫ s.toRepFiberSum k - 𝟙 _)

theorem graphTwoStepEdge_def :
    graphTwoStepEdge k s t =
      (t.toRepRes (φ := MonoidHom.id G) ≫ t.toRepFiberSum k - 𝟙 _) ≫
        (s.toRepRes (φ := MonoidHom.id G) ≫ s.toRepFiberSum k - 𝟙 _) :=
  (rfl)

/-- The edge map on a basis vector: `e` goes to the sum of the edges `e₃ ≠ e₂` with
`s e₃ = s e₂`, over the edges `e₂ ≠ e` with `t e₂ = t e`. -/
@[simp]
theorem graphTwoStepEdge_hom_single [DecidableEq E] (e : E) (r : k) :
    (graphTwoStepEdge k s t).hom (MonoidAlgebra.single e r) =
      ∑ e₂ ∈ (finite_preimage_singleton t (t e)).toFinset.erase e,
        ∑ e₃ ∈ (finite_preimage_singleton s (s e₂)).toFinset.erase e₂,
          MonoidAlgebra.single e₃ r := by
  rw [graphTwoStepEdge, Rep.hom_comp, Representation.IntertwiningMap.comp_apply,
    MulActionHom.toRepRes_comp_toRepFiberSum_sub_id_hom_single, map_sum]
  exact Finset.sum_congr rfl fun e₂ _ ↦
    MulActionHom.toRepRes_comp_toRepFiberSum_sub_id_hom_single k s e₂ r

/-- **The homotopy.** The morphism `h : k[V] ⟶ k[E]` sending a vertex `v` to the sum of the edges
with source `v`, plus the sum, over the edges `e` with target `v`, of the edges `e' ≠ e` with the
source of `e` (`TauCeti.graphTwoStepHomotopy_hom_single`). The vertex map of the two-step
non-backtracking operator is `𝟙 + h ≫ ∂`, and its edge map is `𝟙 + ∂ ≫ h` when no vertex is both a
source and a target (`TauCeti.graphTwoStepEdge_eq_id_add`). -/
def graphTwoStepHomotopy : Rep.ofMulAction k G V ⟶ Rep.ofMulAction k G E :=
  s.toRepFiberSum k +
    t.toRepFiberSum k ≫ (s.toRepRes (φ := MonoidHom.id G) ≫ s.toRepFiberSum k - 𝟙 _)

theorem graphTwoStepHomotopy_def :
    graphTwoStepHomotopy k s t =
      s.toRepFiberSum k +
        t.toRepFiberSum k ≫ (s.toRepRes (φ := MonoidHom.id G) ≫ s.toRepFiberSum k - 𝟙 _) :=
  (rfl)

/-- The homotopy on a basis vector. -/
@[simp]
theorem graphTwoStepHomotopy_hom_single [DecidableEq E] (v : V) (r : k) :
    (graphTwoStepHomotopy k s t).hom (MonoidAlgebra.single v r) =
      ∑ e ∈ (finite_preimage_singleton s v).toFinset, MonoidAlgebra.single e r +
        ∑ e ∈ (finite_preimage_singleton t v).toFinset,
          ∑ e' ∈ (finite_preimage_singleton s (s e)).toFinset.erase e,
            MonoidAlgebra.single e' r := by
  rw [graphTwoStepHomotopy, Rep.add_hom, Representation.IntertwiningMap.coe_add, Pi.add_apply,
    MulActionHom.toRepFiberSum_hom_single, Rep.hom_comp, Representation.IntertwiningMap.comp_apply,
    MulActionHom.toRepFiberSum_hom_single, map_sum]
  exact congrArg _ <| Finset.sum_congr rfl fun e _ ↦
    MulActionHom.toRepRes_comp_toRepFiberSum_sub_id_hom_single k s e r

/-- **The vertex map of the two-step non-backtracking operator**, `𝟙 + h ≫ ∂` for the homotopy
`h = TauCeti.graphTwoStepHomotopy`.

If `v₁` is not a target and has `q + 1` outgoing edges, it goes to the sum of the targets of those
edges minus `q v₁` (`TauCeti.graphTwoStepVertex_hom_single_of_notMem_range_target`). If `v₀` is not
a source and the source of every edge into `v₀` has `q + 1` outgoing edges, it goes to
`A₂(v₀) - q A₁(v₀) + v₀`, where `A₁(v₀)` is the sum of the sources of the edges into `v₀`, and
`A₂(v₀)` is the sum, over the edges `e` into `v₀`, of the targets of the edges `e' ≠ e` with the
source of `e` (`TauCeti.graphTwoStepVertex_hom_single_of_notMem_range_source`). -/
def graphTwoStepVertex : Rep.ofMulAction k G V ⟶ Rep.ofMulAction k G V :=
  𝟙 _ + graphTwoStepHomotopy k s t ≫ graphBoundary k s t

theorem graphTwoStepVertex_def :
    graphTwoStepVertex k s t = 𝟙 _ + graphTwoStepHomotopy k s t ≫ graphBoundary k s t :=
  (rfl)

/-- The vertex map sends `x` to `x + ∂ (h x)`. -/
theorem graphTwoStepVertex_hom_apply (x : MonoidAlgebra k V) :
    (graphTwoStepVertex k s t).hom x =
      x + (graphBoundary k s t).hom ((graphTwoStepHomotopy k s t).hom x) :=
  (rfl)

/-- The vertex map preserves the augmentation, since boundaries have total coefficient zero. -/
@[reassoc (attr := simp)]
theorem graphTwoStepVertex_comp_permutationAugmentation :
    graphTwoStepVertex k s t ≫ permutationAugmentation k G V = permutationAugmentation k G V := by
  rw [graphTwoStepVertex, Preadditive.add_comp, Category.id_comp, Category.assoc,
    graphBoundary_comp_permutationAugmentation, Limits.comp_zero, add_zero]

/-- If no vertex is both a source and a target, the edge map is `𝟙 + ∂ ≫ h` for the homotopy
`h = TauCeti.graphTwoStepHomotopy`. -/
theorem graphTwoStepEdge_eq_id_add (hst : ∀ e e', s e ≠ t e') :
    graphTwoStepEdge k s t = 𝟙 _ + graphBoundary k s t ≫ graphTwoStepHomotopy k s t := by
  have hts : t.toRepRes (φ := MonoidHom.id G) ≫ s.toRepFiberSum k = 0 :=
    MulActionHom.toRepRes_comp_toRepFiberSum_eq_zero k t s fun e e' h ↦ hst e' e h.symm
  have hst' : s.toRepRes (φ := MonoidHom.id G) ≫ t.toRepFiberSum k = 0 :=
    MulActionHom.toRepRes_comp_toRepFiberSum_eq_zero k s t hst
  simp only [graphTwoStepEdge, graphTwoStepHomotopy, graphBoundary_def, Preadditive.sub_comp,
    Preadditive.comp_sub, Preadditive.comp_add, Category.assoc, Category.comp_id,
    Category.id_comp, hts, hst', reassoc_of% hst', Limits.zero_comp]
  abel

/-- **The chain map property.** If no vertex is both a source and a target, the boundary of the
edge map is the vertex map of the boundary: `∂ (ℰ e) = F (t e) - F (s e)`. -/
@[reassoc]
theorem graphTwoStepEdge_comp_graphBoundary (hst : ∀ e e', s e ≠ t e') :
    graphTwoStepEdge k s t ≫ graphBoundary k s t =
      graphBoundary k s t ≫ graphTwoStepVertex k s t := by
  rw [graphTwoStepEdge_eq_id_add k s t hst, graphTwoStepVertex, Preadditive.add_comp,
    Preadditive.comp_add, Category.id_comp, Category.comp_id, Category.assoc]

/-- **The two-step non-backtracking operator on the chain sequence.** If no vertex is both a
source and a target, the edge map `ℰ`, the vertex map `F` and the identity of `k` form an
endomorphism of the augmented chain sequence `k[E] ⟶ k[V] ⟶ k`. -/
def graphTwoStepChainMap (hst : ∀ e e', s e ≠ t e') :
    graphChainSequence k s t ⟶ graphChainSequence k s t where
  τ₁ := graphTwoStepEdge k s t
  τ₂ := graphTwoStepVertex k s t
  τ₃ := 𝟙 _
  comm₁₂ := graphTwoStepEdge_comp_graphBoundary k s t hst
  comm₂₃ := (graphTwoStepVertex_comp_permutationAugmentation k s t).trans
    (Category.comp_id _).symm

@[simp]
theorem graphTwoStepChainMap_τ₁ (hst : ∀ e e', s e ≠ t e') :
    (graphTwoStepChainMap k s t hst).τ₁ = graphTwoStepEdge k s t :=
  (rfl)

@[simp]
theorem graphTwoStepChainMap_τ₂ (hst : ∀ e e', s e ≠ t e') :
    (graphTwoStepChainMap k s t hst).τ₂ = graphTwoStepVertex k s t :=
  (rfl)

@[simp]
theorem graphTwoStepChainMap_τ₃ (hst : ∀ e e', s e ≠ t e') :
    (graphTwoStepChainMap k s t hst).τ₃ = 𝟙 _ :=
  (rfl)

/-- The vertex map at a vertex `v` that is not a target, with `q + 1` edges with source `v`: the sum
of the targets of these edges, minus `q v`. -/
theorem graphTwoStepVertex_hom_single_of_notMem_range_target {v : V} (hv : v ∉ Set.range t)
    {q : ℕ} (hq : (s ⁻¹' {v}).ncard = q + 1) (r : k) :
    (graphTwoStepVertex k s t).hom (MonoidAlgebra.single v r) =
      ∑ e ∈ (finite_preimage_singleton s v).toFinset, MonoidAlgebra.single (t e) r -
        q • MonoidAlgebra.single v r := by
  classical
  rw [Set.ncard_eq_toFinset_card _ (finite_preimage_singleton s v)] at hq
  have hsum : ∑ e ∈ (finite_preimage_singleton s v).toFinset,
      (graphBoundary k s t).hom (MonoidAlgebra.single e r) =
        ∑ e ∈ (finite_preimage_singleton s v).toFinset, MonoidAlgebra.single (t e) r -
          (q + 1) • MonoidAlgebra.single v r := by
    rw [← hq, ← Finset.sum_const, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun e he ↦ ?_
    simp only [Set.Finite.mem_toFinset, Set.mem_preimage, Set.mem_singleton_iff] at he
    rw [graphBoundary_hom_single, he]
  rw [graphTwoStepVertex_hom_apply, graphTwoStepHomotopy_hom_single]
  simp only [Set.preimage_singleton_eq_empty.2 hv, Set.Finite.toFinset_empty, Finset.sum_empty,
    add_zero, map_sum, hsum, add_smul, one_smul]
  abel

/-- The vertex map at a vertex `v` that is not a source, when every edge `e` with target `v` has
`q + 1` edges with its source: the sum, over these `e`, of the targets of the other edges with the
source of `e`, minus `q` times the sum of the sources of the edges with target `v`, plus `v`. -/
theorem graphTwoStepVertex_hom_single_of_notMem_range_source [DecidableEq E] {v : V}
    (hv : v ∉ Set.range s)
    {q : ℕ} (hq : ∀ e ∈ t ⁻¹' {v}, (s ⁻¹' {s e}).ncard = q + 1) (r : k) :
    (graphTwoStepVertex k s t).hom (MonoidAlgebra.single v r) =
      ∑ e ∈ (finite_preimage_singleton t v).toFinset,
          ∑ e' ∈ (finite_preimage_singleton s (s e)).toFinset.erase e,
            MonoidAlgebra.single (t e') r -
        q • ∑ e ∈ (finite_preimage_singleton t v).toFinset, MonoidAlgebra.single (s e) r +
          MonoidAlgebra.single v r := by
  rw [graphTwoStepVertex_hom_apply, graphTwoStepHomotopy_hom_single]
  simp only [Set.preimage_singleton_eq_empty.2 hv, Set.Finite.toFinset_empty, Finset.sum_empty,
    zero_add, map_sum, Finset.smul_sum, ← Finset.sum_sub_distrib]
  rw [add_comm]
  congr 1
  refine Finset.sum_congr rfl fun e he ↦ ?_
  rw [← card_erase_finite_preimage_singleton_toFinset s e (hq e (by simpa using he)),
    ← Finset.sum_const, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun e' he' ↦ ?_
  have hse : s e' = s e := by simpa using Finset.mem_of_mem_erase he'
  rw [graphBoundary_hom_single, hse]

/-- In a graph in which every source vertex has `q + 1` outgoing edges and every target vertex has
`p + 1` incoming edges, the edge map multiplies the augmentation by `p q`: each edge goes to a sum
of `p q` edges. For `p = q` this is the `q²` of a `(q + 1)`-regular graph. -/
theorem graphTwoStepEdge_comp_permutationAugmentation {p q : ℕ}
    (hs : ∀ e, (s ⁻¹' {s e}).ncard = q + 1) (ht : ∀ e, (t ⁻¹' {t e}).ncard = p + 1) :
    graphTwoStepEdge k s t ≫ permutationAugmentation k G E =
      (p * q) • permutationAugmentation k G E := by
  classical
  refine Rep.ofMulAction_hom_ext fun e ↦ ?_
  rw [Rep.hom_comp, Representation.IntertwiningMap.comp_apply, graphTwoStepEdge_hom_single,
    Rep.nsmul_hom, Representation.IntertwiningMap.coe_nsmul, Pi.smul_apply,
    permutationAugmentation_hom_single, map_sum]
  simp only [map_sum, permutationAugmentation_hom_single, Finset.sum_const,
    card_erase_finite_preimage_singleton_toFinset s _ (hs _),
    card_erase_finite_preimage_singleton_toFinset t _ (ht _), smul_smul]

end Chains

section Coefficients

variable (k : Type u) [CommRing k] {G : Type u} [Group G] {V E : Type u} [MulAction G V]
  [MulAction G E] (s t : E →[G] V) [Filter.TendstoCofinite s] [Filter.TendstoCofinite t]

/-- Precomposition turns the chain map property around. -/
private theorem pre_graphTwoStepVertex_comp_pre_graphBoundary (hst : ∀ e e', s e ≠ t e')
    (M : Rep.{u} k G) :
    (MonoidalClosed.pre (graphTwoStepVertex k s t)).app M ≫
        (MonoidalClosed.pre (graphBoundary k s t)).app M =
      (MonoidalClosed.pre (graphBoundary k s t)).app M ≫
        (MonoidalClosed.pre (graphTwoStepEdge k s t)).app M := by
  rw [← NatTrans.comp_app, ← NatTrans.comp_app, ← MonoidalClosed.pre_map,
    ← MonoidalClosed.pre_map, graphTwoStepEdge_comp_graphBoundary k s t hst]

/-- **The two-step non-backtracking operator on the coefficient sequence.** If no vertex is both a
source and a target, precomposition with the vertex map and with the edge map, and the identity of
`M`, form an endomorphism of the coefficient sequence
`0 ⟶ M ⟶ Homₖ(k[V], M) ⟶ Homₖ(k[E], M) ⟶ 0` of a representation `M`. -/
def graphTwoStepCoefficientMap (hst : ∀ e e', s e ≠ t e') (M : Rep.{u} k G) :
    graphCoefficientSequence k s t M ⟶ graphCoefficientSequence k s t M where
  τ₁ := 𝟙 M
  τ₂ := (MonoidalClosed.pre (graphTwoStepVertex k s t)).app M
  τ₃ := (MonoidalClosed.pre (graphTwoStepEdge k s t)).app M
  comm₁₂ := (Category.id_comp _).trans
    (constCochain_comp_pre_app k V _ (graphTwoStepVertex_comp_permutationAugmentation k s t) M).symm
  comm₂₃ := pre_graphTwoStepVertex_comp_pre_graphBoundary k s t hst M

@[simp]
theorem graphTwoStepCoefficientMap_τ₁ (hst : ∀ e e', s e ≠ t e') (M : Rep.{u} k G) :
    (graphTwoStepCoefficientMap k s t hst M).τ₁ = 𝟙 M :=
  (rfl)

@[simp]
theorem graphTwoStepCoefficientMap_τ₂ (hst : ∀ e e', s e ≠ t e') (M : Rep.{u} k G) :
    (graphTwoStepCoefficientMap k s t hst M).τ₂ =
      (MonoidalClosed.pre (graphTwoStepVertex k s t)).app M :=
  (rfl)

@[simp]
theorem graphTwoStepCoefficientMap_τ₃ (hst : ∀ e e', s e ≠ t e') (M : Rep.{u} k G) :
    (graphTwoStepCoefficientMap k s t hst M).τ₃ =
      (MonoidalClosed.pre (graphTwoStepEdge k s t)).app M :=
  (rfl)

/-- The two-step operator on the coefficient sequence is natural in the coefficients: it commutes
with the change-of-coefficients map `TauCeti.graphCoefficientSequenceMap` of a morphism
`f : M ⟶ M'` of representations. -/
@[reassoc]
theorem graphCoefficientSequenceMap_comp_graphTwoStepCoefficientMap (hst : ∀ e e', s e ≠ t e')
    {M M' : Rep.{u} k G} (f : M ⟶ M') :
    graphCoefficientSequenceMap k s t f ≫ graphTwoStepCoefficientMap k s t hst M' =
      graphTwoStepCoefficientMap k s t hst M ≫ graphCoefficientSequenceMap k s t f := by
  ext1
  · simp only [ShortComplex.comp_τ₁, graphCoefficientSequenceMap_τ₁, graphTwoStepCoefficientMap_τ₁]
    exact (Category.comp_id f).trans (Category.id_comp f).symm
  · simp only [ShortComplex.comp_τ₂, graphCoefficientSequenceMap_τ₂, graphTwoStepCoefficientMap_τ₂]
    exact (MonoidalClosed.pre (graphTwoStepVertex k s t)).naturality f
  · simp only [ShortComplex.comp_τ₃, graphCoefficientSequenceMap_τ₃, graphTwoStepCoefficientMap_τ₃]
    exact (MonoidalClosed.pre (graphTwoStepEdge k s t)).naturality f

end Coefficients

end TauCeti
