/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.GroupAction.Hom
public import TauCeti.RepresentationTheory.Augmentation.Basic
public import TauCeti.RepresentationTheory.Homological.GroupCohomology.Orbits
public import TauCeti.RepresentationTheory.Rep.Permutation.Graph
import TauCeti.CategoryTheory.Monoidal.Closed.Preadditive
import TauCeti.RepresentationTheory.Homological.GroupCohomology.Functoriality

/-!
# The cohomology exact sequence of a group acting on a tree

Let a group `G` act on a set `V` of vertices and a set `E` of oriented edges, with equivariant
source and target maps `s t : E →[G] V`. Its oriented chains form the augmented sequence of
permutation representations
`k[E] ⟶ k[V] ⟶ k`, `[e] ↦ [t e] - [s e]`, `[v] ↦ 1`
(`TauCeti.graphChainSequence`, defined for a monoid acting over any ring). When this sequence is
short exact, as it is for the oriented edges of a tree on which `G` acts without inversions,
applying `Homₖ(-, M)` gives, for a group `G`, a commutative ring `k` and every representation `M`,
the short exact sequence of coefficients
`0 ⟶ M ⟶ Homₖ(k[V], M) ⟶ Homₖ(k[E], M) ⟶ 0` (`TauCeti.graphCoefficientSequence_shortExact`): the
`k`-dual of a sequence ending in the free module `k` stays exact. Its long exact cohomology
sequence, read through Shapiro's lemma on each orbit
(`Rep.groupCohomologyIhomOfMulActionEquiv`), is the Mayer–Vietoris sequence of the tree of
groups formed by the stabilizers:
$$0 → H⁰(G, M) → ⋯ → Hⁿ(G, M) → ∏_i Hⁿ(G_{v_i}, M) → ∏_j Hⁿ(G_{e_j}, M) → Hⁿ⁺¹(G, M) → ⋯.$$
Here `v i` runs over one vertex in each orbit and `e j` over one edge in each orbit, and the
endpoints of every `e j` are among the `v i`: `s (e j) = v (σ j)` and `t (e j) = v (τ j)`. The
first map restricts to the vertex stabilizers (`Rep.resStabilizers`), the second sends `z` to
`res (z (τ j)) - res (z (σ j))` on the edge stabilizer (`Rep.stabilizerDiff`), and the third is
the connecting map (`Rep.treeδ`). Over a commutative ring, the sequence is exact at the vertex
term (`Rep.exact_resStabilizers_stabilizerDiff`) and at the edge term
(`Rep.exact_stabilizerDiff_treeδ`) in every degree, and at the group term `Hⁿ⁺¹(G, M)` in every
positive degree (`Rep.exact_treeδ_resStabilizers`). At `H⁰(G, M)` it is exact because
restriction to the stabilizers of a nonempty family of points is injective in degree zero
(`Rep.resStabilizers_zero_injective`). Exactness at the vertex term only needs the edges `e j` to
meet every edge orbit, and exactness at `Hⁿ⁺¹(G, M)` only needs the `v i` to meet every vertex
orbit. Short exactness of the oriented chain sequence is a hypothesis throughout; it is where the
tree enters. Representatives whose edges end at vertex representatives exist when the quotient
graph is itself a tree (lift it to a subtree of representatives); quotients with cycles, such as
those of HNN extensions, are not covered by this formulation.

For a segment as quotient, with two vertex orbits represented by the endpoints of one edge `e`,
this is the Lyndon sequence
`⋯ → Hⁿ(G, M) → Hⁿ(G_{s e}, M) × Hⁿ(G_{t e}, M) → Hⁿ(G_e, M) → Hⁿ⁺¹(G, M) → ⋯`
of the amalgam `G_{s e} ∗_{G_e} G_{t e}` (compare `TauCeti.GTree.amalgamEquiv`). For an amalgam
given by its two factors, the chain sequence is short exact by
`TauCeti.graphChainSequence_amalgamEndpoint_shortExact`, and the Lyndon sequence is stated in terms
of the factors at `Rep.exact_amalgamRes_amalgamDiff`. A related result in low degree is
`TauCeti.groupCohomology.exact_pushoutIδ_pushoutIRes₁`, exactness at `H¹` of the low-degree sequence
of an amalgam presented by `Monoid.PushoutI`; there the quotient is the star with a central vertex
for the base group joined to one vertex per factor (for two factors, the subdivided segment, with a
redundant base vertex).

## Main definitions

* `Rep.stabilizerDiff` and `Rep.treeδ`: the maps of the Mayer–Vietoris sequence after the
  restrictions `Rep.resStabilizers`.

## Main results

* `Rep.stabilizerDiff_map_stabilizerEvalHom`: precomposition with the boundary, evaluated at edges,
  induces the difference of restrictions of the evaluations at vertices.
* `Rep.groupCohomologyIhomOfMulActionEquiv_map_pre_graphBoundary`: through Shapiro's lemma,
  precomposition with the boundary induces the difference of restrictions; the constant
  cochains induce restriction (`Rep.groupCohomologyIhomOfMulActionEquiv_map_constCochain`).
* `Rep.treeδ_naturality`: the connecting map is natural in the representation.
* `Rep.exact_resStabilizers_stabilizerDiff`, `Rep.exact_stabilizerDiff_treeδ` and
  `Rep.exact_treeδ_resStabilizers`: exactness of the Mayer–Vietoris sequence.

## References

* J.-P. Serre, *Trees*, Springer, 1980, Chapter II, §2.8 (the cohomology exact sequence of a
  tree of groups).
* F. Calegari and D. Geraghty, *Modularity lifting beyond the Taylor–Wiles method*, Invent.
  Math. 211 (2018), proof of Lemma 9.6 (the Lyndon sequence of an `S`-arithmetic amalgam).
-/

public section

noncomputable section

open CategoryTheory Limits MonoidalCategory _root_.MulAction _root_.Rep

namespace TauCeti.groupCohomology

open _root_.groupCohomology

universe u

variable {k : Type u} [CommRing k] {G : Type u} [Group G] {V E : Type u}
  [MulAction G V] [MulAction G E] {s t : E →[G] V} (M : Rep.{u} k G)

variable {ι κ : Type u} {v : ι → V} (n : ℕ) {e : κ → E} {σ τ : κ → ι}
  (hσ : ∀ j, s (e j) = v (σ j)) (hτ : ∀ j, t (e j) = v (τ j))

/-- The difference of restrictions `∏ᵢ Hⁿ(G_{v i}, M) → ∏ⱼ Hⁿ(G_{e j}, M)`, sending `z` to
`res (z (τ j)) - res (z (σ j))` on the stabilizer of `e j`, whose source and target are
`v (σ j)` and `v (τ j)`. -/
def _root_.Rep.stabilizerDiff :
    (∀ i, groupCohomology (res (stabilizer G (v i)).subtype M) n) →ₗ[k]
      ∀ j, groupCohomology (res (stabilizer G (e j)).subtype M) n :=
  LinearMap.pi fun j ↦
    (map (Subgroup.inclusion (t.stabilizer_le_of_apply_eq (hτ j)))
        (𝟙 (res (stabilizer G (e j)).subtype M)) n).hom ∘ₗ LinearMap.proj (τ j) -
      (map (Subgroup.inclusion (s.stabilizer_le_of_apply_eq (hσ j)))
        (𝟙 (res (stabilizer G (e j)).subtype M)) n).hom ∘ₗ LinearMap.proj (σ j)

@[simp]
theorem _root_.Rep.stabilizerDiff_apply
    (z : ∀ i, groupCohomology (res (stabilizer G (v i)).subtype M) n) (j : κ) :
    M.stabilizerDiff n hσ hτ z j =
      map (Subgroup.inclusion (t.stabilizer_le_of_apply_eq (hτ j)))
          (𝟙 (res (stabilizer G (e j)).subtype M)) n (z (τ j)) -
        map (Subgroup.inclusion (s.stabilizer_le_of_apply_eq (hσ j)))
          (𝟙 (res (stabilizer G (e j)).subtype M)) n (z (σ j)) :=
  (rfl)

/-- Precomposition with the boundary, evaluated at the edge `e j`, induces the difference of
restrictions `Rep.stabilizerDiff` of the evaluations at the vertices `v i`. The families of
vertices and edges are arbitrary. -/
theorem _root_.Rep.stabilizerDiff_map_stabilizerEvalHom
    (z : groupCohomology ((Rep.ihom (Rep.ofMulAction k G V)).obj M) n) (j : κ) :
    M.stabilizerDiff n hσ hτ
        (fun i ↦ map (stabilizer G (v i)).subtype (stabilizerEvalHom (v i) M) n z) j =
      map (stabilizer G (e j)).subtype (stabilizerEvalHom (e j) M) n
        (map (MonoidHom.id G) ((MonoidalClosed.pre (graphBoundary k s t)).app M) n z) := by
  have ht := congr(($(map_pre_toRepRes_comp_map_stabilizerEvalHom M n t (hτ j))).hom z)
  have hs := congr(($(map_pre_toRepRes_comp_map_stabilizerEvalHom M n s (hσ j))).hom z)
  let pre' (f : E →[G] V) : (Rep.ihom (Rep.ofMulAction k G V)).obj M ⟶
      (Rep.ihom (Rep.ofMulAction k G E)).obj M :=
    (MonoidalClosed.pre (f.toRepRes (φ := MonoidHom.id G) :
      Rep.ofMulAction k G E ⟶ Rep.ofMulAction k G V)).app M
  let ev := map (stabilizer G (e j)).subtype (stabilizerEvalHom (e j) M) n
  rw [Rep.stabilizerDiff_apply, graphBoundary_def, TauCeti.pre_sub_app]
  exact (congrArg₂ (· - ·) ht hs).symm.trans <| (map_sub ev.hom _ _).symm.trans <|
    congrArg ev.hom congr(($(map_id_sub (pre' t) (pre' s) n)).hom z).symm

variable (h : (graphChainSequence k s t).ShortExact)
  (hv : Function.Bijective fun i ↦ (Quotient.mk'' (v i) : orbitRel.Quotient G V))
  (he : Function.Bijective fun j ↦ (Quotient.mk'' (e j) : orbitRel.Quotient G E))

/-- The connecting map `∏ⱼ Hⁿ(G_{e j}, M) → Hⁿ⁺¹(G, M)` of the cohomology sequence of a `G`-graph
with short exact oriented chain sequence: the connecting map of the coefficient sequence
`TauCeti.graphCoefficientSequence`, read through Shapiro's lemma on the edge orbits. -/
def _root_.Rep.treeδ : (∀ j, groupCohomology (res (stabilizer G (e j)).subtype M) n) →ₗ[k]
    groupCohomology M (n + 1) :=
  (δ (graphCoefficientSequence_shortExact k h M) n (n + 1) rfl).hom ∘ₗ
    (M.groupCohomologyIhomOfMulActionEquiv he n).symm.toLinearMap

theorem _root_.Rep.treeδ_apply (z : ∀ j, groupCohomology (res (stabilizer G (e j)).subtype M) n) :
    M.treeδ n h he z = δ (graphCoefficientSequence_shortExact k h M) n (n + 1) rfl
      ((M.groupCohomologyIhomOfMulActionEquiv he n).symm z) :=
  (rfl)

/-- The connecting map `Rep.treeδ` is natural in the representation. -/
theorem _root_.Rep.treeδ_naturality {M' : Rep.{u} k G} (f : M ⟶ M')
    (z : ∀ j, groupCohomology (res (stabilizer G (e j)).subtype M) n) :
    map (MonoidHom.id G) f (n + 1) (M.treeδ n h he z) =
      M'.treeδ n h he fun j ↦
        map (MonoidHom.id _) ((resFunctor (stabilizer G (e j)).subtype).map f) n (z j) := by
  rw [Rep.treeδ_apply, Rep.treeδ_apply]
  have hδ := _root_.groupCohomology.δ_naturality (graphCoefficientSequence_shortExact k h M)
    (graphCoefficientSequence_shortExact k h M') (graphCoefficientSequenceMap k s t f) n (n + 1) rfl
  rw [graphCoefficientSequenceMap_τ₁, graphCoefficientSequenceMap_τ₃] at hδ
  refine congr(($hδ).hom ((M.groupCohomologyIhomOfMulActionEquiv he n).symm z)).trans
    (congrArg (δ (graphCoefficientSequence_shortExact k h M') n (n + 1) rfl) ?_)
  refine (LinearEquiv.eq_symm_apply _).2 (funext fun j ↦ ?_)
  exact (M.groupCohomologyIhomOfMulActionEquiv_map_ihom_map he n f _ j).trans
    (congrArg _ (congrFun (LinearEquiv.apply_symm_apply _ z) j))

include hv he in
/-- Through Shapiro's lemma on the vertex and edge orbits, precomposition with the boundary
induces the difference of restrictions `Rep.stabilizerDiff`. -/
theorem _root_.Rep.groupCohomologyIhomOfMulActionEquiv_map_pre_graphBoundary
    (z : groupCohomology ((Rep.ihom (Rep.ofMulAction k G V)).obj M) n) :
    M.groupCohomologyIhomOfMulActionEquiv he n
        (map (MonoidHom.id G) ((MonoidalClosed.pre (graphBoundary k s t)).app M) n z) =
      M.stabilizerDiff n hσ hτ (M.groupCohomologyIhomOfMulActionEquiv hv n z) := by
  funext j
  rw [Rep.groupCohomologyIhomOfMulActionEquiv_apply,
    ← Rep.stabilizerDiff_map_stabilizerEvalHom M n hσ hτ z j]
  exact congrArg (M.stabilizerDiff n hσ hτ · j)
    (funext fun i ↦ (M.groupCohomologyIhomOfMulActionEquiv_apply hv n z i).symm)

include h hv in
/-- The Mayer–Vietoris sequence of a `G`-graph with short exact oriented chain sequence is exact at
the vertex term `∏ᵢ Hⁿ(G_{v i}, M)`. The edges `e j` only need to meet every orbit. -/
theorem _root_.Rep.exact_resStabilizers_stabilizerDiff
    (he : Function.Surjective fun j ↦ (Quotient.mk'' (e j) : orbitRel.Quotient G E)) :
    Function.Exact (M.resStabilizers v n) (M.stabilizerDiff n hσ hτ) := by
  have top := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1
    (mapShortComplex₂_exact (graphCoefficientSequence_shortExact k h M) n)
  let Φ := M.groupCohomologyIhomOfMulActionEquiv hv n
  intro y
  obtain ⟨z, rfl⟩ := Φ.surjective y
  have hΦ : Φ z = fun i ↦ map (stabilizer G (v i)).subtype (stabilizerEvalHom (v i) M) n z :=
    funext fun i ↦ M.groupCohomologyIhomOfMulActionEquiv_apply hv n z i
  -- Both the kernel and the range are read off in the cohomology of `Homₖ(k[V], M)`.
  have hker : M.stabilizerDiff n hσ hτ (Φ z) = 0 ↔
      map (MonoidHom.id G) ((MonoidalClosed.pre (graphBoundary k s t)).app M) n z = 0 := by
    refine funext_iff.trans (Iff.trans (forall_congr' fun j ↦ ?_)
      (M.groupCohomologyIhom_eq_zero_iff_of_surjective n he _).symm)
    rw [hΦ, Rep.stabilizerDiff_map_stabilizerEvalHom, Pi.zero_apply]
    -- The two sides print identically; they differ only in instance paths (`Rep.ihom` against
    -- `ihom`, and the monoid structure of the stabilizer), which `rw` does not unify reducibly.
    exact Iff.rfl
  have hrange (c : groupCohomology M n) : map (MonoidHom.id G) (constCochain k V M) n c = z ↔
      M.resStabilizers v n c = Φ z := by
    rw [← Rep.groupCohomologyIhomOfMulActionEquiv_map_constCochain M n hv, Φ.injective.eq_iff]
  exact hker.trans ((top z).trans (exists_congr hrange))

include hv in
/-- The Mayer–Vietoris sequence of a `G`-graph with short exact oriented chain sequence is exact at
the edge term `∏ⱼ Hⁿ(G_{e j}, M)`. -/
theorem _root_.Rep.exact_stabilizerDiff_treeδ :
    Function.Exact (M.stabilizerDiff n hσ hτ) (M.treeδ n h he) := by
  have top := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1
    (mapShortComplex₃_exact (graphCoefficientSequence_shortExact k h M) (rfl : n + 1 = n + 1))
  refine Function.Exact.of_ladder_linearEquiv_of_exact
    (e₁ := M.groupCohomologyIhomOfMulActionEquiv hv n)
    (e₂ := M.groupCohomologyIhomOfMulActionEquiv he n) (e₃ := LinearEquiv.refl k _) ?_ ?_ top
  · exact LinearMap.ext fun z ↦
      (Rep.groupCohomologyIhomOfMulActionEquiv_map_pre_graphBoundary M n hσ hτ hv he z).symm
  · exact LinearMap.ext fun z ↦ (Rep.treeδ_apply M n h he _).trans
      (congrArg _ (LinearEquiv.symm_apply_apply _ z))

/-- The Mayer–Vietoris sequence of a `G`-graph with short exact oriented chain sequence is exact at
`Hⁿ⁺¹(G, M)`. The vertices `v i` only need to meet every orbit. -/
theorem _root_.Rep.exact_treeδ_resStabilizers
    (hv : Function.Surjective fun i ↦ (Quotient.mk'' (v i) : orbitRel.Quotient G V)) :
    Function.Exact (M.treeδ n h he) (M.resStabilizers v (n + 1)) := by
  have top := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1
    (mapShortComplex₁_exact (graphCoefficientSequence_shortExact k h M) (rfl : n + 1 = n + 1))
  intro c
  -- Restriction to the stabilizers has the same kernel as the constant cochains.
  have hker : M.resStabilizers v (n + 1) c = 0 ↔
      map (MonoidHom.id G) (constCochain k V M) (n + 1) c = 0 := by
    refine funext_iff.trans (Iff.trans (forall_congr' fun i ↦ ?_)
      (M.groupCohomologyIhom_eq_zero_iff_of_surjective (n + 1) hv _).symm)
    rw [Rep.resStabilizers_apply, ← map_constCochain_comp_map_stabilizerEvalHom, Pi.zero_apply,
      ConcreteCategory.comp_apply]
  exact hker.trans ((top c).trans
    (M.groupCohomologyIhomOfMulActionEquiv he n).symm.surjective.exists)

end TauCeti.groupCohomology
