/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.GroupCohomology.Tree
public import TauCeti.RepresentationTheory.Rep.Permutation.NonBacktracking
import TauCeti.LinearAlgebra.End.OneAddComp
import TauCeti.RepresentationTheory.Homological.GroupCohomology.InternalHom

/-!
# The two-step non-backtracking operator on the cohomology sequence of a tree

Let a group `G` act on a graph with vertices `V`, oriented edges `E` and equivariant endpoint
maps `s t : E →[G] V` with finite fibres. The two-step non-backtracking operator `(ℰ, F, 𝟙)` of
`TauCeti.graphTwoStepChainMap` is an endomorphism of the augmented chain sequence
`k[E] ⟶ k[V] ⟶ k` when no vertex is both a source and a target, hence of the coefficient sequence
`0 ⟶ M ⟶ Homₖ(k[V], M) ⟶ Homₖ(k[E], M) ⟶ 0` of every representation `M`
(`TauCeti.graphTwoStepCoefficientMap`). This file reads the induced endomorphism of the long exact
cohomology sequence through Shapiro's lemma, on the Mayer–Vietoris sequence
$$⋯ → Hⁿ(G, M) → ∏_i Hⁿ(G_{v_i}, M) → ∏_j Hⁿ(G_{e_j}, M) → Hⁿ⁺¹(G, M) → ⋯$$
of `Rep.resStabilizers`, `Rep.stabilizerDiff` and `Rep.treeδ`, where `v i` and `e j` run over
representatives of the vertex and edge orbits.

* On the vertex term it is `Rep.treeTwoStepVertex`, induced by precomposition with `F`, and on the
  edge term `Rep.treeTwoStepEdge`, induced by precomposition with `ℰ`.
* On the terms `Hⁿ(G, M)` it is the identity, because the chain map is the identity on `k`: the
  vertex operator fixes the restrictions (`Rep.treeTwoStepVertex_resStabilizers`) and the
  connecting map is invariant under the edge operator (`Rep.treeδ_treeTwoStepEdge`).
* The chain homotopy `h` with `F = 𝟙 + h ≫ ∂` and `ℰ = 𝟙 + ∂ ≫ h` induces a map
  `H : ∏ⱼ Hⁿ(G_{e j}, M) → ∏ᵢ Hⁿ(G_{v i}, M)` (`Rep.treeTwoStepHomotopy`), and with the difference
  of restrictions `D` the operators are `1 + H ∘ D` and `1 + D ∘ H`
  (`Rep.treeTwoStepVertex_eq_one_add`, `Rep.treeTwoStepEdge_eq_one_add`). In particular `D`
  intertwines them (`Rep.stabilizerDiff_treeTwoStepVertex`).
* The operators and the homotopy are natural in the coefficients.

Consequently, if `f` is a polynomial with `f(1) = 0`, then `f` of the vertex operator kills the
kernel of `D`, and the image of `f` of the edge operator lies in the image of `D`
(`Rep.ker_stabilizerDiff_le_ker_aeval`, `Rep.range_aeval_le_range_stabilizerDiff`); these are
instances of the general facts about `1 + H ∘ D` and `1 + D ∘ H` in
`TauCeti.LinearAlgebra.End.OneAddComp`. For a tree,
by exactness, the kernel of `D` is the image of `Hⁿ(G, M)` and the image of `D` is the kernel of the
connecting map to `Hⁿ⁺¹(G, M)`. The case of interest is the normalized operator `c • ℰ` for a
scalar `c` with `c - 1` nilpotent, and `f = (c X - 1)ᵐ`
(`Rep.ker_stabilizerDiff_le_ker_smul_sub_one_pow`,
`Rep.range_smul_sub_one_pow_le_range_stabilizerDiff`): after localizing the sequence at an
operator algebra in which `c • F - 1` and `c • ℰ - 1` become invertible, the terms `Hⁿ(G, M)`
contribute nothing and `D` becomes an isomorphism.

For the Bruhat–Tits tree of `SL₂` at a place of norm `q`, with `c = q⁻²` and coefficients in
`O/ϖᵃ` with `q ≡ 1` modulo `ϖ`, this is the vanishing of the amalgam terms of the Lyndon sequence
after localization at `U_{x²} - 1` in the proof of Lemma 9.6 of Calegari–Geraghty. The
identification of the operators with the Hecke correspondence of `diag(ϖ², 1)` is not proved here.

## Main definitions

* `Rep.treeTwoStepVertex`: the operator on `∏ᵢ Hⁿ(G_{v i}, M)`.
* `Rep.treeTwoStepEdge`: the operator on `∏ⱼ Hⁿ(G_{e j}, M)`.
* `Rep.treeTwoStepHomotopy`: the homotopy `∏ⱼ Hⁿ(G_{e j}, M) → ∏ᵢ Hⁿ(G_{v i}, M)`.

## Main results

* `Rep.treeTwoStepVertex_resStabilizers`, `Rep.stabilizerDiff_treeTwoStepVertex` and
  `Rep.treeδ_treeTwoStepEdge`: the operators, with the identity on `Hⁿ(G, M)`, form an
  endomorphism of the Mayer–Vietoris sequence.
* `Rep.treeTwoStepVertex_eq_one_add`, `Rep.treeTwoStepEdge_eq_one_add`: the operators are
  homotopic to the identity.
* `Rep.treeTwoStepVertex_naturality`, `Rep.treeTwoStepEdge_naturality`,
  `Rep.treeTwoStepHomotopy_naturality`: naturality in the coefficients.
* `Rep.ker_stabilizerDiff_le_ker_smul_sub_one_pow` and
  `Rep.range_smul_sub_one_pow_le_range_stabilizerDiff`: for `c - 1` nilpotent, a power of the
  normalized operator minus one kills the kernel of `D` and has image inside the image of `D`.

## References

* F. Calegari and D. Geraghty, *Modularity lifting beyond the Taylor–Wiles method*,
  Invent. Math. 211 (2018), proof of Lemma 9.6.
* J.-P. Serre, *Trees*, Springer, 1980, Chapter II, §2.8.
-/

public section

noncomputable section

open CategoryTheory _root_.MulAction _root_.Rep Polynomial

namespace TauCeti.groupCohomology

open _root_.groupCohomology

universe u

variable {k : Type u} [CommRing k] {G : Type u} [Group G] {V E : Type u}
  [MulAction G V] [MulAction G E] (M : Rep.{u} k G) (s t : E →[G] V)
  [Filter.TendstoCofinite s] [Filter.TendstoCofinite t] (n : ℕ)

section Operators

variable {ι κ : Type u} {v : ι → V} {e : κ → E}
  (hv : Function.Bijective fun i ↦ (Quotient.mk'' (v i) : orbitRel.Quotient G V))
  (he : Function.Bijective fun j ↦ (Quotient.mk'' (e j) : orbitRel.Quotient G E))

/-- **The two-step operator on the vertex term** `∏ᵢ Hⁿ(G_{v i}, M)` of the cohomology sequence of
a `G`-graph, for a family `v` containing one vertex of each orbit: the map that precomposition
with the vertex map `TauCeti.graphTwoStepVertex` induces on `Hⁿ(G, Homₖ(k[V], M))`, read through
Shapiro's lemma `Rep.groupCohomologyIhomOfMulActionEquiv`. -/
def _root_.Rep.treeTwoStepVertex :
    Module.End k (∀ i, groupCohomology (res (stabilizer G (v i)).subtype M) n) :=
  (M.groupCohomologyIhomOfMulActionEquiv hv n).arrowCongr
    (M.groupCohomologyIhomOfMulActionEquiv hv n)
    (map (MonoidHom.id G) ((MonoidalClosed.pre (graphTwoStepVertex k s t)).app M) n).hom

/-- **The two-step operator on the edge term** `∏ⱼ Hⁿ(G_{e j}, M)` of the cohomology sequence of
a `G`-graph, for a family `e` containing one edge of each orbit: the map that precomposition with
the edge map `TauCeti.graphTwoStepEdge` induces on `Hⁿ(G, Homₖ(k[E], M))`, read through Shapiro's
lemma `Rep.groupCohomologyIhomOfMulActionEquiv`. -/
def _root_.Rep.treeTwoStepEdge :
    Module.End k (∀ j, groupCohomology (res (stabilizer G (e j)).subtype M) n) :=
  (M.groupCohomologyIhomOfMulActionEquiv he n).arrowCongr
    (M.groupCohomologyIhomOfMulActionEquiv he n)
    (map (MonoidHom.id G) ((MonoidalClosed.pre (graphTwoStepEdge k s t)).app M) n).hom

/-- **The homotopy on the cohomology sequence** `∏ⱼ Hⁿ(G_{e j}, M) → ∏ᵢ Hⁿ(G_{v i}, M)`: the map
that precomposition with the homotopy `TauCeti.graphTwoStepHomotopy` induces from
`Hⁿ(G, Homₖ(k[E], M))` to `Hⁿ(G, Homₖ(k[V], M))`, read through Shapiro's lemma. With the
difference of restrictions it expresses the vertex and edge operators
(`Rep.treeTwoStepVertex_eq_one_add`, `Rep.treeTwoStepEdge_eq_one_add`). -/
def _root_.Rep.treeTwoStepHomotopy :
    (∀ j, groupCohomology (res (stabilizer G (e j)).subtype M) n) →ₗ[k]
      ∀ i, groupCohomology (res (stabilizer G (v i)).subtype M) n :=
  (M.groupCohomologyIhomOfMulActionEquiv he n).arrowCongr
    (M.groupCohomologyIhomOfMulActionEquiv hv n)
    (map (MonoidHom.id G) ((MonoidalClosed.pre (graphTwoStepHomotopy k s t)).app M) n).hom

/-- Through Shapiro's lemma, the vertex operator is the map induced by precomposition with the
vertex map. -/
theorem _root_.Rep.treeTwoStepVertex_groupCohomologyIhomOfMulActionEquiv
    (y : groupCohomology ((Rep.ihom (Rep.ofMulAction k G V)).obj M) n) :
    M.treeTwoStepVertex s t n hv (M.groupCohomologyIhomOfMulActionEquiv hv n y) =
      M.groupCohomologyIhomOfMulActionEquiv hv n
        (map (MonoidHom.id G) ((MonoidalClosed.pre (graphTwoStepVertex k s t)).app M) n y) := by
  rw [Rep.treeTwoStepVertex, LinearEquiv.arrowCongr_apply, LinearEquiv.symm_apply_apply]

/-- Through Shapiro's lemma, the edge operator is the map induced by precomposition with the edge
map. -/
theorem _root_.Rep.treeTwoStepEdge_groupCohomologyIhomOfMulActionEquiv
    (y : groupCohomology ((Rep.ihom (Rep.ofMulAction k G E)).obj M) n) :
    M.treeTwoStepEdge s t n he (M.groupCohomologyIhomOfMulActionEquiv he n y) =
      M.groupCohomologyIhomOfMulActionEquiv he n
        (map (MonoidHom.id G) ((MonoidalClosed.pre (graphTwoStepEdge k s t)).app M) n y) := by
  rw [Rep.treeTwoStepEdge, LinearEquiv.arrowCongr_apply, LinearEquiv.symm_apply_apply]

/-- Through Shapiro's lemma, the homotopy is the map induced by precomposition with the chain
homotopy. -/
theorem _root_.Rep.treeTwoStepHomotopy_groupCohomologyIhomOfMulActionEquiv
    (y : groupCohomology ((Rep.ihom (Rep.ofMulAction k G E)).obj M) n) :
    M.treeTwoStepHomotopy s t n hv he (M.groupCohomologyIhomOfMulActionEquiv he n y) =
      M.groupCohomologyIhomOfMulActionEquiv hv n
        (map (MonoidHom.id G) ((MonoidalClosed.pre (graphTwoStepHomotopy k s t)).app M) n y) := by
  rw [Rep.treeTwoStepHomotopy, LinearEquiv.arrowCongr_apply, LinearEquiv.symm_apply_apply]

/-- The vertex operator is natural in the coefficients: it commutes with the maps that a morphism
`f : M ⟶ M'` of representations induces on the cohomology of the vertex stabilizers. -/
theorem _root_.Rep.treeTwoStepVertex_naturality {M' : Rep.{u} k G} (f : M ⟶ M')
    (z : ∀ i, groupCohomology (res (stabilizer G (v i)).subtype M) n) :
    (fun i ↦ map (MonoidHom.id _) ((resFunctor (stabilizer G (v i)).subtype).map f) n
        (M.treeTwoStepVertex s t n hv z i)) =
      M'.treeTwoStepVertex s t n hv fun i ↦
        map (MonoidHom.id _) ((resFunctor (stabilizer G (v i)).subtype).map f) n (z i) :=
  Rep.groupCohomologyIhomOfMulActionEquiv_arrowCongr_map_pre_naturality M hv n hv _ f z

/-- The edge operator is natural in the coefficients: it commutes with the maps that a morphism
`f : M ⟶ M'` of representations induces on the cohomology of the edge stabilizers. -/
theorem _root_.Rep.treeTwoStepEdge_naturality {M' : Rep.{u} k G} (f : M ⟶ M')
    (z : ∀ j, groupCohomology (res (stabilizer G (e j)).subtype M) n) :
    (fun j ↦ map (MonoidHom.id _) ((resFunctor (stabilizer G (e j)).subtype).map f) n
        (M.treeTwoStepEdge s t n he z j)) =
      M'.treeTwoStepEdge s t n he fun j ↦
        map (MonoidHom.id _) ((resFunctor (stabilizer G (e j)).subtype).map f) n (z j) :=
  Rep.groupCohomologyIhomOfMulActionEquiv_arrowCongr_map_pre_naturality M he n he _ f z

/-- The homotopy is natural in the coefficients: it commutes with the maps that a morphism
`f : M ⟶ M'` of representations induces on the cohomology of the edge and vertex stabilizers. -/
theorem _root_.Rep.treeTwoStepHomotopy_naturality {M' : Rep.{u} k G} (f : M ⟶ M')
    (z : ∀ j, groupCohomology (res (stabilizer G (e j)).subtype M) n) :
    (fun i ↦ map (MonoidHom.id _) ((resFunctor (stabilizer G (v i)).subtype).map f) n
        (M.treeTwoStepHomotopy s t n hv he z i)) =
      M'.treeTwoStepHomotopy s t n hv he fun j ↦
        map (MonoidHom.id _) ((resFunctor (stabilizer G (e j)).subtype).map f) n (z j) :=
  Rep.groupCohomologyIhomOfMulActionEquiv_arrowCongr_map_pre_naturality M he n hv _ f z

/-- **The vertex operator fixes the restrictions**: on the image of `Hⁿ(G, M)` in the vertex term
it is the identity, because the vertex map preserves the augmentation. -/
@[simp]
theorem _root_.Rep.treeTwoStepVertex_resStabilizers (c : groupCohomology M n) :
    M.treeTwoStepVertex s t n hv (M.resStabilizers v n c) = M.resStabilizers v n c := by
  rw [← Rep.groupCohomologyIhomOfMulActionEquiv_map_constCochain M n hv,
    Rep.treeTwoStepVertex_groupCohomologyIhomOfMulActionEquiv]
  -- `map_id_comp` is used as a term: its two sides type-check only after unfolding `Rep.ihom`
  -- to `ihom`, which `rw` does not do.
  exact congrArg _ (ConcreteCategory.congr_hom ((map_id_comp _ _ n).symm.trans <|
    congrArg (map (MonoidHom.id G) · n) (constCochain_comp_pre_app k V _
      (graphTwoStepVertex_comp_permutationAugmentation k s t) M)) c)

variable {σ τ : κ → ι} (hσ : ∀ j, s (e j) = v (σ j)) (hτ : ∀ j, t (e j) = v (τ j))
  (hst : ∀ e e', s e ≠ t e')

include hσ hτ in
/-- **The vertex operator is homotopic to the identity**: it is `1 + H ∘ D`, for the homotopy
`H = Rep.treeTwoStepHomotopy` and the difference of restrictions `D = Rep.stabilizerDiff`. -/
theorem _root_.Rep.treeTwoStepVertex_eq_one_add :
    M.treeTwoStepVertex s t n hv =
      1 + M.treeTwoStepHomotopy s t n hv he ∘ₗ M.stabilizerDiff n hσ hτ := by
  refine LinearMap.ext fun z ↦ ?_
  obtain ⟨y, rfl⟩ := (M.groupCohomologyIhomOfMulActionEquiv hv n).surjective z
  rw [Rep.treeTwoStepVertex_groupCohomologyIhomOfMulActionEquiv, LinearMap.add_apply,
    one_apply_eq_self, LinearMap.comp_apply,
    ← Rep.groupCohomologyIhomOfMulActionEquiv_map_pre_graphBoundary M n hσ hτ hv he,
    Rep.treeTwoStepHomotopy_groupCohomologyIhomOfMulActionEquiv, ← map_add, graphTwoStepVertex_def]
  -- `map_pre_id_add_comp` is used as a term, for the same reason as `map_id_comp` above.
  exact congrArg _ (ConcreteCategory.congr_hom (map_pre_id_add_comp _ _ M n) y)

include hσ hτ hst in
/-- **The edge operator is homotopic to the identity**: if no vertex is both a source and a target,
it is `1 + D ∘ H`, for the homotopy `H = Rep.treeTwoStepHomotopy` and the difference of
restrictions `D = Rep.stabilizerDiff`. -/
theorem _root_.Rep.treeTwoStepEdge_eq_one_add :
    M.treeTwoStepEdge s t n he =
      1 + M.stabilizerDiff n hσ hτ ∘ₗ M.treeTwoStepHomotopy s t n hv he := by
  refine LinearMap.ext fun z ↦ ?_
  obtain ⟨y, rfl⟩ := (M.groupCohomologyIhomOfMulActionEquiv he n).surjective z
  rw [Rep.treeTwoStepEdge_groupCohomologyIhomOfMulActionEquiv, LinearMap.add_apply,
    one_apply_eq_self, LinearMap.comp_apply,
    Rep.treeTwoStepHomotopy_groupCohomologyIhomOfMulActionEquiv,
    ← Rep.groupCohomologyIhomOfMulActionEquiv_map_pre_graphBoundary M n hσ hτ hv he, ← map_add,
    graphTwoStepEdge_eq_id_add k s t hst]
  -- `map_pre_id_add_comp` is used as a term, for the same reason as `map_id_comp` above.
  exact congrArg _ (ConcreteCategory.congr_hom (map_pre_id_add_comp _ _ M n) y)

include hst in
/-- **The operators commute with the difference of restrictions**: if no vertex is both a source
and a target, the difference of restrictions `Rep.stabilizerDiff` intertwines the vertex operator
with the edge operator. -/
theorem _root_.Rep.stabilizerDiff_treeTwoStepVertex
    (z : ∀ i, groupCohomology (res (stabilizer G (v i)).subtype M) n) :
    M.stabilizerDiff n hσ hτ (M.treeTwoStepVertex s t n hv z) =
      M.treeTwoStepEdge s t n he (M.stabilizerDiff n hσ hτ z) := by
  rw [M.treeTwoStepVertex_eq_one_add s t n hv he hσ hτ,
    M.treeTwoStepEdge_eq_one_add s t n hv he hσ hτ hst]
  simp only [LinearMap.add_apply, one_apply_eq_self, LinearMap.comp_apply, map_add]

include hst in
/-- **The connecting map is invariant under the edge operator**, because the two-step operator is
the identity on the coefficients `M`. -/
@[simp]
theorem _root_.Rep.treeδ_treeTwoStepEdge (h : (graphChainSequence k s t).ShortExact)
    (z : ∀ j, groupCohomology (res (stabilizer G (e j)).subtype M) n) :
    M.treeδ n h he (M.treeTwoStepEdge s t n he z) = M.treeδ n h he z := by
  obtain ⟨y, rfl⟩ := (M.groupCohomologyIhomOfMulActionEquiv he n).surjective z
  have hδ := _root_.groupCohomology.δ_naturality (graphCoefficientSequence_shortExact k h M)
    (graphCoefficientSequence_shortExact k h M) (graphTwoStepCoefficientMap k s t hst M) n (n + 1)
    rfl
  rw [graphTwoStepCoefficientMap_τ₁, graphTwoStepCoefficientMap_τ₃] at hδ
  rw [Rep.treeTwoStepEdge_groupCohomologyIhomOfMulActionEquiv, Rep.treeδ_apply, Rep.treeδ_apply,
    LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]
  -- The left side of `hδ` ends with the map induced by `τ₁ = 𝟙 M`, which is the identity.
  exact (ConcreteCategory.congr_hom hδ y).symm.trans
    (ConcreteCategory.congr_hom (groupCohomology.map_id (B := M) (n + 1)) _)

/-- The vertex operator is `1 + H ∘ D'` for a map `D'` killing the kernel of the difference of
restrictions, as soon as the edges `e j` meet every orbit: `D'` is the difference of restrictions
to one edge `e j` in each orbit. -/
private theorem exists_treeTwoStepVertex_eq_one_add
    (he : Function.Surjective fun j ↦ (Quotient.mk'' (e j) : orbitRel.Quotient G E)) :
    ∃ g : orbitRel.Quotient G E → κ,
      ∃ D' : (∀ i, groupCohomology (res (stabilizer G (v i)).subtype M) n) →ₗ[k]
        ∀ q, groupCohomology (res (stabilizer G (e (g q))).subtype M) n,
      ∃ H, M.treeTwoStepVertex s t n hv = 1 + H ∘ₗ D' ∧
        LinearMap.ker (M.stabilizerDiff n hσ hτ) ≤ LinearMap.ker D' := by
  obtain ⟨g, hg⟩ := he.hasRightInverse
  have hb : Function.Bijective fun q ↦ (Quotient.mk'' (e (g q)) : orbitRel.Quotient G E) :=
    (funext hg : _ = id) ▸ Function.bijective_id
  refine ⟨g, _, _, M.treeTwoStepVertex_eq_one_add s t n hv hb (fun q ↦ hσ (g q))
    fun q ↦ hτ (g q), fun z hz ↦ LinearMap.mem_ker.2 (funext fun q ↦ ?_)⟩
  have h := congrFun (LinearMap.mem_ker.1 hz) (g q)
  rw [Rep.stabilizerDiff_apply] at h ⊢
  exact h

include hst in
/-- The edge operator is `1 + D' ∘ H` for a map `D'` with image in that of the difference of
restrictions, whatever the family `v` of vertices: `D'` starts from `Hⁿ(G, Homₖ(k[V], M))`, before
Shapiro's lemma on the vertex orbits. -/
private theorem exists_treeTwoStepEdge_eq_one_add :
    ∃ (D' : groupCohomology ((Rep.ihom (Rep.ofMulAction k G V)).obj M) n →ₗ[k]
        ∀ j, groupCohomology (res (stabilizer G (e j)).subtype M) n) (H : _ →ₗ[k] _),
      M.treeTwoStepEdge s t n he = 1 + D' ∘ₗ H ∧
        LinearMap.range D' ≤ LinearMap.range (M.stabilizerDiff n hσ hτ) := by
  let Φ := M.groupCohomologyIhomOfMulActionEquiv he n
  refine ⟨Φ.toLinearMap ∘ₗ
      (map (MonoidHom.id G) ((MonoidalClosed.pre (graphBoundary k s t)).app M) n).hom,
    (map (MonoidHom.id G) ((MonoidalClosed.pre (graphTwoStepHomotopy k s t)).app M) n).hom ∘ₗ
      Φ.symm.toLinearMap, LinearMap.ext fun z ↦ ?_, ?_⟩
  · obtain ⟨y, rfl⟩ := Φ.surjective z
    rw [Rep.treeTwoStepEdge_groupCohomologyIhomOfMulActionEquiv, LinearMap.add_apply,
      one_apply_eq_self, graphTwoStepEdge_eq_id_add k s t hst]
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply]
    rw [← map_add]
    -- `map_pre_id_add_comp` is used as a term, for the same reason as `map_id_comp` above.
    exact congrArg Φ (ConcreteCategory.congr_hom (map_pre_id_add_comp _ _ M n) y)
  · rintro _ ⟨y, rfl⟩
    exact ⟨_, funext fun j ↦ (M.stabilizerDiff_map_stabilizerEvalHom n hσ hτ y j).trans
      (M.groupCohomologyIhomOfMulActionEquiv_apply he n _ j).symm⟩

/-- For a polynomial `f` vanishing at `1`, the kernel of the difference of restrictions is killed
by `f` of the vertex operator, an instance of `LinearMap.ker_le_ker_aeval_one_add_comp`. The edges
`e j` only need to meet every orbit. For a tree this kernel is the image of `Hⁿ(G, M)`
(`Rep.exact_resStabilizers_stabilizerDiff`). -/
theorem _root_.Rep.ker_stabilizerDiff_le_ker_aeval
    (he : Function.Surjective fun j ↦ (Quotient.mk'' (e j) : orbitRel.Quotient G E))
    {f : k[X]} (hf : f.eval 1 = 0) :
    LinearMap.ker (M.stabilizerDiff n hσ hτ) ≤
      LinearMap.ker (aeval (M.treeTwoStepVertex s t n hv) f) := by
  obtain ⟨_, _, _, hT, hD⟩ := exists_treeTwoStepVertex_eq_one_add M s t n hv hσ hτ he
  exact hT ▸ hD.trans (LinearMap.ker_le_ker_aeval_one_add_comp _ _ hf)

include hst in
/-- For a polynomial `f` vanishing at `1`, the image of `f` of the edge operator lies in the image
of the difference of restrictions, an instance of `LinearMap.range_aeval_one_add_comp_le`. The
family `v` only needs to contain the endpoints of the edges `e j`. For a tree, and one vertex `v i`
in each orbit, this image is the kernel of the connecting map to `Hⁿ⁺¹(G, M)`
(`Rep.exact_stabilizerDiff_treeδ`). -/
theorem _root_.Rep.range_aeval_le_range_stabilizerDiff {f : k[X]} (hf : f.eval 1 = 0) :
    LinearMap.range (aeval (M.treeTwoStepEdge s t n he) f) ≤
      LinearMap.range (M.stabilizerDiff n hσ hτ) := by
  obtain ⟨_, _, hT, hD⟩ := exists_treeTwoStepEdge_eq_one_add M s t n he hσ hτ hst
  exact hT ▸ (LinearMap.range_aeval_one_add_comp_le _ _ hf).trans hD

/-- **A power of the normalized vertex operator minus one kills the kernel of `D`.** For a scalar
`c` with `(c - 1)ᵐ = 0`, the kernel of the difference of restrictions `D` is killed by
`(c • F - 1)ᵐ` for the vertex operator `F`. The edges `e j` only need to meet every orbit. For a
tree this kernel is the image of `Hⁿ(G, M)` (`Rep.exact_resStabilizers_stabilizerDiff`), so these
terms vanish once `c • F - 1` is inverted. -/
theorem _root_.Rep.ker_stabilizerDiff_le_ker_smul_sub_one_pow
    (he : Function.Surjective fun j ↦ (Quotient.mk'' (e j) : orbitRel.Quotient G E))
    {c : k} {m : ℕ} (hc : (c - 1) ^ m = 0) :
    LinearMap.ker (M.stabilizerDiff n hσ hτ) ≤
      LinearMap.ker ((c • M.treeTwoStepVertex s t n hv - 1) ^ m) := by
  obtain ⟨_, _, _, hT, hD⟩ := exists_treeTwoStepVertex_eq_one_add M s t n hv hσ hτ he
  exact hT ▸ hD.trans (LinearMap.ker_le_ker_smul_one_add_comp_sub_one_pow _ _ hc)

include hst in
/-- **The image of a power of the normalized edge operator minus one lies in the image of `D`.**
For a scalar `c` with `(c - 1)ᵐ = 0`, the image of `(c • ℰ - 1)ᵐ` for the edge operator `ℰ` lies in
the image of the difference of restrictions `D`. The family `v` only needs to contain the endpoints
of the edges `e j`. For a tree, and one vertex `v i` in each orbit, this image is the kernel of the
connecting map to `Hⁿ⁺¹(G, M)` (`Rep.exact_stabilizerDiff_treeδ`), so `Rep.treeδ` vanishes on it
and `D` becomes surjective once `c • ℰ - 1` is inverted. -/
theorem _root_.Rep.range_smul_sub_one_pow_le_range_stabilizerDiff {c : k} {m : ℕ}
    (hc : (c - 1) ^ m = 0) :
    LinearMap.range ((c • M.treeTwoStepEdge s t n he - 1) ^ m) ≤
      LinearMap.range (M.stabilizerDiff n hσ hτ) := by
  obtain ⟨_, _, hT, hD⟩ := exists_treeTwoStepEdge_eq_one_add M s t n he hσ hτ hst
  exact hT ▸ (LinearMap.range_smul_one_add_comp_sub_one_pow_le _ _ hc).trans hD

end Operators

end TauCeti.groupCohomology
