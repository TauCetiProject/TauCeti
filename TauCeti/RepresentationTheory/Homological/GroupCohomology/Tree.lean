/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Augmentation.Basic
public import TauCeti.RepresentationTheory.Homological.GroupCohomology.Orbits
import Mathlib.LinearAlgebra.LeftExact
import TauCeti.RepresentationTheory.Homological.GroupCohomology.Functoriality

/-!
# The cohomology exact sequence of a group acting on a tree

Let a group `G` act on a set `V` of vertices and a set `E` of oriented edges, with equivariant
source and target maps `s t : E →[G] V`. Its oriented chains form the augmented complex of
permutation representations
`k[E] ⟶ k[V] ⟶ k`, `[e] ↦ [t e] - [s e]`, `[v] ↦ 1`
(`TauCeti.graphChainComplex`). When this complex is short exact, as it is for the oriented edges
of a tree on which `G` acts without inversions, applying `Homₖ(-, M)` gives, for every
representation `M`, the short exact sequence of coefficients
`0 ⟶ M ⟶ Homₖ(k[V], M) ⟶ Homₖ(k[E], M) ⟶ 0` (`TauCeti.graphCochainComplex_shortExact`): the
`k`-dual of a sequence ending in the free module `k` stays exact. Its long exact cohomology
sequence, read through Shapiro's lemma on each orbit
(`Rep.groupCohomologyIhomOfMulActionEquiv`), is the Mayer–Vietoris sequence of the tree of
groups formed by the stabilizers:
$$⋯ → Hⁿ(G, M) → ∏_i Hⁿ(G_{v_i}, M) → ∏_j Hⁿ(G_{e_j}, M) → Hⁿ⁺¹(G, M) → ⋯.$$
Here `v i` runs over one vertex in each orbit and `e j` over one edge in each orbit, and the
endpoints of every `e j` are among the `v i`: `s (e j) = v (σ j)` and `t (e j) = v (τ j)`. The
first map restricts to the vertex stabilizers (`TauCeti.groupCohomology.resStabilizers`), the
second sends `z` to `res (z (τ j)) - res (z (σ j))` on the edge stabilizer
(`TauCeti.groupCohomology.stabilizerDiff`), and the third is the connecting map
(`TauCeti.groupCohomology.treeδ`). The sequence is exact at every term
(`TauCeti.groupCohomology.exact_resStabilizers_stabilizerDiff`,
`TauCeti.groupCohomology.exact_stabilizerDiff_treeδ`,
`TauCeti.groupCohomology.exact_treeδ_resStabilizers`), in every degree and for every
coefficient ring. Short exactness of the oriented chain complex is a hypothesis throughout; it
is where the tree enters. Representatives whose edges end at vertex representatives exist when
the quotient graph is itself a tree (lift it to a subtree of representatives); quotients with
cycles, such as those of HNN extensions, are not covered by this formulation.

For a segment as quotient, with two vertex orbits represented by the endpoints of one edge `e`,
this is the Lyndon sequence
`⋯ → Hⁿ(G, M) → Hⁿ(G_{s e}, M) × Hⁿ(G_{t e}, M) → Hⁿ(G_e, M) → Hⁿ⁺¹(G, M) → ⋯`
of the amalgam `G_{s e} ∗_{G_e} G_{t e}` (compare `TauCeti.GTree.amalgamEquiv`), whose
low-degree part is `TauCeti.groupCohomology.exact_pushoutIδ_pushoutIRes₁`. The oriented chain
complex used here is the equivariant form of `TauCeti.SerreGraph.incidenceBoundary` on an
orientation.

## Main definitions

* `TauCeti.graphBoundary`: the boundary `k[E] ⟶ k[V]`, `[e] ↦ [t e] - [s e]`.
* `TauCeti.graphChainComplex`: the augmented oriented chain complex `k[E] ⟶ k[V] ⟶ k`.
* `TauCeti.constCochain`: the constant cochains `M ⟶ Homₖ(k[V], M)`, `m ↦ (x ↦ ε(x) • m)`.
* `TauCeti.graphCochainComplex`: the coefficient sequence
  `M ⟶ Homₖ(k[V], M) ⟶ Homₖ(k[E], M)`.
* `TauCeti.groupCohomology.resStabilizers`, `TauCeti.groupCohomology.stabilizerDiff` and
  `TauCeti.groupCohomology.treeδ`: the maps of the Mayer–Vietoris sequence.

## Main results

* `TauCeti.graphCochainComplex_shortExact`: the coefficient sequence is short exact when the
  chain complex is.
* `Rep.groupCohomologyIhomOfMulActionEquiv_map_constCochain` and
  `Rep.groupCohomologyIhomOfMulActionEquiv_map_pre_graphBoundary`: through Shapiro's lemma, the
  maps of the coefficient sequence induce restriction and the difference of restrictions.
* `TauCeti.groupCohomology.exact_resStabilizers_stabilizerDiff`,
  `TauCeti.groupCohomology.exact_stabilizerDiff_treeδ` and
  `TauCeti.groupCohomology.exact_treeδ_resStabilizers`: exactness of the Mayer–Vietoris
  sequence.

## References

* J.-P. Serre, *Trees*, Springer, 1980, Chapter II, §2.8 (the cohomology exact sequence of a
  tree of groups).
* F. Calegari and D. Geraghty, *Modularity lifting beyond the Taylor–Wiles method*, Invent.
  Math. 211 (2018), proof of Lemma 9.6 (the Lyndon sequence of an `S`-arithmetic amalgam).
-/

public section

noncomputable section

open CategoryTheory Limits MonoidalCategory _root_.MulAction _root_.Rep

namespace TauCeti

universe u

variable (k : Type u) [CommRing k] {G : Type u} [Group G] {V E : Type u}
  [MulAction G V] [MulAction G E]

/-- The boundary map `k[E] ⟶ k[V]`, `[e] ↦ [t e] - [s e]`, of the oriented chains of a `G`-graph
with source and target maps `s t : E →[G] V`. -/
def graphBoundary (s t : E →[G] V) : Rep.ofMulAction k G E ⟶ Rep.ofMulAction k G V :=
  (t.toRepRes (φ := MonoidHom.id G) : Rep.ofMulAction k G E ⟶ Rep.ofMulAction k G V) -
    s.toRepRes (φ := MonoidHom.id G)

/-- The boundary of an edge is its target minus its source. -/
@[simp]
theorem graphBoundary_hom_single (s t : E →[G] V) (e : E) (r : k) :
    (graphBoundary k s t).hom (MonoidAlgebra.single e r) =
      MonoidAlgebra.single (t e) r - MonoidAlgebra.single (s e) r :=
  congrArg₂ (· - ·) (t.toRepRes_hom_single (φ := MonoidHom.id G) e r)
    (s.toRepRes_hom_single (φ := MonoidHom.id G) e r)

/-- Boundaries have total coefficient zero. -/
theorem sumCoords_graphBoundary (s t : E →[G] V) (x : MonoidAlgebra k E) :
    (MonoidAlgebra.basis V k).sumCoords ((graphBoundary k s t).hom x) = 0 := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => simp [map_add, hx, hy]
  | single e r =>
    rw [graphBoundary_hom_single, map_sub]
    simp

/-- The augmented oriented chain complex `k[E] ⟶ k[V] ⟶ k` of a `G`-graph, made of the boundary
`TauCeti.graphBoundary` and the augmentation `TauCeti.permutationAugmentation`. For the oriented
edges of a tree (one orientation of each geometric edge, preserved by `G`) it is short exact.

The body is exposed so that the terms of this short complex are the permutation representations
definitionally, as the statements of its maps require. -/
@[expose] def graphChainComplex (s t : E →[G] V) : ShortComplex (Rep k G) :=
  ShortComplex.mk (graphBoundary k s t) (permutationAugmentation k G V) <|
    Rep.hom_ext <| Representation.IntertwiningMap.ext <| LinearMap.ext fun x ↦
      (permutationAugmentation_apply k G V _).trans (sumCoords_graphBoundary k s t x)

@[simp]
theorem graphChainComplex_f (s t : E →[G] V) : (graphChainComplex k s t).f = graphBoundary k s t :=
  (rfl)

@[simp]
theorem graphChainComplex_g (s t : E →[G] V) :
    (graphChainComplex k s t).g = permutationAugmentation k G V :=
  (rfl)

variable (V) in
/-- The constant cochains `M ⟶ Homₖ(k[V], M)`, sending `m` to `x ↦ ε(x) • m` where `ε` is the
augmentation; on basis vectors, `m` goes to the cochain with value `m` at every vertex. -/
def constCochain (M : Rep.{u} k G) : M ⟶ (Rep.ihom (Rep.ofMulAction k G V)).obj M :=
  Rep.ofHom <| LinearMap.intertwiningMap_of_isIntertwiningMap _ _
    (LinearMap.smulRightₗ (MonoidAlgebra.basis V k).sumCoords) fun g m ↦ by
      refine LinearMap.ext fun x ↦ ?_
      -- Evaluate both sides of the intertwining identity at `x`, through the action of `G` on
      -- the internal hom by conjugation.
      change (MonoidAlgebra.basis V k).sumCoords x • M.ρ g m =
        M.ρ g ((MonoidAlgebra.basis V k).sumCoords (Representation.ofMulAction k G V g⁻¹ x) • m)
      rw [sumCoords_basis_ofMulAction, map_smul]

variable (V) in
@[simp]
theorem constCochain_hom_apply (M : Rep.{u} k G) (m : M) (x : MonoidAlgebra k V) :
    DFunLike.coe (F := MonoidAlgebra k V →ₗ[k] M) ((constCochain k V M).hom m) x =
      (MonoidAlgebra.basis V k).sumCoords x • m :=
  (rfl)

/-- The coefficient sequence `M ⟶ Homₖ(k[V], M) ⟶ Homₖ(k[E], M)` of a `G`-graph: the constant
cochains followed by precomposition with the boundary `TauCeti.graphBoundary`. It is the
`k`-dual of `TauCeti.graphChainComplex`, with `Homₖ(k, M) = M`.

The body is exposed so that the terms of this short complex are the internal homs
definitionally, which the connecting maps of its cohomology sequence
(`TauCeti.groupCohomology.treeδ`) need in order to be composed with Shapiro's lemma. -/
@[expose] def graphCochainComplex (s t : E →[G] V) (M : Rep.{u} k G) : ShortComplex (Rep k G) :=
  ShortComplex.mk (constCochain k V M) ((MonoidalClosed.pre (graphBoundary k s t)).app M) <| by
    refine Rep.hom_ext <| Representation.IntertwiningMap.ext <| LinearMap.ext fun m ↦
      LinearMap.ext fun x ↦ ?_
    -- Read the composite at `m` and `x` as an element of `M`, so that `Rep.pre_app_hom_apply`
    -- applies.
    change DFunLike.coe (F := MonoidAlgebra k E →ₗ[k] M)
      (((MonoidalClosed.pre (graphBoundary k s t)).app M).hom ((constCochain k V M).hom m)) x = 0
    exact (Rep.pre_app_hom_apply _ M _ x).trans <| (constCochain_hom_apply k V M m _).trans <| by
      rw [sumCoords_graphBoundary, zero_smul]

@[simp]
theorem graphCochainComplex_f (s t : E →[G] V) (M : Rep.{u} k G) :
    (graphCochainComplex k s t M).f = constCochain k V M :=
  (rfl)

@[simp]
theorem graphCochainComplex_g (s t : E →[G] V) (M : Rep.{u} k G) :
    (graphCochainComplex k s t M).g = (MonoidalClosed.pre (graphBoundary k s t)).app M :=
  (rfl)

/-- If the oriented chain complex of a `G`-graph is short exact, so is its coefficient sequence
`0 ⟶ M ⟶ Homₖ(k[V], M) ⟶ Homₖ(k[E], M) ⟶ 0`, for every representation `M`. The underlying
sequence of `k`-modules splits because it ends in the free module `k`, so it stays exact under
`Homₖ(-, M)`. -/
theorem graphCochainComplex_shortExact {s t : E →[G] V} (h : (graphChainComplex k s t).ShortExact)
    (M : Rep.{u} k G) : (graphCochainComplex k s t M).ShortExact := by
  -- The chain complex, read on underlying linear maps.
  let d : MonoidAlgebra k E →ₗ[k] MonoidAlgebra k V := (graphBoundary k s t).hom.toLinearMap
  let ε : MonoidAlgebra k V →ₗ[k] k := (MonoidAlgebra.basis V k).sumCoords
  have hε : ⇑(permutationAugmentation k G V).hom = ε :=
    funext (permutationAugmentation_apply k G V)
  have hexact : Function.Exact d ε := hε ▸ (Rep.exact_iff_function_exact _).1 h.exact
  have hinj : Function.Injective d := (Rep.mono_iff_injective _).1 h.mono_f
  have hsurj : Function.Surjective ε := hε ▸ (Rep.epi_iff_surjective _).1 h.epi_g
  obtain ⟨x₀, hx₀⟩ := hsurj 1
  -- The boundary has a `k`-linear retraction, since the augmentation has a section.
  obtain ⟨r, hr⟩ : ∃ r : MonoidAlgebra k V →ₗ[k] MonoidAlgebra k E, r ∘ₗ d = LinearMap.id :=
    ((hexact.split_tfae hinj hsurj).out 1 2).1
      (show ∃ l, ε ∘ₗ l = LinearMap.id from
        ⟨LinearMap.toSpanSingleton k _ x₀, LinearMap.ext_ring (by simpa using hx₀)⟩)
  refine
    { exact := (Rep.exact_iff_function_exact _).2 fun (ℓ : MonoidAlgebra k V →ₗ[k] M) ↦
        ⟨fun hℓ ↦ ?_, ?_⟩
      mono_f := (Rep.mono_iff_injective _).2 fun (m m' : M) hm ↦ ?_
      epi_g := (Rep.epi_iff_surjective _).2 fun (ℓ : MonoidAlgebra k E →ₗ[k] M) ↦
        ⟨ℓ ∘ₗ r, ?_⟩ }
  · -- A cochain killed by the boundary factors through the augmentation.
    have hd : LinearMap.lcomp k M d ℓ = 0 := LinearMap.ext fun x ↦
      (Rep.pre_app_hom_apply (graphBoundary k s t) M ℓ x).symm.trans
        (LinearMap.congr_fun hℓ x)
    obtain ⟨y, hy⟩ := (LinearMap.exact_lcomp_of_exact_of_surjective M hexact hsurj ℓ).1 hd
    refine ⟨y 1, LinearMap.ext fun x ↦ (constCochain_hom_apply k V M (y 1) x).trans ?_⟩
    rw [← map_smul, smul_eq_mul, mul_one]
    exact LinearMap.congr_fun hy x
  · rintro ⟨m, rfl⟩
    exact congrArg (fun F ↦ F.hom m) (graphCochainComplex k s t M).zero
  · have := congrArg (fun F : MonoidAlgebra k V →ₗ[k] M ↦ F x₀) hm
    have hx : (MonoidAlgebra.basis V k).sumCoords x₀ = 1 := hx₀
    have h₁ := (constCochain_hom_apply k V M m x₀).trans (by rw [hx, one_smul])
    have h₂ := (constCochain_hom_apply k V M m' x₀).trans (by rw [hx, one_smul])
    exact h₁.symm.trans (this.trans h₂)
  · refine LinearMap.ext fun x ↦ (Rep.pre_app_hom_apply (graphBoundary k s t) M _ x).trans ?_
    exact congrArg ℓ (LinearMap.congr_fun hr x)

/-- Precomposition with the boundary is the difference of the precompositions with the target and
source maps. -/
theorem pre_graphBoundary_app (s t : E →[G] V) (M : Rep.{u} k G) :
    (MonoidalClosed.pre (graphBoundary k s t)).app M =
      (MonoidalClosed.pre (t.toRepRes (φ := MonoidHom.id G) :
          Rep.ofMulAction k G E ⟶ Rep.ofMulAction k G V)).app M -
        (MonoidalClosed.pre (s.toRepRes (φ := MonoidHom.id G) :
          Rep.ofMulAction k G E ⟶ Rep.ofMulAction k G V)).app M := by
  refine Rep.hom_ext <| Representation.IntertwiningMap.ext <|
    LinearMap.ext fun (ℓ : MonoidAlgebra k V →ₗ[k] M) ↦ LinearMap.ext fun x ↦ ?_
  -- Read both sides at `ℓ` and `x` as elements of `M`, so that `Rep.pre_app_hom_apply` applies.
  change DFunLike.coe (F := MonoidAlgebra k E →ₗ[k] M)
      (((MonoidalClosed.pre (graphBoundary k s t)).app M).hom ℓ) x =
    DFunLike.coe (F := MonoidAlgebra k E →ₗ[k] M) (((MonoidalClosed.pre
      (t.toRepRes (φ := MonoidHom.id G) : Rep.ofMulAction k G E ⟶ Rep.ofMulAction k G V)).app M).hom
        ℓ) x -
    DFunLike.coe (F := MonoidAlgebra k E →ₗ[k] M) (((MonoidalClosed.pre
      (s.toRepRes (φ := MonoidHom.id G) : Rep.ofMulAction k G E ⟶ Rep.ofMulAction k G V)).app M).hom
        ℓ) x
  rw [Rep.pre_app_hom_apply, Rep.pre_app_hom_apply, Rep.pre_app_hom_apply, ← map_sub]
  (rfl)

/-- An equivariant map sends a point to a point whose stabilizer contains the stabilizer of the
first. -/
theorem _root_.MulActionHom.stabilizer_le_of_apply_eq {X Y : Type*} [MulAction G X]
    [MulAction G Y] (f : X →[G] Y) {x : X} {y : Y} (h : f x = y) :
    stabilizer G x ≤ stabilizer G y :=
  fun g hg ↦ by rw [mem_stabilizer_iff, ← h, ← map_smul, mem_stabilizer_iff.mp hg]

end TauCeti

namespace TauCeti.groupCohomology

open _root_.groupCohomology

universe u

variable {k : Type u} [CommRing k] {G : Type u} [Group G] {V E : Type u}
  [MulAction G V] [MulAction G E] {s t : E →[G] V} (M : Rep.{u} k G)

variable {ι κ : Type u} (v : ι → V) (n : ℕ)

/-- The restrictions `Hⁿ(G, M) → ∏ᵢ Hⁿ(G_{v i}, M)` to the stabilizers of a family of points. -/
def resStabilizers :
    groupCohomology M n →ₗ[k] ∀ i, groupCohomology (res (stabilizer G (v i)).subtype M) n :=
  LinearMap.pi fun i ↦
    (map (stabilizer G (v i)).subtype (𝟙 (res (stabilizer G (v i)).subtype M)) n).hom

@[simp]
theorem resStabilizers_apply (x : groupCohomology M n) (i : ι) :
    resStabilizers M v n x i =
      map (stabilizer G (v i)).subtype (𝟙 (res (stabilizer G (v i)).subtype M)) n x :=
  (rfl)

variable {v} {e : κ → E} {σ τ : κ → ι} (hσ : ∀ j, s (e j) = v (σ j)) (hτ : ∀ j, t (e j) = v (τ j))

/-- The difference of restrictions `∏ᵢ Hⁿ(G_{v i}, M) → ∏ⱼ Hⁿ(G_{e j}, M)`, sending `z` to
`res (z (τ j)) - res (z (σ j))` on the stabilizer of `e j`, whose source and target are
`v (σ j)` and `v (τ j)`. -/
def stabilizerDiff :
    (∀ i, groupCohomology (res (stabilizer G (v i)).subtype M) n) →ₗ[k]
      ∀ j, groupCohomology (res (stabilizer G (e j)).subtype M) n :=
  LinearMap.pi fun j ↦
    (map (Subgroup.inclusion (t.stabilizer_le_of_apply_eq (hτ j)))
        (𝟙 (res (stabilizer G (e j)).subtype M)) n).hom ∘ₗ LinearMap.proj (τ j) -
      (map (Subgroup.inclusion (s.stabilizer_le_of_apply_eq (hσ j)))
        (𝟙 (res (stabilizer G (e j)).subtype M)) n).hom ∘ₗ LinearMap.proj (σ j)

@[simp]
theorem stabilizerDiff_apply (z : ∀ i, groupCohomology (res (stabilizer G (v i)).subtype M) n)
    (j : κ) :
    stabilizerDiff M n hσ hτ z j =
      map (Subgroup.inclusion (t.stabilizer_le_of_apply_eq (hτ j)))
          (𝟙 (res (stabilizer G (e j)).subtype M)) n (z (τ j)) -
        map (Subgroup.inclusion (s.stabilizer_le_of_apply_eq (hσ j)))
          (𝟙 (res (stabilizer G (e j)).subtype M)) n (z (σ j)) :=
  (rfl)

variable (h : (graphChainComplex k s t).ShortExact)
  (hv : Function.Bijective fun i ↦ (Quotient.mk'' (v i) : orbitRel.Quotient G V))
  (he : Function.Bijective fun j ↦ (Quotient.mk'' (e j) : orbitRel.Quotient G E))

/-- The connecting map `∏ⱼ Hⁿ(G_{e j}, M) → Hⁿ⁺¹(G, M)` of the cohomology sequence of a `G`-graph
with short exact oriented chain complex: the connecting map of the coefficient sequence
`TauCeti.graphCochainComplex`, read through Shapiro's lemma on the edge orbits. -/
def treeδ : (∀ j, groupCohomology (res (stabilizer G (e j)).subtype M) n) →ₗ[k]
    groupCohomology M (n + 1) :=
  (δ (graphCochainComplex_shortExact k h M) n (n + 1) rfl).hom ∘ₗ
    (M.groupCohomologyIhomOfMulActionEquiv he n).symm.toLinearMap

include hv in
/-- Through Shapiro's lemma on the vertex orbits, the constant cochains induce the restrictions to
the vertex stabilizers. -/
theorem _root_.Rep.groupCohomologyIhomOfMulActionEquiv_map_constCochain (x : groupCohomology M n) :
    M.groupCohomologyIhomOfMulActionEquiv hv n (map (MonoidHom.id G) (constCochain k V M) n x) =
      resStabilizers M v n x := by
  funext i
  rw [Rep.groupCohomologyIhomOfMulActionEquiv_apply, resStabilizers_apply]
  have hc : map (MonoidHom.id G) (constCochain k V M) n ≫
      map (stabilizer G (v i)).subtype (stabilizerEvalHom (v i) M) n =
        map (stabilizer G (v i)).subtype (𝟙 (res (stabilizer G (v i)).subtype M)) n := by
    rw [← map_comp]
    refine map_congr (MonoidHom.id_comp _) (LinearMap.ext fun (m : M) ↦ ?_) n
    -- The composite of coefficient maps, read at `m` as an element of `M`.
    change (stabilizerEvalHom (v i) M).hom ((constCochain k V M).hom m) = m
    refine (stabilizerEvalHom_hom_apply (v i) M ((constCochain k V M).hom m)).trans ?_
    refine (constCochain_hom_apply k V M m (MonoidAlgebra.single (v i) 1)).trans ?_
    simp
  exact congrArg (fun f ↦ f.hom x) hc

include hv he in
/-- Through Shapiro's lemma on the vertex and edge orbits, precomposition with the boundary
induces the difference of restrictions `TauCeti.groupCohomology.stabilizerDiff`. -/
theorem _root_.Rep.groupCohomologyIhomOfMulActionEquiv_map_pre_graphBoundary
    (z : groupCohomology ((Rep.ihom (Rep.ofMulAction k G V)).obj M) n) :
    M.groupCohomologyIhomOfMulActionEquiv he n
        (map (MonoidHom.id G) ((MonoidalClosed.pre (graphBoundary k s t)).app M) n z) =
      stabilizerDiff M n hσ hτ (M.groupCohomologyIhomOfMulActionEquiv hv n z) := by
  -- Precomposition with an endpoint map, read at the representative edges.
  have key (f : E →[G] V) {c : κ → ι} (hc : ∀ j, f (e j) = v (c j)) (j : κ) :
      map (stabilizer G (e j)).subtype (stabilizerEvalHom (e j) M) n
          (map (MonoidHom.id G) ((MonoidalClosed.pre (f.toRepRes (φ := MonoidHom.id G) :
            Rep.ofMulAction k G E ⟶ Rep.ofMulAction k G V)).app M) n z) =
        map (Subgroup.inclusion (f.stabilizer_le_of_apply_eq (hc j)))
          (𝟙 (res (stabilizer G (e j)).subtype M)) n
          (M.groupCohomologyIhomOfMulActionEquiv hv n z (c j)) := by
    let F := (MonoidalClosed.pre (f.toRepRes (φ := MonoidHom.id G) :
      Rep.ofMulAction k G E ⟶ Rep.ofMulAction k G V)).app M
    have hF (ℓ : MonoidAlgebra k V →ₗ[k] M) :
        DFunLike.coe (F := MonoidAlgebra k E →ₗ[k] M) (F.hom ℓ) (MonoidAlgebra.single (e j) 1) =
          ℓ (MonoidAlgebra.single (v (c j)) 1) := by
      have h₁ := Rep.pre_app_hom_apply (f.toRepRes (φ := MonoidHom.id G) :
        Rep.ofMulAction k G E ⟶ Rep.ofMulAction k G V) M ℓ (MonoidAlgebra.single (e j) 1)
      have h₂ : (f.toRepRes (k := k) (φ := MonoidHom.id G)).hom (MonoidAlgebra.single (e j) 1) =
          MonoidAlgebra.single (v (c j)) 1 :=
        (f.toRepRes_hom_single (φ := MonoidHom.id G) (e j) 1).trans
          (congrArg (MonoidAlgebra.single · 1) (hc j))
      exact h₁.trans (congrArg ℓ h₂)
    have hcomp := map_comp_map_stabilizerEvalHom (X := E) (Y := V) (M := M) F (x := e j)
      (y := v (c j)) hF (f.stabilizer_le_of_apply_eq (hc j)) n
    rw [Rep.groupCohomologyIhomOfMulActionEquiv_apply]
    exact congrArg (fun φ ↦ φ.hom z) hcomp
  funext j
  rw [Rep.groupCohomologyIhomOfMulActionEquiv_apply, stabilizerDiff_apply, ← key t hτ,
    ← key s hσ, pre_graphBoundary_app, ← map_sub]
  congr 1
  exact congrArg (fun φ ↦ φ.hom z) ((functor k G n).map_sub (f := (MonoidalClosed.pre
    (t.toRepRes (φ := MonoidHom.id G) : Rep.ofMulAction k G E ⟶ Rep.ofMulAction k G V)).app M)
    (g := (MonoidalClosed.pre (s.toRepRes (φ := MonoidHom.id G) :
      Rep.ofMulAction k G E ⟶ Rep.ofMulAction k G V)).app M))

theorem treeδ_apply (z : ∀ j, groupCohomology (res (stabilizer G (e j)).subtype M) n) :
    treeδ M n h he z = δ (graphCochainComplex_shortExact k h M) n (n + 1) rfl
      ((M.groupCohomologyIhomOfMulActionEquiv he n).symm z) :=
  (rfl)

include h hv he in
/-- The Mayer–Vietoris sequence of a `G`-graph with short exact oriented chain complex is exact at
the vertex term `∏ᵢ Hⁿ(G_{v i}, M)`. -/
theorem exact_resStabilizers_stabilizerDiff :
    Function.Exact (resStabilizers M v n) (stabilizerDiff M n hσ hτ) := by
  have top := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1
    (mapShortComplex₂_exact (graphCochainComplex_shortExact k h M) n)
  refine Function.Exact.of_ladder_linearEquiv_of_exact (e₁ := LinearEquiv.refl k _)
    (e₂ := M.groupCohomologyIhomOfMulActionEquiv hv n)
    (e₃ := M.groupCohomologyIhomOfMulActionEquiv he n) ?_ ?_ top
  · exact LinearMap.ext fun x ↦
      (Rep.groupCohomologyIhomOfMulActionEquiv_map_constCochain M n hv x).symm
  · exact LinearMap.ext fun z ↦
      (Rep.groupCohomologyIhomOfMulActionEquiv_map_pre_graphBoundary M n hσ hτ hv he z).symm

include hv in
/-- The Mayer–Vietoris sequence of a `G`-graph with short exact oriented chain complex is exact at
the edge term `∏ⱼ Hⁿ(G_{e j}, M)`. -/
theorem exact_stabilizerDiff_treeδ :
    Function.Exact (stabilizerDiff M n hσ hτ) (treeδ M n h he) := by
  have top := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1
    (mapShortComplex₃_exact (graphCochainComplex_shortExact k h M) (rfl : n + 1 = n + 1))
  refine Function.Exact.of_ladder_linearEquiv_of_exact
    (e₁ := M.groupCohomologyIhomOfMulActionEquiv hv n)
    (e₂ := M.groupCohomologyIhomOfMulActionEquiv he n) (e₃ := LinearEquiv.refl k _) ?_ ?_ top
  · exact LinearMap.ext fun z ↦
      (Rep.groupCohomologyIhomOfMulActionEquiv_map_pre_graphBoundary M n hσ hτ hv he z).symm
  · exact LinearMap.ext fun z ↦ (treeδ_apply M n h he _).trans
      (congrArg _ (LinearEquiv.symm_apply_apply _ z))

include hv in
/-- The Mayer–Vietoris sequence of a `G`-graph with short exact oriented chain complex is exact at
`Hⁿ⁺¹(G, M)`. -/
theorem exact_treeδ_resStabilizers :
    Function.Exact (treeδ M n h he) (resStabilizers M v (n + 1)) := by
  have top := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1
    (mapShortComplex₁_exact (graphCochainComplex_shortExact k h M) (rfl : n + 1 = n + 1))
  refine Function.Exact.of_ladder_linearEquiv_of_exact
    (e₁ := M.groupCohomologyIhomOfMulActionEquiv he n) (e₂ := LinearEquiv.refl k _)
    (e₃ := M.groupCohomologyIhomOfMulActionEquiv hv (n + 1)) ?_ ?_ top
  · exact LinearMap.ext fun z ↦ (treeδ_apply M n h he _).trans
      (congrArg _ (LinearEquiv.symm_apply_apply _ z))
  · exact LinearMap.ext fun x ↦
      (Rep.groupCohomologyIhomOfMulActionEquiv_map_constCochain M (n + 1) hv x).symm

end TauCeti.groupCohomology
