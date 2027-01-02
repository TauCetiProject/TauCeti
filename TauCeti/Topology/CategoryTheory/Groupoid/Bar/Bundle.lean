/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.PartitionOfUnity
public import TauCeti.Topology.Algebra.GroupAction.CharacterAverage
public import TauCeti.Topology.CategoryTheory.Groupoid.Bar.Orbit
public import TauCeti.Topology.FiberBundle.MapFiber
import Mathlib.Topology.Compactness.Paracompact

/-!
# The torus bar bundle

For a topological group `G`, the fibres `TauCeti.TopologicalBar.BundleFiber G` of the bar
projection `|N (Codiscrete G)| → |N (SingleObj G)|` carry the right action `p · g = g⁻¹ • p`, where
`g⁻¹` acts by left translation of the homogeneous coordinates. With this convention the vertex `x`
of the total space moves to `g⁻¹ * x`, so that `x ↦ x⁻¹` is right-equivariant, and the quotient
`y⁻¹ * x` attached to an arrow `x → y` is unchanged.

Whenever the right-equivariant trivializations of the bar projection cover the base, they are the
atlas of a principal `G`-bundle with contractible total space. If `G` is moreover compact
Hausdorff, then both realizations are normal, Hausdorff and paracompact, so the bundle is
numerable.

The covering condition holds for a compact torus `T`, a topological group with an isomorphism
`e : T ≃ (S¹)^ι` for a finite type `ι`. The action of `T` on the total space is free, and averaging
an extension of each coordinate character of an orbit over `T` gives a `T`-equivariant map to `T`
on an invariant neighbourhood of the orbit
(`TauCeti.exists_trivialization_of_forall_stabilizer_eq_bot`). Since the atlas consists of all
equivariant trivializations, the resulting bundle does not depend on `e`.

The bundle structures are definitions rather than instances, because they depend on the proof that
the charts cover the base.

## Main definitions

* `TauCeti.TopologicalBar.rightMulAction`: the right action on the total space of the bar
  projection.
* `TauCeti.TopologicalBar.BundleFiber`: the fibres of the bar projection, with the right action.
* `TauCeti.TopologicalBar.equivariantCharts`: the right-equivariant trivializations of the bar
  projection.
* `TauCeti.TopologicalBar.fiberBundle`: the bar bundle of a group whose equivariant charts cover
  the base.
* `TauCeti.TopologicalBar.torusFiberBundle`: the bar bundle of a torus.
* `TauCeti.TopologicalBar.BundleFiber.map`, `TauCeti.TopologicalBar.BundleFiber.totalSpaceMap`: the
  maps of fibres and of total spaces induced by a continuous homomorphism.

## Main results

* `TauCeti.TopologicalBar.principalBundle_fiberBundle`: the bar bundle is principal.
* `TauCeti.TopologicalBar.exists_partitionOfUnity_isSubordinate_fiberBundle`: it is numerable for a
  compact Hausdorff group.
* `TauCeti.TopologicalBar.exists_mem_equivariantCharts`: for a torus the equivariant charts cover
  the base. Hence `TauCeti.TopologicalBar.principalBundle_torusFiberBundle` and
  `TauCeti.TopologicalBar.exists_partitionOfUnity_isSubordinate_torusFiberBundle`.
* `TauCeti.TopologicalBar.BundleFiber.map_op_smul`,
  `TauCeti.TopologicalBar.BundleFiber.totalSpaceMap_mk_op_smul`,
  `TauCeti.TopologicalBar.BundleFiber.continuous_totalSpaceMap`: a continuous homomorphism induces
  a continuous equivariant map of bundles.

## References

* J. P. May, *A Concise Course in Algebraic Topology*, Chapter 16, §5, and Chapter 23, §8.
* G. Segal, *Classifying spaces and spectral sequences*, Publ. Math. IHÉS **34** (1968), 105–112,
  §3.
* A. M. Gleason, *Spaces with a compact Lie group of transformations*, Proc. Amer. Math. Soc. **1**
  (1950), 35–43.
-/

public noncomputable section

open Bundle CategoryTheory MulOpposite Set Topology

universe u

namespace TauCeti.TopologicalBar

/-! ### The right action on the total space -/

section RightAction

variable (G : Type u) [Group G] [TopologicalSpace G] [ContinuousConstSMul G G]

-- This action is not an instance: for a topological group, right translation of the homogeneous
-- coordinates is already an action of `Gᵐᵒᵖ` on the total space, and it need not preserve fibres.
/-- The right action `p · g = g⁻¹ • p` of `G` on the total space of the bar projection, as an
action of `Gᵐᵒᵖ`. It restricts to the fibres (`TauCeti.TopologicalBar.BundleFiber.instMulAction`).
-/
@[instance_reducible]
def rightMulAction : MulAction Gᵐᵒᵖ (thinClassifyingSpace (Codiscrete G)) :=
  MulAction.compHom _ (MulEquiv.inv' G).symm.toMonoidHom

variable {G}

/-- The right action of `g` on the total space is left translation by `g⁻¹`. -/
@[simp]
theorem rightMulAction_smul (g : Gᵐᵒᵖ) (p : thinClassifyingSpace (Codiscrete G)) :
    letI := rightMulAction G
    g • p = g.unop⁻¹ • p :=
  (rfl)

end RightAction

/-! ### The fibres and their right action -/

section Fiber

variable (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- The fibres of the bar projection `|N (Codiscrete G)| → |N (SingleObj G)|`. -/
abbrev BundleFiber : thinClassifyingSpace (SingleObj G) → Type u :=
  MapFiber (realizationProjection G)

variable {G}

/-- The right action on the total space preserves the fibres of the bar projection. -/
theorem realizationProjection_rightMulAction_smul (g : Gᵐᵒᵖ)
    (p : thinClassifyingSpace (Codiscrete G)) :
    letI := rightMulAction G
    realizationProjection G (g • p) = realizationProjection G p := by
  rw [rightMulAction_smul]
  exact realizationProjection_smul _ p

/-- The right action on the fibres of the bar projection, `p · g = g⁻¹ • p`. -/
instance BundleFiber.instMulAction (b : thinClassifyingSpace (SingleObj G)) :
    MulAction Gᵐᵒᵖ (BundleFiber G b) :=
  letI := rightMulAction G
  MapFiber.mulAction realizationProjection_rightMulAction_smul b

-- Not a simp lemma: `simp` proves it from `MapFiber.coe_smul` and `rightMulAction_smul`.
/-- The right action of `g` is left translation by `g⁻¹` of the homogeneous coordinates. -/
theorem BundleFiber.coe_smul {b : thinClassifyingSpace (SingleObj G)} (g : Gᵐᵒᵖ)
    (p : BundleFiber G b) : (g • p).val = g.unop⁻¹ • p.val :=
  letI := rightMulAction G
  (MapFiber.coe_smul realizationProjection_rightMulAction_smul g p).trans
    (rightMulAction_smul g p.val)

variable (G)

/-- The total space of the bar bundle of a topological group is contractible. -/
instance BundleFiber.instContractibleSpace :
    ContractibleSpace (TotalSpace G (BundleFiber G)) :=
  (MapFiber.totalSpaceHomeomorph G (realizationProjection G)).contractibleSpace

/-- The right-equivariant trivializations of the bar projection: those whose fibre coordinate
turns the right action `p · g = g⁻¹ • p` into right multiplication. -/
def equivariantCharts : Set (Trivialization G (realizationProjection G)) :=
  {t | ∀ p, realizationProjection G p ∈ t.baseSet → ∀ g : G, (t (g⁻¹ • p)).2 = (t p).2 * g}

variable {G}

theorem mem_equivariantCharts_iff {t : Trivialization G (realizationProjection G)} :
    t ∈ equivariantCharts G ↔
      ∀ p, realizationProjection G p ∈ t.baseSet → ∀ g : G, (t (g⁻¹ • p)).2 = (t p).2 * g :=
  Iff.rfl

end Fiber

/-! ### The principal bundle of a group with enough equivariant charts -/

section Bundle

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- The atlas of all right-equivariant trivializations of the bar projection. -/
private def atlas (h : ∀ b, ∃ t ∈ equivariantCharts G, b ∈ t.baseSet) :
    MapFiber.Atlas G (realizationProjection G) :=
  .ofSet (equivariantCharts G) h

private theorem charts_atlas (h : ∀ b, ∃ t ∈ equivariantCharts G, b ∈ t.baseSet) :
    (atlas h).charts = equivariantCharts G :=
  MapFiber.Atlas.charts_ofSet _ _

/-- **The bar bundle.** If the right-equivariant trivializations of the bar projection cover the
thin classifying space of `G`, then the fibres of the projection form a fibre bundle with model
fibre `G`, whose atlas consists of all these trivializations. -/
@[instance_reducible]
def fiberBundle (h : ∀ b, ∃ t ∈ equivariantCharts G, b ∈ t.baseSet) :
    FiberBundle G (BundleFiber G) :=
  (atlas h).fiberBundle

/-- The trivializations of the bar bundle are exactly the right-equivariant trivializations of the
bar projection. -/
theorem mem_trivializationAtlas_fiberBundle_iff
    (h : ∀ b, ∃ t ∈ equivariantCharts G, b ∈ t.baseSet)
    (φ : Trivialization G (π G (BundleFiber G))) :
    letI := fiberBundle h
    φ ∈ trivializationAtlas G (BundleFiber G) ↔ ∃ t ∈ equivariantCharts G, t.toMapFiber = φ :=
  charts_atlas h ▸ (atlas h).mem_trivializationAtlas_iff φ

/-- **The bar bundle is a principal bundle** for the right action `p · g = g⁻¹ • p`. -/
theorem principalBundle_fiberBundle (h : ∀ b, ∃ t ∈ equivariantCharts G, b ∈ t.baseSet) :
    letI := fiberBundle h
    PrincipalBundle G (BundleFiber G) :=
  letI := rightMulAction G
  (atlas h).principalBundle realizationProjection_rightMulAction_smul fun t ht p hp g ↦
    (congrArg (fun q ↦ (t q).2) (rightMulAction_smul (op g) p)).trans
      (mem_equivariantCharts_iff.mp (charts_atlas h ▸ ht) p hp g)

/-- **The bar bundle of a compact Hausdorff group is numerable**: a partition of unity of its base
is subordinate to the base sets of its preferred trivializations. -/
theorem exists_partitionOfUnity_isSubordinate_fiberBundle [CompactSpace G] [T2Space G]
    (h : ∀ b, ∃ t ∈ equivariantCharts G, b ∈ t.baseSet) :
    letI := fiberBundle h
    ∃ ρ : PartitionOfUnity (thinClassifyingSpace (SingleObj G))
        (thinClassifyingSpace (SingleObj G)),
      ρ.IsSubordinate fun b ↦ (trivializationAt G (BundleFiber G) b).baseSet :=
  letI := fiberBundle h
  PartitionOfUnity.exists_isSubordinate isClosed_univ _
    (fun b ↦ (trivializationAt G (BundleFiber G) b).open_baseSet)
    fun b _ ↦ mem_iUnion.mpr ⟨b, mem_baseSet_trivializationAt G (BundleFiber G) b⟩

end Bundle

/-! ### The torus -/

section Torus

variable {T : Type u} [Group T] [TopologicalSpace T] [IsTopologicalGroup T]
  {ι κ : Type*} [Finite ι] [Finite κ]

-- Mathlib states no lemmas for the base set and fibre coordinate of `homeomorphComp`.
private theorem homeomorphComp_baseSet {B B' F Z : Type*} [TopologicalSpace B]
    [TopologicalSpace B'] [TopologicalSpace F] [TopologicalSpace Z] {proj : Z → B}
    (φ : Trivialization F proj) (h : B ≃ₜ B') :
    (φ.homeomorphComp h).baseSet = h.symm ⁻¹' φ.baseSet :=
  (rfl)

private theorem snd_homeomorphComp_apply {B B' F Z : Type*} [TopologicalSpace B]
    [TopologicalSpace B'] [TopologicalSpace F] [TopologicalSpace Z] {proj : Z → B}
    (φ : Trivialization F proj) (h : B ≃ₜ B') (x : Z) : (φ.homeomorphComp h x).2 = (φ x).2 :=
  (rfl)

/-- For a torus every point of the thin classifying space lies in the base set of a
right-equivariant trivialization of the bar projection. -/
theorem exists_mem_equivariantCharts (e : T ≃ₜ* (ι → Circle))
    (b : thinClassifyingSpace (SingleObj T)) : ∃ t ∈ equivariantCharts T, b ∈ t.baseSet := by
  have : CompactSpace T := e.toHomeomorph.symm.compactSpace
  have : T2Space T := e.toHomeomorph.symm.t2Space
  obtain ⟨φ, hb, hφ⟩ := exists_trivialization_of_forall_stabilizer_eq_bot e
    (X := thinClassifyingSpace (Codiscrete T))
    (fun p ↦ IsCancelSMul.stabilizer_eq_bot p) ((orbitHomeomorph T).symm b)
  -- Transport the chart to the bar base, and invert its left-equivariant fibre coordinate.
  let t : Trivialization T (realizationProjection T) :=
    ((φ.homeomorphComp (orbitHomeomorph T)).compHomeomorphOfEq (.refl _)
      (orbitHomeomorph_mk T)).transFiberHomeomorph (.inv T)
  have hbase : t.baseSet = (orbitHomeomorph T).symm ⁻¹' φ.baseSet :=
    (Trivialization.transFiberHomeomorph_baseSet _ _).trans <|
      (Trivialization.compHomeomorphOfEq_baseSet _ _ _).trans (homeomorphComp_baseSet φ _)
  have ht (q : thinClassifyingSpace (Codiscrete T)) : (t q).2 = (φ q).2⁻¹ :=
    (congrArg Prod.snd (Trivialization.transFiberHomeomorph_apply _ (.inv T) q)).trans <|
      (congrArg (Homeomorph.inv T) ((congrArg Prod.snd
        (Trivialization.compHomeomorphOfEq_apply _ (.refl _) (orbitHomeomorph_mk T) q)).trans
          (snd_homeomorphComp_apply φ (orbitHomeomorph T) q))).trans
        (congrFun Homeomorph.coe_inv _)
  refine ⟨t, fun p hp g ↦ ?_, hbase ▸ hb⟩
  have hp' : p ∈ φ.source := by
    rw [φ.mem_source, ← orbitHomeomorph_symm_realizationProjection]
    exact hbase.subset hp
  have h := congrArg Prod.snd (hφ g⁻¹ p hp')
  rw [ht, ht, h, mul_inv_rev, inv_inv]

/-- **The torus bar bundle.** For a torus `T`, the fibres of the bar projection form a fibre bundle
over the thin classifying space of `T`, with model fibre `T`. Its atlas consists of all
right-equivariant trivializations (`mem_trivializationAtlas_fiberBundle_iff`). -/
abbrev torusFiberBundle (e : T ≃ₜ* (ι → Circle)) : FiberBundle T (BundleFiber T) :=
  fiberBundle (exists_mem_equivariantCharts e)

/-- The torus bar bundle does not depend on the isomorphism of `T` with a product of circles. -/
theorem torusFiberBundle_eq (e : T ≃ₜ* (ι → Circle)) (e' : T ≃ₜ* (κ → Circle)) :
    torusFiberBundle e = torusFiberBundle e' := (rfl)

/-- **The torus bar bundle is a principal bundle** for the right action `p · g = g⁻¹ • p`. -/
theorem principalBundle_torusFiberBundle (e : T ≃ₜ* (ι → Circle)) :
    letI := torusFiberBundle e
    PrincipalBundle T (BundleFiber T) :=
  principalBundle_fiberBundle _

/-- **The torus bar bundle is numerable**: a partition of unity of its base is subordinate to the
base sets of its preferred trivializations. -/
theorem exists_partitionOfUnity_isSubordinate_torusFiberBundle (e : T ≃ₜ* (ι → Circle)) :
    letI := torusFiberBundle e
    ∃ ρ : PartitionOfUnity (thinClassifyingSpace (SingleObj T))
        (thinClassifyingSpace (SingleObj T)),
      ρ.IsSubordinate fun b ↦ (trivializationAt T (BundleFiber T) b).baseSet :=
  have : CompactSpace T := e.toHomeomorph.symm.compactSpace
  have : T2Space T := e.toHomeomorph.symm.t2Space
  exists_partitionOfUnity_isSubordinate_fiberBundle _

end Torus

/-! ### Naturality -/

namespace BundleFiber

variable {G H : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Group H] [TopologicalSpace H] [IsTopologicalGroup H]

/-- The map of fibres of the bar projections induced by a continuous homomorphism `f`, over the
induced map of thin classifying spaces. It applies `f` to the homogeneous coordinates. -/
def map (f : G →ₜ* H) {b : thinClassifyingSpace (SingleObj G)} (p : BundleFiber G b) :
    BundleFiber H (f.thinClassifyingSpaceMap b) :=
  ⟨f.toContinuousMap.pairThinClassifyingSpaceMap p.val, by
    have h := ConcreteCategory.congr_hom (realizationProjection_naturality G f) p.val
    rw [TopCat.comp_app, TopCat.comp_app, p.property] at h
    exact h.symm⟩

@[simp]
theorem coe_map (f : G →ₜ* H) {b : thinClassifyingSpace (SingleObj G)} (p : BundleFiber G b) :
    (map f p).val = f.toContinuousMap.pairThinClassifyingSpaceMap p.val := (rfl)

/-- The map of fibres induced by `f` is equivariant along `f`. -/
@[simp]
theorem map_op_smul (f : G →ₜ* H) {b : thinClassifyingSpace (SingleObj G)} (g : G)
    (p : BundleFiber G b) : map f (op g • p) = op (f g) • map f p :=
  Subtype.ext <| by simp

/-- The map of total spaces of the bar bundles induced by a continuous homomorphism `f`: the map
`BundleFiber.map f` on each fibre, over the induced map of thin classifying spaces. -/
def totalSpaceMap (f : G →ₜ* H) (x : TotalSpace G (BundleFiber G)) :
    TotalSpace H (BundleFiber H) :=
  ⟨f.thinClassifyingSpaceMap x.proj, map f x.snd⟩

@[simp]
theorem totalSpaceMap_proj (f : G →ₜ* H) (x : TotalSpace G (BundleFiber G)) :
    (totalSpaceMap f x).proj = f.thinClassifyingSpaceMap x.proj := (rfl)

@[simp]
theorem totalSpaceMap_mk (f : G →ₜ* H) (b : thinClassifyingSpace (SingleObj G))
    (p : BundleFiber G b) :
    totalSpaceMap f ⟨b, p⟩ = ⟨f.thinClassifyingSpaceMap b, map f p⟩ := (rfl)

/-- The map of total spaces induced by `f` is equivariant along `f`. -/
theorem totalSpaceMap_mk_op_smul (f : G →ₜ* H) (b : thinClassifyingSpace (SingleObj G)) (g : G)
    (p : BundleFiber G b) :
    totalSpaceMap f ⟨b, op g • p⟩ = ⟨f.thinClassifyingSpaceMap b, op (f g) • map f p⟩ :=
  congrArg (TotalSpace.mk _) (map_op_smul f g p)

/-- The map of total spaces induced by `f` is continuous. -/
theorem continuous_totalSpaceMap (f : G →ₜ* H) : Continuous (totalSpaceMap f) := by
  rw [(MapFiber.totalSpaceHomeomorph H (realizationProjection H)).isInducing.continuous_iff]
  exact (f.toContinuousMap.pairThinClassifyingSpaceMap.hom.continuous.comp
    (MapFiber.totalSpaceHomeomorph G (realizationProjection G)).continuous).congr fun x ↦
      (congrArg f.toContinuousMap.pairThinClassifyingSpaceMap
        (MapFiber.totalSpaceHomeomorph_apply x)).trans
          (MapFiber.totalSpaceHomeomorph_apply (F := H) (totalSpaceMap f x)).symm

end BundleFiber

end TauCeti.TopologicalBar
