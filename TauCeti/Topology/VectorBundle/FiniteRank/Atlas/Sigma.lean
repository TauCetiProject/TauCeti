/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Pi.Basic
public import TauCeti.Topology.VectorBundle.FiniteRank.Atlas.Pullback
import TauCeti.Topology.LocallyConstant.Fiber
import TauCeti.Topology.VectorBundle.Core.LocallyConstant

/-!
# Variable-rank bundle atlases on disjoint unions

Restriction to the summands of a disjoint union is an equivalence of categories
`FiniteRankAtlas.sigmaRestrictFunctor`. Its essential surjectivity comes from
`FiniteRankAtlas.sigma`, which pastes a family of atlases of possibly unbounded ranks.
On each rank stratum the summand index is locally constant, so
`IsLocallyConstant.pointIndexedVectorBundleCore` glues the component charts.
Restriction recovers each original atlas, including all its transition operators.

Bundle maps also paste uniquely. This lets us recognize isomorphisms of stabilized bundles
componentwise even when there is no uniform bound on the stabilizing ranks.
-/

public section

open Bundle CategoryTheory Topology

namespace TauCeti.FiniteRankAtlas

universe u v w

variable {𝕜 : Type v} [NontriviallyNormedField 𝕜] {ι : Type w} {X : ι → Type u}
  [∀ i, TopologicalSpace (X i)]

section Objects

variable (A : ∀ i, FiniteRankAtlas 𝕜 (X i))

private def sigmaRank : LocallyConstant (Σ i, X i) ℕ :=
  ⟨fun x ↦ (A x.1).rank x.2, fun s ↦ isOpen_sigma_iff.2 fun i ↦
    (A i).rank.isLocallyConstant s⟩

private theorem locallyConstantIndex (n : ℕ) :
    IsLocallyConstant (fun x : {x : Σ i, X i // sigmaRank A x = n} ↦ x.val.1) :=
  fun s ↦ (isOpen_sigma_fst_preimage s).preimage continuous_subtypeVal

/-- Identify the part of the global rank stratum in summand `i` with the local rank stratum. -/
private def stratumComponent (n : ℕ) (i : ι) :
    C({x : {x : Σ i, X i // sigmaRank A x = n} // x.val.1 = i},
      {x : X i // (A i).rank x = n}) where
  toFun x := ⟨Equiv.sigmaSubtype i ⟨x.val.val, x.property⟩, by
    rcases x with ⟨⟨⟨j, x⟩, hx⟩, rfl⟩
    exact hx⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (IsEmbedding.sigmaMk.continuous_iff.2 ?_) _
    refine (continuous_subtypeVal.comp continuous_subtypeVal).congr ?_
    rintro ⟨⟨⟨j, x⟩, hx⟩, rfl⟩
    rfl

/-- The component chart data on a fixed rank stratum of the disjoint union. -/
private def componentCore (n : ℕ) (i : ι) :
    VectorBundleCore 𝕜 {x : {x : Σ i, X i // sigmaRank A x = n} // x.val.1 = i}
      (Fin n → 𝕜) {x : {x : Σ i, X i // sigmaRank A x = n} // x.val.1 = i} :=
  (((A i).stratumCore n).pullback (stratumComponent A n i)).core

/-- Paste a family of finite-rank atlases over a disjoint union. Each chart is contained in a
single summand, and the rank at `⟨i, x⟩` is the rank at `x` of the `i`th atlas. -/
noncomputable def sigma : FiniteRankAtlas 𝕜 (Σ i, X i) where
  rank := sigmaRank A
  charts n := (locallyConstantIndex A n).pointIndexedVectorBundleCore (componentCore A n)
  indexAt_eq n := (locallyConstantIndex A n).indexAt_pointIndexedVectorBundleCore _
    fun i ↦ (((A i).stratumCore n).pullback (stratumComponent A n i)).indexAt_eq

@[simp] theorem rank_sigma (x : Σ i, X i) :
    (sigma A).rank x = (A x.1).rank x.2 := (rfl)

/-- Restricting the pasted atlas to a summand recovers the given atlas exactly. -/
@[simp] theorem pullback_sigma (i : ι) :
    (sigma A).pullback (ContinuousMap.sigmaMk i) = A i := by
  -- Expand the two records on the right so that congruence compares the chart fields.
  refine Eq.trans ?_ (rfl : { A i with rank := (A i).rank } = A i)
  dsimp only [pullback]
  congr 1
  funext n
  let Z := (A i).charts n
  refine Eq.trans ?_ (rfl : { Z with indexAt := Z.indexAt } = Z)
  dsimp only [FiniteRankBundleCore.pullback]
  congr 1
  · funext z
    ext x
    simp only [stratumCore, sigma,
      IsLocallyConstant.baseSet_pointIndexedVectorBundleCore, Subtype.coe_image]
    exact ⟨fun h ↦ h.choose_spec, fun h ↦ ⟨rfl, h⟩⟩
  · exact funext fun x ↦ ((A i).indexAt_eq n x).symm
  · funext j k x
    exact (locallyConstantIndex A n).coordChange_pointIndexedVectorBundleCore_same
      (componentCore A n) i
      ⟨⟨⟨i, j.val⟩, j.property⟩, rfl⟩ ⟨⟨⟨i, k.val⟩, k.property⟩, rfl⟩
      ⟨⟨⟨i, x.val⟩, x.property⟩, rfl⟩

/-- The chart domain in the pasted atlas is exactly the image of the original chart domain.
In particular, charts from distinct summands never overlap. -/
@[simp] theorem chartBaseSet_sigma (i : ι) (z : X i) :
    (sigma A).chartBaseSet ⟨i, z⟩ = Sigma.mk i '' (A i).chartBaseSet z := by
  have h := chartBaseSet_pullback (sigma A) (ContinuousMap.sigmaMk i) z
  rw [pullback_sigma] at h
  rw [h]
  symm
  apply Set.image_preimage_eq_of_subset
  rw [chartBaseSet_def]
  simp only [sigma, IsLocallyConstant.baseSet_pointIndexedVectorBundleCore]
  rintro _ ⟨_, ⟨x, _, rfl⟩, rfl⟩
  rw [Set.range_sigmaMk]
  exact x.property

end Objects

section Restriction

variable (𝕜 X) in
/-- Restriction of atlases and bundle maps to all the summands of a disjoint union. -/
-- The object assignment must reduce to type the component maps in the product category.
@[expose] def sigmaRestrictFunctor :
    FiniteRankAtlas 𝕜 (Σ i, X i) ⥤ ∀ i, FiniteRankAtlas 𝕜 (X i) :=
  Functor.pi' fun i ↦ pullbackFunctor 𝕜 (ContinuousMap.sigmaMk i)

variable {A D : FiniteRankAtlas 𝕜 (Σ i, X i)}

@[simp] theorem sigmaRestrictFunctor_obj_apply (A : FiniteRankAtlas 𝕜 (Σ i, X i)) (i : ι) :
    (sigmaRestrictFunctor 𝕜 X).obj A i = A.pullback (ContinuousMap.sigmaMk i) := (rfl)

@[simp] theorem sigmaRestrictFunctor_map_apply (f : A ⟶ D) (i : ι) :
    (sigmaRestrictFunctor 𝕜 X).map f i = pullbackMap (ContinuousMap.sigmaMk i) f := (rfl)

/-- The points of the total space over summand `i`, read in the pullback to that summand. -/
private def componentPoint (A : FiniteRankAtlas 𝕜 (Σ i, X i)) (i : ι) :
    {p : TotalSpace Unit A.Fiber // p.proj.1 = i} →
      TotalSpace Unit (A.pullback (ContinuousMap.sigmaMk i)).Fiber := by
  rintro ⟨⟨⟨j, x⟩, v⟩, rfl⟩
  exact ⟨x, v⟩

private theorem continuous_componentPoint (i : ι) :
    Continuous (componentPoint A i) := by
  have h :
      Continuous (fun p ↦ A.pullbackLift (ContinuousMap.sigmaMk i) (componentPoint A i p)) := by
    refine continuous_subtypeVal.congr ?_
    rintro ⟨⟨⟨j, x⟩, v⟩, rfl⟩
    exact (A.pullbackLift_mk (ContinuousMap.sigmaMk j) x v).symm
  exact (A.continuous_totalSpace_pullback_iff _).2
    ⟨IsEmbedding.sigmaMk.continuous_iff.2 ((A.continuous_proj.comp h).congr fun p ↦
      A.proj_pullbackLift _ _), h⟩

/-- Bundle maps over a disjoint union are exactly families of bundle maps on its summands. -/
def fullyFaithfulSigmaRestrictFunctor : (sigmaRestrictFunctor 𝕜 X).FullyFaithful where
  preimage {A D} f :=
    { fiberMap := fun x ↦ (f x.1).fiberMap x.2
      continuous_totalSpaceMap := by
        have hl : IsLocallyConstant (fun p : TotalSpace Unit A.Fiber ↦ p.proj.1) :=
          fun s ↦ (isOpen_sigma_fst_preimage s).preimage A.continuous_proj
        refine hl.continuous_iff.2 fun i ↦ ?_
        refine ((D.continuous_pullbackLift (ContinuousMap.sigmaMk i)).comp
          ((f i).continuous_totalSpaceMap.comp (continuous_componentPoint (A := A) i))).congr ?_
        rintro ⟨⟨⟨j, x⟩, v⟩, rfl⟩
        exact D.pullbackLift_mk (ContinuousMap.sigmaMk j) x ((f j).fiberMap x v) }
  map_preimage f := funext fun i ↦ hom_ext fun x ↦ fiberMap_pullbackMap _ _ x
  preimage_map f := hom_ext fun x ↦ fiberMap_pullbackMap (ContinuousMap.sigmaMk x.1) f x.2

@[simp] theorem fiberMap_fullyFaithfulSigmaRestrictFunctor_preimage
    (f : (sigmaRestrictFunctor 𝕜 X).obj A ⟶ (sigmaRestrictFunctor 𝕜 X).obj D)
    (x : Σ i, X i) :
    (fullyFaithfulSigmaRestrictFunctor.preimage f).fiberMap x = (f x.1).fiberMap x.2 := (rfl)

instance : (sigmaRestrictFunctor 𝕜 X).Full := fullyFaithfulSigmaRestrictFunctor.full

instance : (sigmaRestrictFunctor 𝕜 X).Faithful := fullyFaithfulSigmaRestrictFunctor.faithful

instance : (sigmaRestrictFunctor 𝕜 X).EssSurj where
  mem_essImage B := ⟨sigma B, ⟨eqToIso (funext (pullback_sigma B))⟩⟩

/-- The category of atlases on a disjoint union is equivalent, by restriction, to the product
of the categories of atlases on the summands. -/
instance : (sigmaRestrictFunctor 𝕜 X).IsEquivalence where

end Restriction

end TauCeti.FiniteRankAtlas
