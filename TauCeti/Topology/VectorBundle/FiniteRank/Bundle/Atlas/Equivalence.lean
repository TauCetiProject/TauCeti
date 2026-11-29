/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.VectorBundle.FiniteRank.Bundle.Atlas.Basic
public import TauCeti.Topology.VectorBundle.FiniteRank.Bundle.Atlas.OfAtlas

/-!
# Universe-indexed categorical equivalence and universe change for variable-rank vector bundles

Under `[Small.{w} 𝕜]`, `FiniteRankAtlas.toBundleFunctor 𝕜 X` (from `Bundle/Atlas/OfAtlas.lean`)
provides the inverse to `FiniteRankBundle.toAtlasFunctor 𝕜 X` (from `Bundle/Atlas/Basic.lean`),
yielding the categorical equivalence `FiniteRankBundle.atlasEquivalence 𝕜 X : FiniteRankBundle.{w}
𝕜 X ≌ FiniteRankAtlas 𝕜 X` directly in fibre universe `w`. Composing this equivalence in two fibre
universes gives `FiniteRankBundle.changeUniverseEquivalence` whenever `[Small.{w} 𝕜]` and
`[Small.{w'} 𝕜]`.

## References

* A. Hatcher, *Vector Bundles and K-Theory*, §1.1.
* D. Husemoller, *Fibre Bundles*, Chapter 3.
-/

public section

open Bundle CategoryTheory Topology

namespace TauCeti

universe w w' u v

variable {𝕜 : Type v} [NontriviallyNormedField 𝕜] {X : Type u} [TopologicalSpace X]

namespace FiniteRankAtlas

section Equivalence

variable [Small.{w} 𝕜] (A : FiniteRankAtlas 𝕜 X)

/-- Canonical isomorphism `(toAtlasFunctor 𝕜 X).obj A.toBundle ≅ A` in `FiniteRankAtlas 𝕜 X`,
given by the identity on every coordinate fibre. -/
noncomputable def toAtlasToBundleIso :
    (FiniteRankBundle.toAtlasFunctor.{w} 𝕜 X).obj A.toBundle ≅ A :=
  isoOfHomeomorph (fun x ↦ LinearEquiv.refl 𝕜 (A.Fiber x))
    (A.toBundle.toAtlasHomeomorph.symm.trans A.toBundleHomeomorph)
    fun p ↦ by
      simp only [Homeomorph.trans_apply, FiniteRankBundle.toAtlasHomeomorph_symm_apply,
        A.toBundleHomeomorph_apply, FiniteRankBundle.fiberContinuousLinearEquiv_toBundle,
        ContinuousLinearEquiv.apply_symm_apply]
      -- Align `A.toBundle.toAtlas.Fiber` with `((toAtlasFunctor 𝕜 X).obj A.toBundle).Fiber`.
      rfl

/-- The forward morphism of `toAtlasToBundleIso A` is the identity on every coordinate fibre. -/
@[simp] theorem fiberMap_toAtlasToBundleIso_hom (x : X) :
    (toAtlasToBundleIso.{w} A).hom.fiberMap x = LinearMap.id :=
  (FiniteRankAtlas.fiberMap_isoOfHomeomorph_hom _ _ _ x).trans LinearEquiv.refl_toLinearMap

/-- The inverse morphism of `toAtlasToBundleIso A` is the identity on every coordinate fibre. -/
@[simp] theorem fiberMap_toAtlasToBundleIso_inv (x : X) :
    (toAtlasToBundleIso.{w} A).inv.fiberMap x = LinearMap.id :=
  (FiniteRankAtlas.fiberMap_isoOfHomeomorph_inv _ _ _ x).trans
    ((congrArg LinearEquiv.toLinearMap LinearEquiv.refl_symm).trans LinearEquiv.refl_toLinearMap)

private theorem toAtlasToBundleIso_hom_naturality {B : FiniteRankAtlas 𝕜 X} (g : A ⟶ B) :
    (FiniteRankBundle.toAtlasFunctor.{w} 𝕜 X).map ((toBundleFunctor.{w} 𝕜 X).map g) ≫
        (toAtlasToBundleIso.{w} B).hom =
      (toAtlasToBundleIso.{w} A).hom ≫ g :=
  hom_ext fun x ↦ LinearMap.ext fun _ ↦ by
    have hA : ((toBundleFunctor.{w} 𝕜 X).obj A).fiberContinuousLinearEquiv x =
        Shrink.continuousLinearEquiv 𝕜 (A.Fiber x) :=
      FiniteRankBundle.fiberContinuousLinearEquiv_toBundle A x
    have hB : ((toBundleFunctor.{w} 𝕜 X).obj B).fiberContinuousLinearEquiv x =
        Shrink.continuousLinearEquiv 𝕜 (B.Fiber x) :=
      FiniteRankBundle.fiberContinuousLinearEquiv_toBundle B x
    simp [hA, hB, -Shrink.continuousLinearEquiv_symm_apply]

variable (𝕜 X) in
/-- Reconstructing a genuine bundle from an atlas and taking its atlas is naturally isomorphic to
the identity, by `toAtlasToBundleIso`. -/
noncomputable def toBundleFunctorCompToAtlasFunctorIso :
    toBundleFunctor.{w} 𝕜 X ⋙ FiniteRankBundle.toAtlasFunctor.{w} 𝕜 X ≅ 𝟭 (FiniteRankAtlas 𝕜 X) :=
  NatIso.ofComponents (fun A ↦ toAtlasToBundleIso.{w} A) fun g ↦
    toAtlasToBundleIso_hom_naturality _ g

@[simp] theorem toBundleFunctorCompToAtlasFunctorIso_hom_app :
    (toBundleFunctorCompToAtlasFunctorIso.{w} 𝕜 X).hom.app A = (toAtlasToBundleIso.{w} A).hom :=
  (rfl)

@[simp] theorem toBundleFunctorCompToAtlasFunctorIso_inv_app :
    (toBundleFunctorCompToAtlasFunctorIso.{w} 𝕜 X).inv.app A = (toAtlasToBundleIso.{w} A).inv :=
  (rfl)

end Equivalence

end FiniteRankAtlas

namespace FiniteRankBundle

section Equivalence

variable [Small.{w} 𝕜]

variable (𝕜 X) in
/-- Taking the atlas of a genuine bundle and reconstructing a bundle from it is naturally
isomorphic to the identity: at `E` the isomorphism is `FiniteRankAtlas.toAtlasToBundleIso`
for `E.toAtlas`, read back as a bundle isomorphism through `ofAtlasMap`. -/
noncomputable def toAtlasFunctorCompToBundleFunctorIso :
    toAtlasFunctor.{w} 𝕜 X ⋙ FiniteRankAtlas.toBundleFunctor.{w} 𝕜 X ≅
      𝟭 (FiniteRankBundle.{w} 𝕜 X) :=
  (fullyFaithfulToAtlasFunctor.whiskeringRight (FiniteRankBundle.{w} 𝕜 X)).preimageIso
    ((Functor.associator _ _ _) ≪≫
      Functor.isoWhiskerLeft (toAtlasFunctor.{w} 𝕜 X)
        (FiniteRankAtlas.toBundleFunctorCompToAtlasFunctorIso.{w} 𝕜 X) ≪≫
      (toAtlasFunctor.{w} 𝕜 X).rightUnitor ≪≫
      (toAtlasFunctor.{w} 𝕜 X).leftUnitor.symm)

@[simp] theorem toAtlasFunctorCompToBundleFunctorIso_hom_app
    (E : FiniteRankBundle.{w} 𝕜 X) :
    (toAtlasFunctorCompToBundleFunctorIso.{w} 𝕜 X).hom.app E =
      ofAtlasMap _ (FiniteRankAtlas.toAtlasToBundleIso.{w} E.toAtlas).hom := by
  simp only [toAtlasFunctorCompToBundleFunctorIso, Functor.FullyFaithful.preimageIso_hom,
    Functor.FullyFaithful.whiskeringRight_preimage_app, Iso.trans_hom, NatTrans.comp_app,
    Functor.associator_hom_app, Functor.isoWhiskerLeft_hom, Functor.whiskerLeft_app,
    FiniteRankAtlas.toBundleFunctorCompToAtlasFunctorIso_hom_app, Functor.rightUnitor_hom_app,
    Iso.symm_hom, Functor.leftUnitor_inv_app, Category.comp_id,
    fullyFaithfulToAtlasFunctor_preimage]
  exact congrArg (ofAtlasMap E.toAtlas.toBundle)
    (Category.id_comp (FiniteRankAtlas.toAtlasToBundleIso.{w} E.toAtlas).hom)

@[simp] theorem toAtlasFunctorCompToBundleFunctorIso_inv_app
    (E : FiniteRankBundle.{w} 𝕜 X) :
    (toAtlasFunctorCompToBundleFunctorIso.{w} 𝕜 X).inv.app E =
      ofAtlasMap E (FiniteRankAtlas.toAtlasToBundleIso.{w} E.toAtlas).inv := by
  simp only [toAtlasFunctorCompToBundleFunctorIso, Functor.FullyFaithful.preimageIso_inv,
    Functor.FullyFaithful.whiskeringRight_preimage_app, Iso.trans_inv, NatTrans.comp_app,
    Iso.symm_inv, Functor.leftUnitor_hom_app, Functor.rightUnitor_inv_app,
    Functor.isoWhiskerLeft_inv, Functor.whiskerLeft_app,
    FiniteRankAtlas.toBundleFunctorCompToAtlasFunctorIso_inv_app, Functor.associator_inv_app,
    Category.comp_id, fullyFaithfulToAtlasFunctor_preimage]
  exact congrArg (ofAtlasMap E)
    (Category.id_comp (FiniteRankAtlas.toAtlasToBundleIso.{w} E.toAtlas).inv)

variable (𝕜 X) in
/-- When the fibre universe `w` satisfies `Small.{w} 𝕜`, variable-rank vector bundles with
fibres in `Type w` are categorically equivalent to small coordinate atlases, by `toAtlasFunctor`
with inverse `FiniteRankAtlas.toBundleFunctor`. -/
-- Exposed because the statements of the unit and counit fibre-map lemmas only typecheck when the
-- functor and inverse unfold.
@[expose] noncomputable def atlasEquivalence :
    FiniteRankBundle.{w} 𝕜 X ≌ FiniteRankAtlas 𝕜 X where
  functor := toAtlasFunctor.{w} 𝕜 X
  inverse := FiniteRankAtlas.toBundleFunctor.{w} 𝕜 X
  unitIso := (toAtlasFunctorCompToBundleFunctorIso.{w} 𝕜 X).symm
  counitIso := FiniteRankAtlas.toBundleFunctorCompToAtlasFunctorIso.{w} 𝕜 X
  functor_unitIso_comp E := by
    simp only [Iso.symm_hom, toAtlasFunctorCompToBundleFunctorIso_inv_app,
      FiniteRankAtlas.toBundleFunctorCompToAtlasFunctorIso_hom_app, toAtlasFunctor_map,
      toAtlasMap_ofAtlasMap]
    exact Iso.inv_hom_id (FiniteRankAtlas.toAtlasToBundleIso.{w} E.toAtlas)

instance : (toAtlasFunctor.{w} 𝕜 X).IsEquivalence :=
  (atlasEquivalence.{w} 𝕜 X).isEquivalence_functor

@[simp] theorem atlasEquivalence_functor :
    (atlasEquivalence.{w} 𝕜 X).functor = toAtlasFunctor.{w} 𝕜 X := (rfl)

@[simp] theorem atlasEquivalence_inverse :
    (atlasEquivalence.{w} 𝕜 X).inverse = FiniteRankAtlas.toBundleFunctor.{w} 𝕜 X := (rfl)

theorem atlasEquivalence_counitIso :
    (atlasEquivalence.{w} 𝕜 X).counitIso =
      FiniteRankAtlas.toBundleFunctorCompToAtlasFunctorIso.{w} 𝕜 X := (rfl)

theorem atlasEquivalence_unitIso :
    (atlasEquivalence.{w} 𝕜 X).unitIso =
      (toAtlasFunctorCompToBundleFunctorIso.{w} 𝕜 X).symm := (rfl)

/-- On every fibre, the forward unit component of `atlasEquivalence` composes the preferred chart
of `E` with `(Shrink.continuousLinearEquiv 𝕜 (E.toAtlas.Fiber x)).symm`. -/
@[simp] theorem fiberMap_atlasEquivalence_unitIso_hom_app (E : FiniteRankBundle.{w} 𝕜 X)
    (x : X) :
    ((atlasEquivalence.{w} 𝕜 X).unitIso.hom.app E).fiberMap x =
      (Shrink.continuousLinearEquiv 𝕜 (E.toAtlas.Fiber x)).symm.toLinearMap ∘ₗ
        (E.fiberContinuousLinearEquiv x).toLinearMap :=
  LinearMap.ext fun _ ↦ by simp [atlasEquivalence_unitIso]

/-- On every fibre, the inverse unit component of `atlasEquivalence` composes
`Shrink.continuousLinearEquiv 𝕜 (E.toAtlas.Fiber x)` with the inverse preferred chart of `E`. -/
@[simp] theorem fiberMap_atlasEquivalence_unitIso_inv_app (E : FiniteRankBundle.{w} 𝕜 X)
    (x : X) :
    ((atlasEquivalence.{w} 𝕜 X).unitIso.inv.app E).fiberMap x =
      (E.fiberContinuousLinearEquiv x).symm.toLinearMap ∘ₗ
        (Shrink.continuousLinearEquiv 𝕜 (E.toAtlas.Fiber x)).toLinearMap :=
  LinearMap.ext fun _ ↦ by simp [atlasEquivalence_unitIso]

/-- On every coordinate fibre, the forward counit component of `atlasEquivalence` is the
identity. -/
@[simp] theorem fiberMap_atlasEquivalence_counitIso_hom_app (A : FiniteRankAtlas 𝕜 X) (x : X) :
    ((atlasEquivalence.{w} 𝕜 X).counitIso.hom.app A).fiberMap x = LinearMap.id :=
  FiniteRankAtlas.fiberMap_toAtlasToBundleIso_hom A x

/-- On every coordinate fibre, the inverse counit component of `atlasEquivalence` is the
identity. -/
@[simp] theorem fiberMap_atlasEquivalence_counitIso_inv_app (A : FiniteRankAtlas 𝕜 X) (x : X) :
    ((atlasEquivalence.{w} 𝕜 X).counitIso.inv.app A).fiberMap x = LinearMap.id :=
  FiniteRankAtlas.fiberMap_toAtlasToBundleIso_inv A x

end Equivalence

variable (𝕜 X) in
/-- Equivalence between variable-rank vector bundle categories in any two fibre universes `w, w'`
satisfying `Small.{w} 𝕜` and `Small.{w'} 𝕜`. -/
noncomputable def changeUniverseEquivalence [Small.{w} 𝕜] [Small.{w'} 𝕜] :
    FiniteRankBundle.{w} 𝕜 X ≌ FiniteRankBundle.{w'} 𝕜 X :=
  (atlasEquivalence.{w} 𝕜 X).trans (atlasEquivalence.{w'} 𝕜 X).symm

@[simp] theorem changeUniverseEquivalence_functor [Small.{w} 𝕜] [Small.{w'} 𝕜] :
    (changeUniverseEquivalence.{w, w'} 𝕜 X).functor =
      toAtlasFunctor.{w} 𝕜 X ⋙ FiniteRankAtlas.toBundleFunctor.{w'} 𝕜 X := (rfl)

@[simp] theorem changeUniverseEquivalence_inverse [Small.{w} 𝕜] [Small.{w'} 𝕜] :
    (changeUniverseEquivalence.{w, w'} 𝕜 X).inverse =
      toAtlasFunctor.{w'} 𝕜 X ⋙ FiniteRankAtlas.toBundleFunctor.{w} 𝕜 X := (rfl)

end FiniteRankBundle

end TauCeti
