/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.EssentialImage
public import TauCeti.Topology.VectorBundle.FiniteRank.Bundle.Atlas.Basic
public import TauCeti.Topology.VectorBundle.FiniteRank.Bundle.Atlas.OfAtlas

/-!
# Universe-indexed categorical equivalence and universe change for variable-rank vector bundles

Whenever every coordinate fibre `A.Fiber x` satisfies `Small.{w} (A.Fiber x)` (for example under
`[Small.{w} 𝕜]`, or when `IsEmpty X`), `FiniteRankAtlas.toBundleFunctor 𝕜 X` (from
`Bundle/Atlas/OfAtlas.lean`) provides the inverse to `FiniteRankBundle.toAtlasFunctor 𝕜 X` (from
`Bundle/Atlas/Basic.lean`), yielding the categorical equivalence
`FiniteRankBundle.atlasEquivalence 𝕜 X : FiniteRankBundle.{w} 𝕜 X ≌ FiniteRankAtlas 𝕜 X`
directly in fibre universe `w` (and unconditionally for empty base `X`). Composing this
equivalence in two fibre universes gives `FiniteRankBundle.changeUniverseEquivalence`. For an
arbitrary base and scalar field without smallness, `FiniteRankBundle.essImage_toAtlasFunctor_iff`
and `FiniteRankBundle.essImage_toAtlasFunctor_iff_small_or_rank_eq_zero` characterize which atlases
lie in the essential image of `FiniteRankBundle.toAtlasFunctor.{w} 𝕜 X`.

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

section ObjectIso

variable (A : FiniteRankAtlas 𝕜 X) [∀ x, Small.{w} (A.Fiber x)]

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

end ObjectIso

section Equivalence

variable [∀ (A : FiniteRankAtlas 𝕜 X) (x : X), Small.{w} (A.Fiber x)]

/-- Naturality of `toAtlasToBundleIso` with respect to atlas morphisms. -/
theorem toAtlasToBundleIso_hom_naturality {A B : FiniteRankAtlas 𝕜 X} (g : A ⟶ B) :
    (FiniteRankBundle.toAtlasFunctor.{w} 𝕜 X).map ((toBundleFunctor.{w} 𝕜 X).map g) ≫
        (toAtlasToBundleIso.{w} B).hom =
      (toAtlasToBundleIso.{w} A).hom ≫ g :=
  hom_ext fun x ↦ LinearMap.ext fun _ ↦ by
    simp only [fiberMap_comp, LinearMap.comp_apply, fiberMap_toAtlasToBundleIso_hom,
      LinearMap.id_apply]
    rw [FiniteRankBundle.toAtlasFunctor_map, FiniteRankBundle.fiberMap_toAtlasMap_apply,
      fiberMap_toBundleFunctor_map_apply]
    have hA : ((toBundleFunctor.{w} 𝕜 X).obj A).fiberContinuousLinearEquiv x =
        Shrink.continuousLinearEquiv 𝕜 (A.Fiber x) :=
      FiniteRankBundle.fiberContinuousLinearEquiv_toBundle A x
    have hB : ((toBundleFunctor.{w} 𝕜 X).obj B).fiberContinuousLinearEquiv x =
        Shrink.continuousLinearEquiv 𝕜 (B.Fiber x) :=
      FiniteRankBundle.fiberContinuousLinearEquiv_toBundle B x
    simp only [hA, hB, ContinuousLinearEquiv.apply_symm_apply]

variable (𝕜 X) in
/-- Reconstructing a genuine bundle from an atlas and taking its atlas is naturally isomorphic to
the identity, by `toAtlasToBundleIso`. -/
noncomputable def toBundleFunctorCompToAtlasFunctorIso :
    toBundleFunctor.{w} 𝕜 X ⋙ FiniteRankBundle.toAtlasFunctor.{w} 𝕜 X ≅ 𝟭 (FiniteRankAtlas 𝕜 X) :=
  NatIso.ofComponents (fun A ↦ toAtlasToBundleIso.{w} A) fun g ↦
    toAtlasToBundleIso_hom_naturality g

@[simp] theorem toBundleFunctorCompToAtlasFunctorIso_hom_app (A : FiniteRankAtlas 𝕜 X) :
    (toBundleFunctorCompToAtlasFunctorIso.{w} 𝕜 X).hom.app A = (toAtlasToBundleIso.{w} A).hom :=
  (rfl)

@[simp] theorem toBundleFunctorCompToAtlasFunctorIso_inv_app (A : FiniteRankAtlas 𝕜 X) :
    (toBundleFunctorCompToAtlasFunctorIso.{w} 𝕜 X).inv.app A = (toAtlasToBundleIso.{w} A).inv :=
  (rfl)

end Equivalence

end FiniteRankAtlas

namespace FiniteRankBundle

section Equivalence

variable [∀ (A : FiniteRankAtlas 𝕜 X) (x : X), Small.{w} (A.Fiber x)]

variable (𝕜 X) in
/-- Taking the atlas of a genuine bundle and reconstructing a bundle from it is naturally
isomorphic to the identity: at `E` the isomorphism is `FiniteRankAtlas.toAtlasToBundleIso`
for `E.toAtlas`, read back as a bundle isomorphism through `ofAtlasMap`. -/
noncomputable def toAtlasFunctorCompToBundleFunctorIso :
    toAtlasFunctor.{w} 𝕜 X ⋙ FiniteRankAtlas.toBundleFunctor.{w} 𝕜 X ≅
      𝟭 (FiniteRankBundle.{w} 𝕜 X) :=
  NatIso.ofComponents
    (fun E ↦ fullyFaithfulToAtlasFunctor.preimageIso
      (FiniteRankAtlas.toAtlasToBundleIso.{w} E.toAtlas))
    fun {E F} f ↦ (toAtlasFunctor.{w} 𝕜 X).map_injective <| by
      simp only [Functor.comp_map, Functor.id_map, Functor.map_comp,
        Functor.FullyFaithful.preimageIso_hom, Functor.FullyFaithful.map_preimage]
      exact FiniteRankAtlas.toAtlasToBundleIso_hom_naturality ((toAtlasFunctor.{w} 𝕜 X).map f)

@[simp] theorem toAtlasFunctorCompToBundleFunctorIso_hom_app
    (E : FiniteRankBundle.{w} 𝕜 X) :
    (toAtlasFunctorCompToBundleFunctorIso.{w} 𝕜 X).hom.app E =
      ofAtlasMap _ (FiniteRankAtlas.toAtlasToBundleIso.{w} E.toAtlas).hom :=
  (Functor.FullyFaithful.preimageIso_hom _ _).trans (fullyFaithfulToAtlasFunctor_preimage _ _)

@[simp] theorem toAtlasFunctorCompToBundleFunctorIso_inv_app
    (E : FiniteRankBundle.{w} 𝕜 X) :
    (toAtlasFunctorCompToBundleFunctorIso.{w} 𝕜 X).inv.app E =
      ofAtlasMap E (FiniteRankAtlas.toAtlasToBundleIso.{w} E.toAtlas).inv :=
  (Functor.FullyFaithful.preimageIso_inv _ _).trans (fullyFaithfulToAtlasFunctor_preimage _ _)

variable (𝕜 X) in
/-- When every coordinate fibre is `Small.{w}`, variable-rank vector bundles with fibres in
`Type w` are categorically equivalent to small coordinate atlases, by `toAtlasFunctor` with inverse
`FiniteRankAtlas.toBundleFunctor`. -/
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
        (E.fiberContinuousLinearEquiv x).toLinearMap := by
  have h :
      ((toAtlasFunctorCompToBundleFunctorIso.{w} 𝕜 X).inv.app E).fiberMap x =
        (Shrink.continuousLinearEquiv 𝕜 (E.toAtlas.Fiber x)).symm.toLinearMap ∘ₗ
          (E.fiberContinuousLinearEquiv x).toLinearMap := by
    rw [toAtlasFunctorCompToBundleFunctorIso_inv_app]
    exact LinearMap.ext fun v ↦ by
      rw [fiberMap_ofAtlasMap_apply, FiniteRankAtlas.fiberMap_toAtlasToBundleIso_inv,
        LinearMap.id_apply, fiberContinuousLinearEquiv_toBundle]
      simp only [LinearMap.comp_apply]
      rfl
  exact h

/-- On every fibre, the inverse unit component of `atlasEquivalence` composes
`Shrink.continuousLinearEquiv 𝕜 (E.toAtlas.Fiber x)` with the inverse preferred chart of `E`. -/
@[simp] theorem fiberMap_atlasEquivalence_unitIso_inv_app (E : FiniteRankBundle.{w} 𝕜 X)
    (x : X) :
    ((atlasEquivalence.{w} 𝕜 X).unitIso.inv.app E).fiberMap x =
      (E.fiberContinuousLinearEquiv x).symm.toLinearMap ∘ₗ
        (Shrink.continuousLinearEquiv 𝕜 (E.toAtlas.Fiber x)).toLinearMap := by
  have h :
      ((toAtlasFunctorCompToBundleFunctorIso.{w} 𝕜 X).hom.app E).fiberMap x =
        (E.fiberContinuousLinearEquiv x).symm.toLinearMap ∘ₗ
          (Shrink.continuousLinearEquiv 𝕜 (E.toAtlas.Fiber x)).toLinearMap := by
    rw [toAtlasFunctorCompToBundleFunctorIso_hom_app]
    exact LinearMap.ext fun v ↦ by
      rw [fiberMap_ofAtlasMap_apply, FiniteRankAtlas.fiberMap_toAtlasToBundleIso_hom,
        LinearMap.id_apply, fiberContinuousLinearEquiv_toBundle]
      simp only [LinearMap.comp_apply]
      rfl
  exact h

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

instance (priority := 50) [IsEmpty X] : (toAtlasFunctor.{w} 𝕜 X).IsEquivalence :=
  letI : ∀ (A : FiniteRankAtlas 𝕜 X) (x : X), Small.{w} (A.Fiber x) :=
    fun _ x ↦ IsEmpty.elim ‹_› x
  (atlasEquivalence.{w} 𝕜 X).isEquivalence_functor

variable (𝕜 X) in
/-- Equivalence between variable-rank vector bundle categories in any two fibre universes `w, w'`
for which every coordinate fibre is both `Small.{w}` and `Small.{w'}`. -/
noncomputable def changeUniverseEquivalence
    [∀ (A : FiniteRankAtlas 𝕜 X) (x : X), Small.{w} (A.Fiber x)]
    [∀ (A : FiniteRankAtlas 𝕜 X) (x : X), Small.{w'} (A.Fiber x)] :
    FiniteRankBundle.{w} 𝕜 X ≌ FiniteRankBundle.{w'} 𝕜 X :=
  (atlasEquivalence.{w} 𝕜 X).trans (atlasEquivalence.{w'} 𝕜 X).symm

@[simp] theorem changeUniverseEquivalence_functor
    [∀ (A : FiniteRankAtlas 𝕜 X) (x : X), Small.{w} (A.Fiber x)]
    [∀ (A : FiniteRankAtlas 𝕜 X) (x : X), Small.{w'} (A.Fiber x)] :
    (changeUniverseEquivalence.{w, w'} 𝕜 X).functor =
      toAtlasFunctor.{w} 𝕜 X ⋙ FiniteRankAtlas.toBundleFunctor.{w'} 𝕜 X := (rfl)

@[simp] theorem changeUniverseEquivalence_inverse
    [∀ (A : FiniteRankAtlas 𝕜 X) (x : X), Small.{w} (A.Fiber x)]
    [∀ (A : FiniteRankAtlas 𝕜 X) (x : X), Small.{w'} (A.Fiber x)] :
    (changeUniverseEquivalence.{w, w'} 𝕜 X).inverse =
      toAtlasFunctor.{w'} 𝕜 X ⋙ FiniteRankAtlas.toBundleFunctor.{w} 𝕜 X := (rfl)

/-- An atlas `A : FiniteRankAtlas 𝕜 X` lies in the essential image of `toAtlasFunctor.{w} 𝕜 X`
if and only if every coordinate fibre `A.Fiber x` is `Small.{w}`. -/
theorem essImage_toAtlasFunctor_iff (A : FiniteRankAtlas 𝕜 X) :
    (toAtlasFunctor.{w} 𝕜 X).essImage A ↔ ∀ x : X, Small.{w} (A.Fiber x) := by
  refine ⟨fun ⟨E, ⟨e⟩⟩ x ↦ ?_, fun h ↦ ?_⟩
  · have hrank : E.rank x = A.rank x := DFunLike.congr_fun e.finiteRankAtlas_rank_eq x
    exact small_map ((E.fiberContinuousLinearEquiv x).toEquiv.trans
      (Equiv.piCongrLeft (fun _ ↦ 𝕜) (finCongr hrank))).symm
  · exact ⟨A.toBundle, ⟨FiniteRankAtlas.toAtlasToBundleIso.{w} A⟩⟩

/-- An atlas `A : FiniteRankAtlas 𝕜 X` lies in the essential image of `toAtlasFunctor.{w} 𝕜 X`
if and only if either `Small.{w} 𝕜` or `A.rank` is identically zero. -/
theorem essImage_toAtlasFunctor_iff_small_or_rank_eq_zero (A : FiniteRankAtlas 𝕜 X) :
    (toAtlasFunctor.{w} 𝕜 X).essImage A ↔ Small.{w} 𝕜 ∨ ∀ x : X, A.rank x = 0 := by
  rw [essImage_toAtlasFunctor_iff]
  refine ⟨fun h ↦ ?_, ?_⟩
  · by_cases h0 : ∀ x : X, A.rank x = 0
    · exact Or.inr h0
    · push Not at h0
      obtain ⟨x, hx⟩ := h0
      have : Nonempty (Fin (A.rank x)) := ⟨⟨0, Nat.pos_of_ne_zero hx⟩⟩
      exact Or.inl <| @small_of_injective 𝕜 (A.Fiber x) (h x) (fun c _ ↦ c)
        fun _ _ hc ↦ congrFun hc (Classical.arbitrary _)
  · rintro (h𝕜 | h0) x
    · infer_instance
    · have : Subsingleton (A.Fiber x) := by
        change Subsingleton (Fin (A.rank x) → 𝕜)
        rw [h0 x]
        infer_instance
      infer_instance

end FiniteRankBundle

end TauCeti
