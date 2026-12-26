/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.VectorBundle.FiniteRank.Atlas.CoordinateFunctor
public import TauCeti.Topology.VectorBundle.FiniteRank.Atlas.Monoidal

/-!
# Coordinate functors and tensor products of variable-rank bundle atlases

Let `Φ : TauCeti.CoordinateFunctor 𝕜 𝕜'` be a continuous coordinate functor with coordinate
isomorphisms `e m n : 𝕜' ^ Φ.rank (m * n) ≃ 𝕜' ^ (Φ.rank m * Φ.rank n)` that carry the image of a
Kronecker product to the Kronecker product of the images. Then the bundle operation of `Φ`
commutes with tensor products: `TauCeti.CoordinateFunctor.mapAtlasTensorIso` is the natural
isomorphism `Φ (A ⊗ D) ≅ Φ A ⊗ Φ D`, given by `e` on every fibre. Complexification and conjugation
are of this form, with `e` the identity; realification is not, since it doubles ranks.

If moreover `Φ` preserves the rank one, it preserves the tensor unit
(`TauCeti.CoordinateFunctor.mapAtlasTensorUnitIso`).

## Main definitions

* `TauCeti.CoordinateFunctor.mapAtlasTensorIso`: `Φ (A ⊗ D) ≅ Φ A ⊗ Φ D`.
* `TauCeti.CoordinateFunctor.mapAtlasTensorUnitIso`: `Φ` preserves the trivial line bundle.

## References

* M. F. Atiyah, *K-Theory*, W. A. Benjamin (1967), §1.2, for bundle operations induced by
  continuous functors and the natural isomorphisms between them.
-/

public section

open CategoryTheory Filter MonoidalCategory Topology

namespace TauCeti.CoordinateFunctor

open FiniteRankAtlas

universe u v w

variable {𝕜 : Type v} [NontriviallyNormedField 𝕜] {𝕜' : Type w} [NontriviallyNormedField 𝕜']
  (Φ : CoordinateFunctor 𝕜 𝕜') {X : Type u} [TopologicalSpace X]

section Tensor

variable (e : ∀ m n, (Fin (Φ.rank (m * n)) → 𝕜') ≃L[𝕜'] (Fin (Φ.rank m * Φ.rank n) → 𝕜'))
  (he : ∀ {m m' n n' : ℕ} (f : (Fin m → 𝕜) →L[𝕜] (Fin m' → 𝕜))
    (g : (Fin n → 𝕜) →L[𝕜] (Fin n' → 𝕜)),
    (e m' n' : _ →L[𝕜'] _).comp (Φ.map (f.kronecker g)) =
      ((Φ.map f).kronecker (Φ.map g)).comp (e m n : _ →L[𝕜'] _))

/-- **Coordinate functors and tensor products.** If the coordinate isomorphisms `e` carry the
image under `Φ` of a Kronecker product to the Kronecker product of the images, then
`Φ (A ⊗ D) ≅ Φ A ⊗ Φ D`, by `e` on every fibre. -/
noncomputable def mapAtlasTensorIso (A D : FiniteRankAtlas 𝕜 X) :
    Φ.mapAtlas (A ⊗ D) ≅ Φ.mapAtlas A ⊗ Φ.mapAtlas D :=
  isoOfChart (fun x ↦ e (A.rank x) (D.rank x)) fun z ↦ by
    filter_upwards [A.rank.isLocallyConstant.eventually_eq z,
      D.rank.isLocallyConstant.eventually_eq z] with x hA hD
    have h₁ : (Φ.mapAtlas A ⊗ Φ.mapAtlas D).chartCLM z x =
        (Φ.map (A.chartCLM z x)).kronecker (Φ.map (D.chartCLM z x)) :=
      (chartCLM_tensor (Φ.mapAtlas A) (Φ.mapAtlas D) (congrArg Φ.rank hA)
        (congrArg Φ.rank hD)).trans <| by rw [chartCLM_mapAtlas Φ A hA, chartCLM_mapAtlas Φ D hD]
    have h₂ : (Φ.mapAtlas (A ⊗ D)).chartCLM z x =
        Φ.map ((A.chartCLM z x).kronecker (D.chartCLM z x)) :=
      (chartCLM_mapAtlas Φ (A ⊗ D) (congrArg₂ (· * ·) hA hD)).trans
        (congrArg Φ.map (chartCLM_tensor A D hA hD))
    rw [h₁, h₂]
    -- The fibres of `mapAtlas` and of `⊗` are the coordinate spaces in `he` after unfolding ranks.
    exact (he _ _).symm

/-- The isomorphism `mapAtlasTensorIso` is `e` on every fibre. -/
@[simp] theorem fiberCLM_mapAtlasTensorIso_hom (A D : FiniteRankAtlas 𝕜 X) (x : X) :
    (Φ.mapAtlasTensorIso e he A D).hom.fiberCLM x =
      (e (A.rank x) (D.rank x)).toContinuousLinearMap :=
  fiberCLM_isoOfChart_hom _ _ x

/-- The inverse of `mapAtlasTensorIso` is the inverse of `e` on every fibre. -/
@[simp] theorem fiberCLM_mapAtlasTensorIso_inv (A D : FiniteRankAtlas 𝕜 X) (x : X) :
    (Φ.mapAtlasTensorIso e he A D).inv.fiberCLM x =
      (e (A.rank x) (D.rank x)).symm.toContinuousLinearMap :=
  fiberCLM_isoOfChart_inv _ _ x

/-- The isomorphism `mapAtlasTensorIso` is natural in both bundles. -/
@[reassoc] theorem mapAtlasTensorIso_hom_naturality {A A' D D' : FiniteRankAtlas 𝕜 X}
    (f : A ⟶ A') (g : D ⟶ D') :
    Φ.mapAtlasHom (f ⊗ₘ g) ≫ (Φ.mapAtlasTensorIso e he A' D').hom =
      (Φ.mapAtlasTensorIso e he A D).hom ≫ (Φ.mapAtlasHom f ⊗ₘ Φ.mapAtlasHom g) :=
  hom_ext_fiberCLM fun x ↦ by
    rw [fiberCLM_comp, fiberCLM_comp, fiberCLM_mapAtlasTensorIso_hom,
      fiberCLM_mapAtlasTensorIso_hom, fiberCLM_mapAtlasHom, fiberCLM_tensorHom_monoidal,
      fiberCLM_tensorHom_monoidal, fiberCLM_mapAtlasHom, fiberCLM_mapAtlasHom]
    -- The fibres of `mapAtlas` and of `⊗` are the coordinate spaces in `he` after unfolding ranks.
    exact he _ _

end Tensor

variable (X) in
/-- A coordinate functor that preserves the rank one preserves the tensor unit, the trivial line
bundle. -/
noncomputable def mapAtlasTensorUnitIso (h : Φ.rank 1 = 1) :
    Φ.mapAtlas (𝟙_ (FiniteRankAtlas 𝕜 X)) ≅ 𝟙_ (FiniteRankAtlas 𝕜' X) :=
  Φ.mapAtlasTrivialIso 1 ≪≫ eqToIso (congrArg (trivial 𝕜' X) (LocallyConstant.ext fun _ ↦ h))

/-- The isomorphism `mapAtlasTensorUnitIso` reindexes coordinates along `Φ.rank 1 = 1` on every
fibre. -/
@[simp] theorem fiberCLM_mapAtlasTensorUnitIso_hom (h : Φ.rank 1 = 1) (x : X) :
    (Φ.mapAtlasTensorUnitIso X h).hom.fiberCLM x =
      (ContinuousLinearEquiv.piCongrLeft 𝕜' (fun _ : Fin 1 ↦ 𝕜')
        (finCongr h)).toContinuousLinearMap := by
  rw [mapAtlasTensorUnitIso, Iso.trans_hom, fiberCLM_comp, fiberCLM_mapAtlasTrivialIso_hom,
    eqToIso.hom, fiberCLM_eqToHom]
  -- The identity is on a fibre of `mapAtlas`, which is `Fin (Φ.rank 1) → 𝕜'` after unfolding ranks.
  exact ContinuousLinearMap.comp_id _

/-- The inverse of `mapAtlasTensorUnitIso` reindexes coordinates along `1 = Φ.rank 1` on every
fibre. -/
@[simp] theorem fiberCLM_mapAtlasTensorUnitIso_inv (h : Φ.rank 1 = 1) (x : X) :
    (Φ.mapAtlasTensorUnitIso X h).inv.fiberCLM x =
      (ContinuousLinearEquiv.piCongrLeft 𝕜' (fun _ : Fin (Φ.rank 1) ↦ 𝕜')
        (finCongr h.symm)).toContinuousLinearMap := by
  rw [mapAtlasTensorUnitIso, Iso.trans_inv, fiberCLM_comp, fiberCLM_mapAtlasTrivialIso_inv,
    eqToIso.inv, fiberCLM_eqToHom]
  -- The identity is on a fibre of `mapAtlas`, which is `Fin (Φ.rank 1) → 𝕜'` after unfolding ranks.
  exact ContinuousLinearMap.id_comp _

end TauCeti.CoordinateFunctor
