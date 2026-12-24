/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.CoordinateRealification.Conjugate
public import TauCeti.Topology.VectorBundle.FiniteRank.Atlas.CoordinateFunctor.Tensor
public import TauCeti.Topology.VectorBundle.FiniteRank.Atlas.WhitneySum
public import TauCeti.Topology.VectorBundle.FiniteRank.Realification

/-!
# Complexification of variable-rank bundle atlases

The complexification `ℂ ⊗_ℝ E` of a real bundle `E` is the bundle operation
`TauCeti.CoordinateFunctor.atlasFunctor` of the continuous coordinate functor
`TauCeti.CoordinateFunctor.complexify`, which regards real transition matrices as complex ones.
On variable-rank atlases it is additive, so it preserves Whitney sums, and it commutes with tensor
products (`TauCeti.FiniteRankAtlas.complexifyTensorIso`). The real bundle underlying the
complexification of `E` is `E ⊕ E`, the real and the imaginary part
(`TauCeti.FiniteRankAtlas.realifyComplexifyIso`), naturally in `E`. The base is an arbitrary
topological space and ranks need not be bounded.

## Main definitions

* The instance `(TauCeti.CoordinateFunctor.complexify.atlasFunctor X).Additive`.
* `TauCeti.FiniteRankAtlas.complexifyTensorIso`: complexification commutes with tensor products.
* `TauCeti.FiniteRankAtlas.realifyComplexifyIso`: the realification of the complexification of `A`
  is `A ⊕ A`.

## References

* M. F. Atiyah, *K-Theory*, W. A. Benjamin (1967), §1.2, for the bundle operations.
* J. W. Milnor and J. D. Stasheff, *Characteristic Classes*, Princeton (1974), §15, for the
  complexification of a real bundle and its underlying real bundle.
-/

public section

open CategoryTheory Filter MonoidalCategory

namespace TauCeti

universe u

variable {X : Type u} [TopologicalSpace X]

/-- Complexification of variable-rank atlases is additive; in particular it preserves Whitney
sums. -/
instance CoordinateFunctor.instAdditiveAtlasFunctorComplexify :
    (CoordinateFunctor.complexify.atlasFunctor X).Additive :=
  CoordinateFunctor.complexify.atlasFunctor_additive
    -- `complexify.map` is `complexifyCoords` by definition.
    ContinuousLinearMap.complexifyCoords_add

namespace FiniteRankAtlas

/-- **Complexification commutes with tensor products**: `(A ⊗ D)_ℂ ≅ A_ℂ ⊗ D_ℂ`, by the identity
on every fibre. -/
noncomputable def complexifyTensorIso (A D : FiniteRankAtlas ℝ X) :
    CoordinateFunctor.complexify.mapAtlas (A ⊗ D) ≅
      CoordinateFunctor.complexify.mapAtlas A ⊗ CoordinateFunctor.complexify.mapAtlas D :=
  CoordinateFunctor.complexify.mapAtlasTensorIso
    (fun m n ↦ ContinuousLinearEquiv.refl ℂ (Fin (m * n) → ℂ))
    -- `complexify.map` is `complexifyCoords` by definition, and the identities cancel.
    (fun f g ↦ ContinuousLinearMap.complexifyCoords_kronecker f g) A D

/-- The isomorphism `complexifyTensorIso` is the identity on every fibre. -/
@[simp] theorem fiberCLM_complexifyTensorIso_hom (A D : FiniteRankAtlas ℝ X) (x : X) :
    (complexifyTensorIso A D).hom.fiberCLM x =
      ContinuousLinearMap.id ℂ (Fin (A.rank x * D.rank x) → ℂ) :=
  CoordinateFunctor.fiberCLM_mapAtlasTensorIso_hom _ _ _ A D x

/-- The inverse of `complexifyTensorIso` is the identity on every fibre. -/
@[simp] theorem fiberCLM_complexifyTensorIso_inv (A D : FiniteRankAtlas ℝ X) (x : X) :
    (complexifyTensorIso A D).inv.fiberCLM x =
      ContinuousLinearMap.id ℂ (Fin (A.rank x * D.rank x) → ℂ) :=
  CoordinateFunctor.fiberCLM_mapAtlasTensorIso_inv _ _ _ A D x

/-- The isomorphism `complexifyTensorIso` is natural in both bundles. -/
@[reassoc] theorem complexifyTensorIso_hom_naturality {A A' D D' : FiniteRankAtlas ℝ X}
    (f : A ⟶ A') (g : D ⟶ D') :
    CoordinateFunctor.complexify.mapAtlasHom (f ⊗ₘ g) ≫ (complexifyTensorIso A' D').hom =
      (complexifyTensorIso A D).hom ≫
        (CoordinateFunctor.complexify.mapAtlasHom f ⊗ₘ
          CoordinateFunctor.complexify.mapAtlasHom g) :=
  CoordinateFunctor.complexify.mapAtlasTensorIso_hom_naturality _ _ f g

/-- **The realification of a complexification.** The real bundle underlying the complexification of
a real bundle `A` is `A ⊕ A`: the real and the imaginary parts of the fibres give the two
summands. -/
noncomputable def realifyComplexifyIso (A : FiniteRankAtlas ℝ X) :
    CoordinateFunctor.realify.mapAtlas (CoordinateFunctor.complexify.mapAtlas A) ≅
      whitneySum A A :=
  isoWhitneySumOfChart (fun x ↦ splitCoords (A.rank x) (A.rank x)) fun z ↦ by
    filter_upwards [A.rank.isLocallyConstant.eventually_eq z] with x hA
    rw [CoordinateFunctor.chartCLM_mapAtlas_mapAtlas _ _ A hA]
    -- `realify.map` and `complexify.map` are `realifyCoords` and `complexifyCoords` by definition.
    exact ContinuousLinearMap.ext fun w ↦
      (ContinuousLinearMap.splitCoords_realifyCoords_complexifyCoords (A.chartCLM z x) w).symm

/-- On every fibre, `realifyComplexifyIso` separates the real and the imaginary coordinates. -/
@[simp] theorem fiberCLM_realifyComplexifyIso_hom (A : FiniteRankAtlas ℝ X) (x : X) :
    (realifyComplexifyIso A).hom.fiberCLM x =
      ((splitCoords (A.rank x) (A.rank x)).trans
        (whitneySumFiberEquiv A A x).symm).toContinuousLinearMap :=
  fiberCLM_isoWhitneySumOfChart_hom _ _ x

/-- On every fibre, the inverse of `realifyComplexifyIso` puts the first summand in the real and the
second summand in the imaginary coordinates. -/
@[simp] theorem fiberCLM_realifyComplexifyIso_inv (A : FiniteRankAtlas ℝ X) (x : X) :
    (realifyComplexifyIso A).inv.fiberCLM x =
      ((whitneySumFiberEquiv A A x).trans
        (splitCoords (A.rank x) (A.rank x)).symm).toContinuousLinearMap :=
  fiberCLM_isoWhitneySumOfChart_inv _ _ x

/-- The isomorphism `realifyComplexifyIso` is natural in the bundle. -/
@[reassoc] theorem realifyComplexifyIso_hom_naturality {A D : FiniteRankAtlas ℝ X} (f : A ⟶ D) :
    CoordinateFunctor.realify.mapAtlasHom (CoordinateFunctor.complexify.mapAtlasHom f) ≫
        (realifyComplexifyIso D).hom =
      (realifyComplexifyIso A).hom ≫ whitneyMap f f :=
  comp_isoWhitneySumOfChart_hom _ _ _ _ _ _ _ fun x v ↦ by
    rw [CoordinateFunctor.fiberCLM_mapAtlasHom, CoordinateFunctor.fiberCLM_mapAtlasHom]
    -- `realify.map` and `complexify.map` are `realifyCoords` and `complexifyCoords` by definition.
    exact ContinuousLinearMap.splitCoords_realifyCoords_complexifyCoords (f.fiberCLM x) v

end FiniteRankAtlas

end TauCeti
