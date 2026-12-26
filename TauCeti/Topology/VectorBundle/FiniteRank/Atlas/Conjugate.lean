/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Kronecker.Conjugate
public import TauCeti.Topology.VectorBundle.FiniteRank.Atlas.Complexification
public import TauCeti.Topology.VectorBundle.FiniteRank.Conjugate

/-!
# Conjugation of variable-rank bundle atlases

The conjugate `conj E` of a complex bundle `E` is the bundle operation
`TauCeti.CoordinateFunctor.atlasFunctor` of the continuous coordinate functor
`TauCeti.CoordinateFunctor.conjugate`, which conjugates the entries of transition matrices. On
variable-rank atlases it is additive, so it preserves Whitney sums, it commutes with tensor
products (`TauCeti.FiniteRankAtlas.conjugateTensorIso`), and applying it twice gives back the
original bundle (`TauCeti.FiniteRankAtlas.doubleConjugateIso`).

Conjugation measures the difference between real and complex bundles:

* the complexification of a real bundle is its own conjugate
  (`TauCeti.FiniteRankAtlas.conjugateComplexifyIso`);
* a complex bundle and its conjugate have isomorphic underlying real bundles
  (`TauCeti.FiniteRankAtlas.realifyConjugateIso`);
* the complexification of the real bundle underlying a complex bundle `E` is `E ⊕ conj E`
  (`TauCeti.FiniteRankAtlas.complexifyRealifyIso`).

All of these are natural in the bundle. The base is an arbitrary topological space and ranks need
not be bounded.

## Main definitions

* The instance `(TauCeti.CoordinateFunctor.conjugate.atlasFunctor X).Additive`.
* `TauCeti.FiniteRankAtlas.conjugateTensorIso`, `TauCeti.FiniteRankAtlas.doubleConjugateIso`,
  `TauCeti.FiniteRankAtlas.conjugateComplexifyIso`, `TauCeti.FiniteRankAtlas.realifyConjugateIso`
  and `TauCeti.FiniteRankAtlas.complexifyRealifyIso`: the isomorphisms above.

## References

* M. F. Atiyah, *K-Theory*, W. A. Benjamin (1967), §1.2, for the bundle operations.
* J. W. Milnor and J. D. Stasheff, *Characteristic Classes*, Princeton (1974), §14,
  Lemma 14.9, for the conjugate bundle, and §15 for the self-conjugacy of a complexification and
  `E_ℝ ⊗ ℂ ≅ E ⊕ conj E`.
-/

public section

open CategoryTheory Filter MonoidalCategory WithConv

namespace TauCeti

universe u

variable {X : Type u} [TopologicalSpace X]

/-- Conjugation of variable-rank atlases is additive; in particular it preserves Whitney sums. -/
instance CoordinateFunctor.instAdditiveAtlasFunctorConjugate :
    (CoordinateFunctor.conjugate.atlasFunctor X).Additive :=
  CoordinateFunctor.conjugate.atlasFunctor_additive fun f g ↦
    -- `conjugate.map` is the intrinsic star by definition.
    congrArg ofConv (star_add (toConv f) (toConv g))

namespace FiniteRankAtlas

/-- The coordinate functor `TauCeti.CoordinateFunctor.conjugate` preserves Kronecker products. -/
private theorem conjugate_map_kronecker {m m' n n' : ℕ} (f : (Fin m → ℂ) →L[ℂ] (Fin m' → ℂ))
    (g : (Fin n → ℂ) →L[ℂ] (Fin n' → ℂ)) :
    CoordinateFunctor.conjugate.map (f.kronecker g) =
      (CoordinateFunctor.conjugate.map f).kronecker (CoordinateFunctor.conjugate.map g) :=
  -- `conjugate.map` is the intrinsic star by definition.
  congrArg ofConv (ContinuousLinearMap.intrinsicStar_kronecker f g)

/-- **Conjugation commutes with tensor products**: `conj (A ⊗ D) ≅ conj A ⊗ conj D`, by the
identity on every fibre. -/
noncomputable def conjugateTensorIso (A D : FiniteRankAtlas ℂ X) :
    CoordinateFunctor.conjugate.mapAtlas (A ⊗ D) ≅
      CoordinateFunctor.conjugate.mapAtlas A ⊗ CoordinateFunctor.conjugate.mapAtlas D :=
  CoordinateFunctor.conjugate.mapAtlasTensorIso
    (fun m n ↦ ContinuousLinearEquiv.refl ℂ (Fin (m * n) → ℂ))
    -- Composing with the identity on either side is definitional.
    (fun f g ↦ conjugate_map_kronecker f g) A D

/-- The isomorphism `conjugateTensorIso` is the identity on every fibre. -/
@[simp] theorem fiberCLM_conjugateTensorIso_hom (A D : FiniteRankAtlas ℂ X) (x : X) :
    (conjugateTensorIso A D).hom.fiberCLM x =
      ContinuousLinearMap.id ℂ (Fin (A.rank x * D.rank x) → ℂ) :=
  CoordinateFunctor.fiberCLM_mapAtlasTensorIso_hom _ _ _ A D x

/-- The inverse of `conjugateTensorIso` is the identity on every fibre. -/
@[simp] theorem fiberCLM_conjugateTensorIso_inv (A D : FiniteRankAtlas ℂ X) (x : X) :
    (conjugateTensorIso A D).inv.fiberCLM x =
      ContinuousLinearMap.id ℂ (Fin (A.rank x * D.rank x) → ℂ) :=
  CoordinateFunctor.fiberCLM_mapAtlasTensorIso_inv _ _ _ A D x

/-- The isomorphism `conjugateTensorIso` is natural in both bundles. -/
@[reassoc] theorem conjugateTensorIso_hom_naturality {A A' D D' : FiniteRankAtlas ℂ X}
    (f : A ⟶ A') (g : D ⟶ D') :
    CoordinateFunctor.conjugate.mapAtlasHom (f ⊗ₘ g) ≫ (conjugateTensorIso A' D').hom =
      (conjugateTensorIso A D).hom ≫
        (CoordinateFunctor.conjugate.mapAtlasHom f ⊗ₘ
          CoordinateFunctor.conjugate.mapAtlasHom g) :=
  CoordinateFunctor.conjugate.mapAtlasTensorIso_hom_naturality _ _ f g

/-- The conjugate of the conjugate of a bundle is the bundle itself, by the identity on every
fibre. -/
noncomputable def doubleConjugateIso (A : FiniteRankAtlas ℂ X) :
    CoordinateFunctor.conjugate.mapAtlas (CoordinateFunctor.conjugate.mapAtlas A) ≅ A :=
  isoOfChart (fun x ↦ ContinuousLinearEquiv.refl ℂ (A.Fiber x)) fun z ↦ by
    filter_upwards [A.rank.isLocallyConstant.eventually_eq z] with x hA
    rw [CoordinateFunctor.chartCLM_mapAtlas_mapAtlas _ _ A hA]
    -- `conjugate.map` is the intrinsic star by definition, and the identities of the fibres cancel.
    exact (congrArg ofConv (star_star (toConv (A.chartCLM z x)))).symm

/-- The isomorphism `doubleConjugateIso` is the identity on every fibre. -/
@[simp] theorem fiberCLM_doubleConjugateIso_hom (A : FiniteRankAtlas ℂ X) (x : X) :
    (doubleConjugateIso A).hom.fiberCLM x = ContinuousLinearMap.id ℂ (A.Fiber x) :=
  fiberCLM_isoOfChart_hom _ _ x

/-- The inverse of `doubleConjugateIso` is the identity on every fibre. -/
@[simp] theorem fiberCLM_doubleConjugateIso_inv (A : FiniteRankAtlas ℂ X) (x : X) :
    (doubleConjugateIso A).inv.fiberCLM x = ContinuousLinearMap.id ℂ (A.Fiber x) :=
  fiberCLM_isoOfChart_inv _ _ x

/-- The isomorphism `doubleConjugateIso` is natural in the bundle. -/
@[reassoc] theorem doubleConjugateIso_hom_naturality {A D : FiniteRankAtlas ℂ X} (f : A ⟶ D) :
    CoordinateFunctor.conjugate.mapAtlasHom (CoordinateFunctor.conjugate.mapAtlasHom f) ≫
        (doubleConjugateIso D).hom =
      (doubleConjugateIso A).hom ≫ f :=
  hom_ext_fiberCLM fun x ↦ by
    rw [fiberCLM_comp, fiberCLM_comp, fiberCLM_doubleConjugateIso_hom,
      fiberCLM_doubleConjugateIso_hom, CoordinateFunctor.fiberCLM_mapAtlasHom,
      CoordinateFunctor.fiberCLM_mapAtlasHom]
    -- `conjugate.map` is the intrinsic star by definition, and the identities of the fibres cancel.
    exact congrArg ofConv (star_star (toConv (f.fiberCLM x)))

/-- The complexification of a real bundle is its own conjugate, by the identity on every fibre: its
transition matrices are real. -/
noncomputable def conjugateComplexifyIso (A : FiniteRankAtlas ℝ X) :
    CoordinateFunctor.conjugate.mapAtlas (CoordinateFunctor.complexify.mapAtlas A) ≅
      CoordinateFunctor.complexify.mapAtlas A :=
  isoOfChart (fun x ↦ ContinuousLinearEquiv.refl ℂ (Fin (A.rank x) → ℂ)) fun z ↦ by
    filter_upwards [A.rank.isLocallyConstant.eventually_eq z] with x hA
    rw [CoordinateFunctor.chartCLM_mapAtlas_mapAtlas _ _ A hA,
      CoordinateFunctor.chartCLM_mapAtlas _ A hA]
    -- `conjugate.map` is the intrinsic star by definition, and the identities of the fibres cancel.
    exact (congrArg ofConv (ContinuousLinearMap.intrinsicStar_complexifyCoords _)).symm

/-- The isomorphism `conjugateComplexifyIso` is the identity on every fibre. -/
@[simp] theorem fiberCLM_conjugateComplexifyIso_hom (A : FiniteRankAtlas ℝ X) (x : X) :
    (conjugateComplexifyIso A).hom.fiberCLM x =
      ContinuousLinearMap.id ℂ (Fin (A.rank x) → ℂ) :=
  fiberCLM_isoOfChart_hom _ _ x

/-- The inverse of `conjugateComplexifyIso` is the identity on every fibre. -/
@[simp] theorem fiberCLM_conjugateComplexifyIso_inv (A : FiniteRankAtlas ℝ X) (x : X) :
    (conjugateComplexifyIso A).inv.fiberCLM x =
      ContinuousLinearMap.id ℂ (Fin (A.rank x) → ℂ) :=
  fiberCLM_isoOfChart_inv _ _ x

/-- The isomorphism `conjugateComplexifyIso` is natural in the bundle. -/
@[reassoc] theorem conjugateComplexifyIso_hom_naturality {A D : FiniteRankAtlas ℝ X}
    (f : A ⟶ D) :
    CoordinateFunctor.conjugate.mapAtlasHom (CoordinateFunctor.complexify.mapAtlasHom f) ≫
        (conjugateComplexifyIso D).hom =
      (conjugateComplexifyIso A).hom ≫ CoordinateFunctor.complexify.mapAtlasHom f :=
  hom_ext_fiberCLM fun x ↦ by
    rw [fiberCLM_comp, fiberCLM_comp, fiberCLM_conjugateComplexifyIso_hom,
      fiberCLM_conjugateComplexifyIso_hom, CoordinateFunctor.fiberCLM_mapAtlasHom,
      CoordinateFunctor.fiberCLM_mapAtlasHom]
    -- `conjugate.map` is the intrinsic star by definition, and the identities of the fibres cancel.
    exact congrArg ofConv (ContinuousLinearMap.intrinsicStar_complexifyCoords (f.fiberCLM x))

/-- A complex bundle and its conjugate have isomorphic underlying real bundles, by complex
conjugation on every fibre. -/
noncomputable def realifyConjugateIso (A : FiniteRankAtlas ℂ X) :
    CoordinateFunctor.realify.mapAtlas (CoordinateFunctor.conjugate.mapAtlas A) ≅
      CoordinateFunctor.realify.mapAtlas A :=
  isoOfChart (fun x ↦ realConjCoords (A.rank x)) fun z ↦ by
    filter_upwards [A.rank.isLocallyConstant.eventually_eq z] with x hA
    rw [CoordinateFunctor.chartCLM_mapAtlas_mapAtlas _ _ A hA,
      CoordinateFunctor.chartCLM_mapAtlas _ A hA]
    -- `realify.map` and `conjugate.map` are `realifyCoords` and the intrinsic star by definition.
    exact ContinuousLinearMap.ext fun w ↦
      (ContinuousLinearMap.realConjCoords_realifyCoords_intrinsicStar (A.chartCLM z x) w).symm

/-- The isomorphism `realifyConjugateIso` is complex conjugation on every fibre. -/
@[simp] theorem fiberCLM_realifyConjugateIso_hom (A : FiniteRankAtlas ℂ X) (x : X) :
    (realifyConjugateIso A).hom.fiberCLM x = (realConjCoords (A.rank x)).toContinuousLinearMap :=
  fiberCLM_isoOfChart_hom _ _ x

/-- The inverse of `realifyConjugateIso` is complex conjugation on every fibre. -/
@[simp] theorem fiberCLM_realifyConjugateIso_inv (A : FiniteRankAtlas ℂ X) (x : X) :
    (realifyConjugateIso A).inv.fiberCLM x = (realConjCoords (A.rank x)).toContinuousLinearMap :=
  (fiberCLM_isoOfChart_inv _ _ x).trans
    (congrArg ContinuousLinearEquiv.toContinuousLinearMap (realConjCoords_symm (A.rank x)))

/-- The isomorphism `realifyConjugateIso` is natural in the bundle. -/
@[reassoc] theorem realifyConjugateIso_hom_naturality {A D : FiniteRankAtlas ℂ X} (f : A ⟶ D) :
    CoordinateFunctor.realify.mapAtlasHom (CoordinateFunctor.conjugate.mapAtlasHom f) ≫
        (realifyConjugateIso D).hom =
      (realifyConjugateIso A).hom ≫ CoordinateFunctor.realify.mapAtlasHom f :=
  hom_ext_fiberCLM fun x ↦ by
    rw [fiberCLM_comp, fiberCLM_comp, fiberCLM_realifyConjugateIso_hom,
      fiberCLM_realifyConjugateIso_hom, CoordinateFunctor.fiberCLM_mapAtlasHom,
      CoordinateFunctor.fiberCLM_mapAtlasHom, CoordinateFunctor.fiberCLM_mapAtlasHom]
    -- `realify.map` and `conjugate.map` are `realifyCoords` and the intrinsic star by definition.
    exact ContinuousLinearMap.ext
      (ContinuousLinearMap.realConjCoords_realifyCoords_intrinsicStar (f.fiberCLM x))

/-- **The complexification of a realification.** The complexification of the real bundle underlying
a complex bundle `A` is `A ⊕ conj A`, by `(a, b) ↦ (a + I b, a - I b)` on the two blocks of the
fibre coordinates (`TauCeti.complexifiedRealCoords`). -/
noncomputable def complexifyRealifyIso (A : FiniteRankAtlas ℂ X) :
    CoordinateFunctor.complexify.mapAtlas (CoordinateFunctor.realify.mapAtlas A) ≅
      whitneySum A (CoordinateFunctor.conjugate.mapAtlas A) :=
  isoWhitneySumOfChart (fun x ↦ complexifiedRealCoords (A.rank x)) fun z ↦ by
    filter_upwards [A.rank.isLocallyConstant.eventually_eq z] with x hA
    rw [CoordinateFunctor.chartCLM_mapAtlas_mapAtlas _ _ A hA,
      CoordinateFunctor.chartCLM_mapAtlas _ A hA]
    -- `complexify.map`, `realify.map` and `conjugate.map` are by definition the operators
    -- `complexifyCoords`, `realifyCoords` and the intrinsic star.
    exact ContinuousLinearMap.ext fun w ↦
      (ContinuousLinearMap.complexifiedRealCoords_complexifyCoords_realifyCoords
        (A.chartCLM z x) w).symm

/-- The isomorphism `complexifyRealifyIso` is `TauCeti.complexifiedRealCoords` on every fibre. -/
@[simp] theorem fiberCLM_complexifyRealifyIso_hom (A : FiniteRankAtlas ℂ X) (x : X) :
    (complexifyRealifyIso A).hom.fiberCLM x =
      ((complexifiedRealCoords (A.rank x)).trans (whitneySumFiberEquiv A
        (CoordinateFunctor.conjugate.mapAtlas A) x).symm).toContinuousLinearMap :=
  fiberCLM_isoWhitneySumOfChart_hom _ _ x

/-- The inverse of `complexifyRealifyIso` is the inverse of `TauCeti.complexifiedRealCoords` on
every fibre. -/
@[simp] theorem fiberCLM_complexifyRealifyIso_inv (A : FiniteRankAtlas ℂ X) (x : X) :
    (complexifyRealifyIso A).inv.fiberCLM x =
      ((whitneySumFiberEquiv A (CoordinateFunctor.conjugate.mapAtlas A) x).trans
        (complexifiedRealCoords (A.rank x)).symm).toContinuousLinearMap :=
  fiberCLM_isoWhitneySumOfChart_inv _ _ x

/-- The isomorphism `complexifyRealifyIso` is natural in the bundle. -/
@[reassoc] theorem complexifyRealifyIso_hom_naturality {A D : FiniteRankAtlas ℂ X} (f : A ⟶ D) :
    CoordinateFunctor.complexify.mapAtlasHom (CoordinateFunctor.realify.mapAtlasHom f) ≫
        (complexifyRealifyIso D).hom =
      (complexifyRealifyIso A).hom ≫
        whitneyMap f (CoordinateFunctor.conjugate.mapAtlasHom f) :=
  comp_isoWhitneySumOfChart_hom _ _ _ _ _ _ _ fun x v ↦ by
    rw [CoordinateFunctor.fiberCLM_mapAtlasHom, CoordinateFunctor.fiberCLM_mapAtlasHom,
      CoordinateFunctor.fiberCLM_mapAtlasHom]
    -- `complexify.map`, `realify.map` and `conjugate.map` are by definition the operators
    -- `complexifyCoords`, `realifyCoords` and the intrinsic star.
    exact ContinuousLinearMap.complexifiedRealCoords_complexifyCoords_realifyCoords
      (f.fiberCLM x) v

end FiniteRankAtlas

end TauCeti
