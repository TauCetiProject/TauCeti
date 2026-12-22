/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.Bifunctor.TwoTermSupport
public import TauCeti.Algebra.Homology.HomologicalComplex.RightExact
public import TauCeti.Algebra.Homology.ModuleCat.KFlat.DerivabilityStructure
public import TauCeti.Algebra.Homology.Monoidal.KFlat.LeftDerivedTensor
public import TauCeti.RingTheory.CotangentComplex.Basic

/-!
# André–Quillen homology

For an algebra `B` over a commutative ring `A`, a `B`-module `N` and `n : ℕ`, the `n`-th
André–Quillen homology of `B` over `A` with coefficients in `N` is
`D_n(B|A, N) = H^{-n}(N ⊗^L_B L_(B/A))`, the cohomology in degree `-n` of the derived tensor
product of `N`, placed in degree zero, with the cotangent complex `L_(B/A)`. The coefficients are
derived-tensored: even when `L_(B/A)` has a two-term model, `D_n(B|A, N)` is not in general the
homology of the two-term complex tensored with `N`. A `B`-linear map of coefficients induces maps of
André–Quillen homology, so `D_n(B|A, -)` is a functor from `B`-modules to `B`-modules,
`TauCeti.DerivedDeRham.andreQuillenHomology A B n`.

Since the differential model of the cotangent complex is K-flat, the derived tensor product is
computed by the ordinary one: `D_n(B|A, N)` is the cohomology in degree `-n` of the complex
`N ⊗_B (B ⊗_(P•) Ω_(P•/A))` for `P• → B` the standard polynomial resolution
(`TauCeti.DerivedDeRham.andreQuillenHomologyModelIso`). The model is concentrated in nonpositive
degrees and the tensor product is right exact, so in degree zero this gives
`D_0(B|A, N) ≅ N ⊗_B Ω_(B/A)`, naturally in `N`
(`TauCeti.DerivedDeRham.andreQuillenHomologyZeroIso`).

## Main definitions

* `TauCeti.DerivedDeRham.andreQuillenHomology A B n`: the functor `N ↦ D_n(B|A, N)`.
* `TauCeti.DerivedDeRham.andreQuillenHomologyModelIso`: its computation by the differential model
  of the cotangent complex.
* `TauCeti.DerivedDeRham.andreQuillenHomologyZeroIso`: the natural isomorphism
  `D_0(B|A, N) ≅ N ⊗_B Ω_(B/A)`.

## Main results

* `TauCeti.DerivedDeRham.isZero_andreQuillenHomology_zero_of_surjective`: if `A → B` is
  surjective, then `D_0(B|A, N) = 0`.

## References

* S. Iyengar, *André–Quillen homology of commutative algebras*, in *Interactions between homotopy
  theory and algebra*, Contemp. Math. 436 (2007), §§4–5.
* The Stacks Project, Section 92.3 (Tag 08PL) and Lemma 92.4.5 (Tag 08QF).
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory Limits _root_.Algebra

universe w u

namespace TauCeti.DerivedDeRham

variable (A B : Type u) [CommRing A] [CommRing B] [Algebra A B]
  [HasDerivedCategory.{w} (ModuleCat.{u} B)]

/-- **André–Quillen homology.** For an `A`-algebra `B` and `n : ℕ`, the functor sending a
`B`-module `N` to `D_n(B|A, N) = H^{-n}(N ⊗^L_B L_(B/A))`, the cohomology in degree `-n` of the
derived tensor product of `N`, placed in degree zero, with the cotangent complex of `B` over `A`.
A `B`-linear map of coefficients `N ⟶ N'` induces the map `D_n(B|A, N) ⟶ D_n(B|A, N')`. This is an
abbreviation, so that `D_n(B|A, N)` and its maps are cohomology objects and maps of the derived
category, to which morphisms of the derived category, such as those of distinguished triangles,
apply. -/
abbrev andreQuillenHomology (n : ℕ) : ModuleCat.{u} B ⥤ ModuleCat.{u} B :=
  DerivedCategory.singleFunctor _ 0 ⋙
    (derivedTensor (ModuleCat.{u} B)).flip.obj (CotangentComplex A B) ⋙
      DerivedCategory.homologyFunctor _ (-n)

/-- **André–Quillen homology on the differential model.** `D_n(B|A, N)` is the cohomology in degree
`-n` of the tensor product of `N`, placed in degree zero, with the differential model of the
cotangent complex, naturally in `N`. The model is K-flat, so its derived tensor product with `N`
is the ordinary tensor product of complexes. -/
def andreQuillenHomologyModelIso (n : ℕ) :
    andreQuillenHomology A B n ≅ (HomologicalComplex.single _ (.up ℤ) 0 ⋙
      tensorRight (CotangentComplex.model A B)) ⋙ HomologicalComplex.homologyFunctor _ _ (-n) :=
  NatIso.ofComponents (fun N ↦ (DerivedCategory.homologyFunctor _ (-n)).mapIso
      (((derivedTensor (ModuleCat.{u} B)).obj ((DerivedCategory.singleFunctor _ 0).obj N)).mapIso
          (eqToIso (cotangentComplex_def A B)) ≪≫
        ((derivedTensor (ModuleCat.{u} B)).mapIso
          ((DerivedCategory.singleFunctorIsoCompQ _ 0).app N)).app
            (DerivedCategory.Q.obj (CotangentComplex.model A B)) ≪≫
        CochainComplex.derivedTensorKFlatRightIso _ (CotangentComplex.model A B)) ≪≫
      (DerivedCategory.homologyFunctorFactors _ (-n)).app _) (fun {N N'} f ↦ by
    have h₁ := (DerivedCategory.singleFunctorIsoCompQ (ModuleCat.{u} B) 0).hom.naturality f
    have h₂ : ((derivedTensor (ModuleCat.{u} B)).map (DerivedCategory.Q.map
          ((HomologicalComplex.single _ (.up ℤ) 0).map f))).app
            (DerivedCategory.Q.obj (CotangentComplex.model A B)) ≫
        ((derivedTensorCounit (ModuleCat.{u} B)).app _).app (CotangentComplex.model A B) =
        ((derivedTensorCounit (ModuleCat.{u} B)).app _).app (CotangentComplex.model A B) ≫
          DerivedCategory.Q.map (((curriedTensor _).map
            ((HomologicalComplex.single _ (.up ℤ) 0).map f)).app (CotangentComplex.model A B)) :=
      NatTrans.congr_app ((derivedTensorCounit (ModuleCat.{u} B)).naturality
        ((HomologicalComplex.single _ (.up ℤ) 0).map f)) (CotangentComplex.model A B)
    have h₃ := (DerivedCategory.homologyFunctorFactors (ModuleCat.{u} B) (-n)).hom.naturality
      (((curriedTensor _).map ((HomologicalComplex.single _ (.up ℤ) 0).map f)).app
        (CotangentComplex.model A B))
    have h₄ := ((derivedTensor (ModuleCat.{u} B)).map
      ((DerivedCategory.singleFunctor _ 0).map f)).naturality (eqToHom (cotangentComplex_def A B))
    simp only [Functor.comp_map] at h₁
    simp only [Functor.comp_map, curriedTensor_obj_obj, curriedTensor_map_app] at h₂ h₃
    simp only [Functor.comp_map, Functor.flip_obj_map, Iso.trans_hom, Functor.mapIso_hom,
      Iso.app_hom, eqToIso.hom, CochainComplex.derivedTensorKFlatRightIso_hom, Category.assoc,
      curriedTensor_map_app]
    rw [← h₃, ← Functor.map_comp_assoc, ← Functor.map_comp_assoc, ← reassoc_of% h₄,
      ← NatTrans.comp_app_assoc, ← Functor.map_comp, h₁,
      Functor.map_comp (derivedTensor (ModuleCat.{u} B)), NatTrans.comp_app_assoc, h₂]
    simp only [Category.assoc])

/-- The component at `N` of `andreQuillenHomologyZeroIso`. -/
private def andreQuillenHomologyZeroIsoApp (N : ModuleCat.{u} B) :
    (andreQuillenHomology A B 0).obj N ≅ N ⊗ ModuleCat.of B Ω[B⁄A] :=
  (andreQuillenHomologyModelIso A B 0).app N ≪≫
    (HomologicalComplex.homologyFunctor _ _ (-((0 : ℕ) : ℤ))).mapIso
      (((curriedTensor (ModuleCat.{u} B)).mapBifunctorSingleRowZeroNatIso N).app _) ≪≫
    (CotangentComplex.model A B).mapHomologyIsoOfDEqZero _ _
      (CotangentComplex.model_d_eq_zero A B (by simp) _) ≪≫
    (tensorLeft N).mapIso (CotangentComplex.modelHomologyZeroIso A B)

/-- **André–Quillen homology in degree zero.** `D_0(B|A, N) ≅ N ⊗_B Ω_(B/A)`, naturally in the
`B`-module `N`. On the differential model, the cohomology in degree zero of
`N ⊗_B (B ⊗_(P•) Ω_(P•/A))` is `N ⊗_B H⁰(B ⊗_(P•) Ω_(P•/A))`, by right exactness of the tensor
product, and `H⁰` of the model is `Ω_(B/A)`. -/
def andreQuillenHomologyZeroIso :
    andreQuillenHomology A B 0 ≅ tensorRight (ModuleCat.of B Ω[B⁄A]) :=
  NatIso.ofComponents (andreQuillenHomologyZeroIsoApp A B) (fun {N N'} f ↦ by
    have h₂ : (tensorRight (CotangentComplex.model A B)).map
          ((HomologicalComplex.single _ (.up ℤ) 0).map f) ≫
        ((curriedTensor (ModuleCat.{u} B)).mapBifunctorSingleRowZeroNatIso N').hom.app _ =
        ((curriedTensor (ModuleCat.{u} B)).mapBifunctorSingleRowZeroNatIso N).hom.app _ ≫
          (NatTrans.mapHomologicalComplex ((curriedTensor (ModuleCat.{u} B)).map f) _).app _ :=
      Functor.mapBifunctorSingleRowZeroNatIso_hom_naturality _ f _
    have h₃ := (CotangentComplex.model A B).mapHomologyIsoOfDEqZero_hom_naturality (-((0 : ℕ) : ℤ))
      ((curriedTensor (ModuleCat.{u} B)).map f) (CotangentComplex.model_d_eq_zero A B (by simp) _)
    simp only [andreQuillenHomologyZeroIsoApp, Iso.trans_hom, Functor.mapIso_hom, Iso.app_hom,
      Category.assoc]
    rw [(andreQuillenHomologyModelIso A B 0).hom.naturality_assoc f]
    simp only [Functor.comp_map, HomologicalComplex.homologyFunctor_map,
      ← HomologicalComplex.homologyMap_comp_assoc]
    rw [h₂, HomologicalComplex.homologyMap_comp_assoc, reassoc_of% h₃]
    simp [whisker_exchange])

/-- The value of `andreQuillenHomologyZeroIso` at `N`: the computation on the differential model
(`andreQuillenHomologyModelIso`), followed by the identification of the tensor product of complexes
with the single complex on `N` as the degreewise tensor product with `N`, the right exactness of
`N ⊗_B -` in degree zero (`HomologicalComplex.mapHomologyIsoOfDEqZero`) and the identification of
`H⁰` of the model with `Ω_(B/A)` (`Algebra.CotangentComplex.modelHomologyZeroIso`). -/
lemma andreQuillenHomologyZeroIso_hom_app (N : ModuleCat.{u} B) :
    (andreQuillenHomologyZeroIso A B).hom.app N =
      (andreQuillenHomologyModelIso A B 0).hom.app N ≫
        HomologicalComplex.homologyMap
          (((curriedTensor (ModuleCat.{u} B)).mapBifunctorSingleRowZeroNatIso N).hom.app _)
          (-((0 : ℕ) : ℤ)) ≫
        ((CotangentComplex.model A B).mapHomologyIsoOfDEqZero _ _
          (CotangentComplex.model_d_eq_zero A B (by simp) _)).hom ≫
        N ◁ (CotangentComplex.modelHomologyZeroIso A B).hom :=
  (rfl)

/-- If `A → B` is surjective, then André–Quillen homology in degree zero vanishes, since then
`Ω_(B/A) = 0`. -/
lemma isZero_andreQuillenHomology_zero_of_surjective (h : Function.Surjective (algebraMap A B))
    (N : ModuleCat.{u} B) : IsZero ((andreQuillenHomology A B 0).obj N) := by
  have : Subsingleton Ω[B⁄A] := KaehlerDifferential.subsingleton_of_surjective A B h
  exact (ModuleCat.isZero_of_subsingleton (ModuleCat.of B (TensorProduct B N Ω[B⁄A]))).of_iso
    ((andreQuillenHomologyZeroIso A B).app N)

end TauCeti.DerivedDeRham
