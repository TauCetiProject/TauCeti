/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Unramified.Basic
public import TauCeti.Algebra.Homology.Bifunctor.TwoTermSupport
public import TauCeti.Algebra.Homology.Embedding.CochainComplex
public import TauCeti.Algebra.Homology.HomologicalComplex.RightExact
public import TauCeti.Algebra.Homology.ModuleCat.KFlat.DerivabilityStructure
public import TauCeti.Algebra.Homology.Monoidal.KFlat.LeftDerivedTensor.Basic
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

* `TauCeti.DerivedDeRham.isZero_andreQuillenHomology_zero`: if `B` is formally unramified over
  `A`, then `D_0(B|A, N) = 0`.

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
A `B`-linear map of coefficients `N ⟶ N'` induces the map `D_n(B|A, N) ⟶ D_n(B|A, N')`. Its values
and maps are cohomology objects and maps of the derived category (`andreQuillenHomology_obj`,
`andreQuillenHomology_map`). -/
@[expose] def andreQuillenHomology (n : ℕ) : ModuleCat.{u} B ⥤ ModuleCat.{u} B :=
  DerivedCategory.singleFunctor _ 0 ⋙
    (derivedTensor (ModuleCat.{u} B)).flip.obj (CotangentComplex A B) ⋙
      DerivedCategory.homologyFunctor _ (-n)

/-- `D_n(B|A, N)` is the cohomology in degree `-n` of the derived tensor product of `N`, placed in
degree zero, with the cotangent complex. -/
lemma andreQuillenHomology_obj (n : ℕ) (N : ModuleCat.{u} B) :
    (andreQuillenHomology A B n).obj N = (DerivedCategory.homologyFunctor _ (-n)).obj
      (((derivedTensor (ModuleCat.{u} B)).obj
        ((DerivedCategory.singleFunctor _ 0).obj N)).obj (CotangentComplex A B)) :=
  (rfl)

/-- The map `D_n(B|A, N) ⟶ D_n(B|A, N')` induced by a map of coefficients `f : N ⟶ N'` is the map on
cohomology in degree `-n` induced by the derived tensor product of `f`, placed in degree zero, with
the cotangent complex. -/
lemma andreQuillenHomology_map (n : ℕ) {N N' : ModuleCat.{u} B} (f : N ⟶ N') :
    (andreQuillenHomology A B n).map f = (DerivedCategory.homologyFunctor _ (-n)).map
      (((derivedTensor (ModuleCat.{u} B)).map
        ((DerivedCategory.singleFunctor _ 0).map f)).app (CotangentComplex A B)) :=
  (rfl)

/-- **André–Quillen homology on the differential model.** `D_n(B|A, N)` is the cohomology in degree
`-n` of the tensor product of `N`, placed in degree zero, with the differential model of the
cotangent complex, naturally in `N`. The model is K-flat, so its derived tensor product with `N`
is the ordinary tensor product of complexes: this is the partial counit of the derived tensor
product at the model, an isomorphism natural in the first variable. -/
def andreQuillenHomologyModelIso (n : ℕ) :
    andreQuillenHomology A B n ≅ (HomologicalComplex.single _ (.up ℤ) 0 ⋙
      tensorRight (CotangentComplex.model A B)) ⋙ HomologicalComplex.homologyFunctor _ _ (-n) :=
  -- The partial counit relates `derivedTensor` at `Q.obj model`, which is `CotangentComplex A B` by
  -- definition (`Algebra.cotangentComplex_def`), with `curriedTensor` followed by `Q`, whose value
  -- at the model in the second variable is `tensorRight model ⋙ Q` by definition.
  Functor.isoWhiskerRight (DerivedCategory.singleFunctorIsoCompQ _ 0) _ ≪≫
    Functor.isoWhiskerLeft (HomologicalComplex.single _ (.up ℤ) 0)
      (Functor.isoWhiskerRight (asIso (Functor.bifunctorCounit₂
          (derivedTensorCounit (ModuleCat.{u} B)) (CotangentComplex.model A B))) _ ≪≫
        Functor.isoWhiskerLeft (tensorRight (CotangentComplex.model A B))
          (DerivedCategory.homologyFunctorFactors _ (-n)))

/-- The value of `andreQuillenHomologyModelIso` at `N`: the identification of `N`, placed in degree
zero in the derived category, with the localization of the single complex on `N`, followed by the
counit of the derived tensor product at the model and the identification of cohomology in the
derived category with the cohomology of complexes. -/
lemma andreQuillenHomologyModelIso_hom_app (n : ℕ) (N : ModuleCat.{u} B) :
    (andreQuillenHomologyModelIso A B n).hom.app N =
      (DerivedCategory.homologyFunctor _ (-n)).map
          (((derivedTensor (ModuleCat.{u} B)).map
            ((DerivedCategory.singleFunctorIsoCompQ _ 0).hom.app N)).app (CotangentComplex A B)) ≫
        (DerivedCategory.homologyFunctor _ (-n)).map
          (((derivedTensorCounit (ModuleCat.{u} B)).app
            ((HomologicalComplex.single _ (.up ℤ) 0).obj N)).app (CotangentComplex.model A B)) ≫
        (DerivedCategory.homologyFunctorFactors _ (-n)).hom.app _ :=
  (rfl)

/-- The component at `N` of `andreQuillenHomologyZeroIso`. -/
private def andreQuillenHomologyZeroIsoApp (N : ModuleCat.{u} B) :
    (andreQuillenHomology A B 0).obj N ≅ N ⊗ ModuleCat.of B Ω[B⁄A] :=
  (andreQuillenHomologyModelIso A B 0).app N ≪≫
    -- The tensor product of complexes `N[0] ⊗ model` is by definition the totalization
    -- `mapBifunctor` of `curriedTensor`, which is the source of `mapBifunctorSingleRowZeroNatIso`.
    (HomologicalComplex.homologyFunctor _ _ (-((0 : ℕ) : ℤ))).mapIso
      (((curriedTensor (ModuleCat.{u} B)).mapBifunctorSingleRowZeroNatIso N).app _) ≪≫
    (CotangentComplex.model A B).mapHomologyIsoOfDEqZero _ _
      (CochainComplex.d_eq_zero_of_isStrictlyLE (CotangentComplex.model A B) 0 (by simp) _) ≪≫
    (tensorLeft N).mapIso (((DerivedCategory.homologyFunctorFactors _ 0).app
      (CotangentComplex.model A B)).symm ≪≫ CotangentComplex.homologyZeroIso A B)

/-- **André–Quillen homology in degree zero.** `D_0(B|A, N) ≅ N ⊗_B Ω_(B/A)`, naturally in the
`B`-module `N`. On the differential model, the cohomology in degree zero of
`N ⊗_B (B ⊗_(P•) Ω_(P•/A))` is `N ⊗_B H⁰(B ⊗_(P•) Ω_(P•/A))`, by right exactness of the tensor
product, and `H⁰` of the model is `Ω_(B/A)`. -/
def andreQuillenHomologyZeroIso :
    andreQuillenHomology A B 0 ≅ tensorRight (ModuleCat.of B Ω[B⁄A]) :=
  NatIso.ofComponents (andreQuillenHomologyZeroIsoApp A B) (fun {N N'} f ↦ by
    have h₂ := Functor.mapBifunctorSingleRowZeroNatIso_hom_naturality
      (curriedTensor (ModuleCat.{u} B)) f (CotangentComplex.model A B)
    have h₃ := (CotangentComplex.model A B).mapHomologyIsoOfDEqZero_hom_naturality (-((0 : ℕ) : ℤ))
      ((curriedTensor (ModuleCat.{u} B)).map f)
      (CochainComplex.d_eq_zero_of_isStrictlyLE (CotangentComplex.model A B) 0 (by simp) _)
    simp only [andreQuillenHomologyZeroIsoApp, Iso.trans_hom, Functor.mapIso_hom, Iso.app_hom,
      Category.assoc]
    rw [(andreQuillenHomologyModelIso A B 0).hom.naturality_assoc f]
    simp only [Functor.comp_map, HomologicalComplex.homologyFunctor_map,
      ← HomologicalComplex.homologyMap_comp_assoc]
    rw [Functor.flip_obj_map, curriedTensor_map_app,
      HomologicalComplex.whiskerRight_eq_mapBifunctorMap, h₂,
      HomologicalComplex.homologyMap_comp_assoc, reassoc_of% h₃]
    simp [whisker_exchange])

/-- The value of `andreQuillenHomologyZeroIso` at `N`: the computation on the differential model
(`andreQuillenHomologyModelIso`), followed by the identification of the tensor product of complexes
with the single complex on `N` as the degreewise tensor product with `N`, the right exactness of
`N ⊗_B -` in degree zero (`HomologicalComplex.mapHomologyIsoOfDEqZero`) and the identification of
`H⁰` of the model with `Ω_(B/A)` (`Algebra.CotangentComplex.homologyZeroIso`). -/
lemma andreQuillenHomologyZeroIso_hom_app (N : ModuleCat.{u} B) :
    (andreQuillenHomologyZeroIso A B).hom.app N =
      (andreQuillenHomologyModelIso A B 0).hom.app N ≫
        HomologicalComplex.homologyMap
          (((curriedTensor (ModuleCat.{u} B)).mapBifunctorSingleRowZeroNatIso N).hom.app _)
          (-((0 : ℕ) : ℤ)) ≫
        ((CotangentComplex.model A B).mapHomologyIsoOfDEqZero _ _
          (CochainComplex.d_eq_zero_of_isStrictlyLE (CotangentComplex.model A B) 0 (by simp)
            _)).hom ≫
        N ◁ ((DerivedCategory.homologyFunctorFactors _ 0).inv.app (CotangentComplex.model A B) ≫
          (CotangentComplex.homologyZeroIso A B).hom) :=
  (rfl)

/-- If `B` is formally unramified over `A`, for instance a quotient or a localization of `A`,
then André–Quillen homology in degree zero vanishes, since then `Ω_(B/A) = 0`. -/
lemma isZero_andreQuillenHomology_zero [FormallyUnramified A B] (N : ModuleCat.{u} B) :
    IsZero ((andreQuillenHomology A B 0).obj N) :=
  ((tensorLeft N).map_isZero
    (ModuleCat.isZero_of_subsingleton (ModuleCat.of B Ω[B⁄A]))).of_iso
      ((andreQuillenHomologyZeroIso A B).app N)

end TauCeti.DerivedDeRham
