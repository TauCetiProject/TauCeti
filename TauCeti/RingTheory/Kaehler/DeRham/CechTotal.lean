/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.CommAlgCat.Basic
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.Algebra.Category.ModuleCat.Limits
public import TauCeti.Algebra.Homology.DG.Algebra.Hom.CochainComplex
public import TauCeti.CategoryTheory.Sites.SheafCohomology.Cech.Total.Basic
public import TauCeti.RingTheory.Kaehler.DeRham.Basic

/-!
# The Čech–de Rham total complex of a presheaf of algebras

For a commutative ring `R`, the algebraic de Rham DG algebra `(ExteriorAlgebra A Ω[A⁄R], d_{A/R})`
of a commutative `R`-algebra `A` underlies an integer-graded cochain complex of `R`-modules via
`TauCeti.IsDGAlgebra.toCochainComplex`. Bundling `TauCeti.KaehlerDeRham.map` with
`TauCeti.DGAlgHom.toCochainMap` yields the functor
`TauCeti.KaehlerDeRham.cochainComplexFunctor R : CommAlgCat R ⥤ CochainComplex (ModuleCat R) ℤ`.

Given any category `C` with finite products, any indexed family `U : ι → C` (for instance, a
finite affine open cover of an `R`-scheme), and any presheaf of commutative `R`-algebras
`𝒪 : Cᵒᵖ ⥤ CommAlgCat R`, composing `𝒪` with `cochainComplexFunctor R` and feeding it into
`TauCeti.CategoryTheory.cechTotalComplexFunctor U` produces the **Čech–de Rham total complex**
`TauCeti.KaehlerDeRham.cechDeRhamTotalComplex R U 𝒪`.

This supplies the general-cover Čech–de Rham total complex and its refinement invariance for the
`GaussManinAndKatzPCurvature` roadmap (§0.0(3) and §3.3), reusing Tau Ceti's DG-algebra cochain
interface and total Čech complex API without duplicating bicomplex totalization.

## Main definitions

* `TauCeti.KaehlerDeRham.cochainComplexFunctor`: the functor sending a commutative `R`-algebra `A`
  to the cochain complex of `R`-modules underlying its algebraic de Rham DG algebra.
* `TauCeti.KaehlerDeRham.cechDeRhamTotalComplex`: the Čech–de Rham total complex of a presheaf of
  commutative `R`-algebras `𝒪 : Cᵒᵖ ⥤ CommAlgCat R` with respect to an indexed family `U : ι → C`.
* `TauCeti.KaehlerDeRham.cechDeRhamTotalComplexMap`: functoriality in morphisms of presheaves of
  commutative `R`-algebras.
* `TauCeti.KaehlerDeRham.cechDeRhamRefinementMap`: contravariant map on Čech–de Rham total
  complexes induced by a refinement `FormalCoproduct.mk _ U ⟶ FormalCoproduct.mk _ V`.
* `TauCeti.KaehlerDeRham.cechDeRhamRefinementHomotopy`: chain homotopy between any two refinement
  maps on Čech–de Rham total complexes.

## Main results

* `TauCeti.KaehlerDeRham.cechDeRhamTotalComplexMap_id`,
  `TauCeti.KaehlerDeRham.cechDeRhamTotalComplexMap_comp`: functoriality laws in `𝒪`.
* `TauCeti.KaehlerDeRham.cechDeRhamRefinementMap_id`,
  `TauCeti.KaehlerDeRham.cechDeRhamRefinementMap_naturality`: identity and naturality of
  refinement maps.
* `TauCeti.KaehlerDeRham.homologyMap_cechDeRhamRefinementMap_eq`: any two refinements induce the
  same map on total Čech–de Rham cohomology `H^n`.
-/

public section

noncomputable section

open CategoryTheory Limits Opposite

namespace TauCeti.KaehlerDeRham

universe r u w v c

section CochainFunctor

/-- The algebraic de Rham cochain complex as a functor from commutative `R`-algebras to
integer-graded cochain complexes of `R`-modules, lifted to universe `max r u w` so it admits
products indexed by types in universe `w`. -/
def cochainComplexFunctor (R : Type r) [CommRing R] :
    CommAlgCat.{u} R ⥤ CochainComplex (ModuleCat.{max r u w} R) ℤ where
  obj A := (isDGAlgebra R A).toCochainComplex.{r, u, max r u w}
  map {A B} f := (map f.hom).toCochainMap.{r, u, u, max r u w}
  map_id A := by
    change (map (AlgHom.id R A)).toCochainMap.{r, u, u, max r u w} =
      𝟙 (isDGAlgebra R A).toCochainComplex.{r, u, max r u w}
    rw [map_id, DGAlgHom.toCochainMap_id]
  map_comp {A B D} f g := by
    change (map (g.hom.comp f.hom)).toCochainMap.{r, u, u, max r u w} =
      (map f.hom).toCochainMap.{r, u, u, max r u w} ≫
        (map g.hom).toCochainMap.{r, u, u, max r u w}
    rw [map_comp, DGAlgHom.toCochainMap_comp.{r, u, u, u, max r u w}]

/-- On objects, `cochainComplexFunctor R` returns `(isDGAlgebra R A).toCochainComplex`. -/
@[simp]
theorem cochainComplexFunctor_obj (R : Type r) [CommRing R] (A : CommAlgCat.{u} R) :
    (cochainComplexFunctor.{r, u, w} R).obj A =
      (isDGAlgebra R A).toCochainComplex.{r, u, max r u w} :=
  (rfl)

/-- On morphisms, `cochainComplexFunctor R` acts by `(map f.hom).toCochainMap`, transported
along `cochainComplexFunctor_obj`. -/
theorem cochainComplexFunctor_map (R : Type r) [CommRing R] {A B : CommAlgCat.{u} R}
    (f : A ⟶ B) :
    (cochainComplexFunctor.{r, u, w} R).map f =
      eqToHom (cochainComplexFunctor_obj.{r, u, w} R A) ≫
        (map f.hom).toCochainMap.{r, u, u, max r u w} ≫
          eqToHom (cochainComplexFunctor_obj.{r, u, w} R B).symm := by
  change (map f.hom).toCochainMap.{r, u, u, max r u w} =
    eqToHom rfl ≫ (map f.hom).toCochainMap.{r, u, u, max r u w} ≫ eqToHom rfl
  simp

end CochainFunctor

section CechTotal

variable (R : Type r) [CommRing R]
variable {C : Type c} [Category.{v} C] [HasFiniteProducts C]
variable {ι κ : Type w}

/-- The **Čech–de Rham total complex** of a presheaf of commutative `R`-algebras
`𝒪 : Cᵒᵖ ⥤ CommAlgCat.{u} R` with respect to an indexed family `U : ι → C`. -/
def cechDeRhamTotalComplex (U : ι → C) (𝒪 : Cᵒᵖ ⥤ CommAlgCat.{u} R) :
    CochainComplex (ModuleCat.{max r u w} R) ℤ :=
  (TauCeti.CategoryTheory.cechTotalComplexFunctor U).obj
    (𝒪 ⋙ cochainComplexFunctor.{r, u, w} R)

/-- Unfolding `cechDeRhamTotalComplex` via `cechTotalComplexFunctor`. -/
theorem cechDeRhamTotalComplex_def (U : ι → C) (𝒪 : Cᵒᵖ ⥤ CommAlgCat.{u} R) :
    cechDeRhamTotalComplex R U 𝒪 =
      (TauCeti.CategoryTheory.cechTotalComplexFunctor U).obj
        (𝒪 ⋙ cochainComplexFunctor.{r, u, w} R) :=
  (rfl)

/-- A morphism of presheaves of commutative `R`-algebras `α : 𝒪 ⟶ 𝒪'` induces a cochain map on
Čech–de Rham total complexes. -/
def cechDeRhamTotalComplexMap (U : ι → C) {𝒪 𝒪' : Cᵒᵖ ⥤ CommAlgCat.{u} R} (α : 𝒪 ⟶ 𝒪') :
    cechDeRhamTotalComplex R U 𝒪 ⟶ cechDeRhamTotalComplex R U 𝒪' :=
  (TauCeti.CategoryTheory.cechTotalComplexFunctor U).map
    (Functor.whiskerRight α (cochainComplexFunctor.{r, u, w} R))

/-- The identity morphism of presheaves induces the identity on `cechDeRhamTotalComplex`. -/
@[simp]
theorem cechDeRhamTotalComplexMap_id (U : ι → C) (𝒪 : Cᵒᵖ ⥤ CommAlgCat.{u} R) :
    cechDeRhamTotalComplexMap R U (𝟙 𝒪) = 𝟙 (cechDeRhamTotalComplex R U 𝒪) := by
  change (TauCeti.CategoryTheory.cechTotalComplexFunctor U).map
      (Functor.whiskerRight (𝟙 𝒪) (cochainComplexFunctor.{r, u, w} R)) =
    𝟙 ((TauCeti.CategoryTheory.cechTotalComplexFunctor U).obj
      (𝒪 ⋙ cochainComplexFunctor.{r, u, w} R))
  rw [Functor.whiskerRight_id', CategoryTheory.Functor.map_id]

/-- `cechDeRhamTotalComplexMap` preserves composition of presheaf morphisms. -/
@[simp]
theorem cechDeRhamTotalComplexMap_comp (U : ι → C) {𝒪₁ 𝒪₂ 𝒪₃ : Cᵒᵖ ⥤ CommAlgCat.{u} R}
    (α : 𝒪₁ ⟶ 𝒪₂) (β : 𝒪₂ ⟶ 𝒪₃) :
    cechDeRhamTotalComplexMap R U (α ≫ β) =
      cechDeRhamTotalComplexMap R U α ≫ cechDeRhamTotalComplexMap R U β := by
  rw [cechDeRhamTotalComplexMap, Functor.whiskerRight_comp, Functor.map_comp]
  rfl

/-- A refinement `φ : FormalCoproduct.mk _ U ⟶ FormalCoproduct.mk _ V` of indexed families induces
a contravariant cochain map on Čech–de Rham total complexes. -/
def cechDeRhamRefinementMap {U : ι → C} {V : κ → C} (𝒪 : Cᵒᵖ ⥤ CommAlgCat.{u} R)
    (φ : FormalCoproduct.mk _ U ⟶ FormalCoproduct.mk _ V) :
    cechDeRhamTotalComplex R V 𝒪 ⟶ cechDeRhamTotalComplex R U 𝒪 :=
  TauCeti.CategoryTheory.cechTotalComplexMap (𝒪 ⋙ cochainComplexFunctor.{r, u, w} R) φ

/-- The identity refinement induces the identity on `cechDeRhamTotalComplex`. -/
@[simp]
theorem cechDeRhamRefinementMap_id (U : ι → C) (𝒪 : Cᵒᵖ ⥤ CommAlgCat.{u} R) :
    cechDeRhamRefinementMap R 𝒪 (𝟙 (FormalCoproduct.mk _ U)) =
      𝟙 (cechDeRhamTotalComplex R U 𝒪) :=
  TauCeti.CategoryTheory.cechTotalComplexMap_id (𝒪 ⋙ cochainComplexFunctor.{r, u, w} R)

/-- Refinement maps on Čech–de Rham total complexes are natural in the presheaf of algebras `𝒪`. -/
theorem cechDeRhamRefinementMap_naturality {U : ι → C} {V : κ → C}
    {𝒪 𝒪' : Cᵒᵖ ⥤ CommAlgCat.{u} R} (α : 𝒪 ⟶ 𝒪')
    (φ : FormalCoproduct.mk _ U ⟶ FormalCoproduct.mk _ V) :
    cechDeRhamRefinementMap R 𝒪 φ ≫ cechDeRhamTotalComplexMap R U α =
      cechDeRhamTotalComplexMap R V α ≫ cechDeRhamRefinementMap R 𝒪' φ :=
  ((TauCeti.CategoryTheory.cechTotalComplexNatTrans φ).naturality
    (Functor.whiskerRight α (cochainComplexFunctor.{r, u, w} R))).symm

/-- Any two refinement maps `φ, ψ : FormalCoproduct.mk _ U ⟶ FormalCoproduct.mk _ V` induce
homotopic cochain maps on Čech–de Rham total complexes. -/
def cechDeRhamRefinementHomotopy {U : ι → C} {V : κ → C} (𝒪 : Cᵒᵖ ⥤ CommAlgCat.{u} R)
    (φ ψ : FormalCoproduct.mk _ U ⟶ FormalCoproduct.mk _ V) :
    Homotopy (cechDeRhamRefinementMap R 𝒪 φ) (cechDeRhamRefinementMap R 𝒪 ψ) :=
  TauCeti.CategoryTheory.cechTotalComplexMapHomotopy (𝒪 ⋙ cochainComplexFunctor.{r, u, w} R) φ ψ

/-- Any two refinement maps between the same families induce the same map on total Čech–de Rham
cohomology `H^n`. -/
theorem homologyMap_cechDeRhamRefinementMap_eq {U : ι → C} {V : κ → C}
    (𝒪 : Cᵒᵖ ⥤ CommAlgCat.{u} R) (φ ψ : FormalCoproduct.mk _ U ⟶ FormalCoproduct.mk _ V)
    (n : ℤ) :
    HomologicalComplex.homologyMap (cechDeRhamRefinementMap R 𝒪 φ) n =
      HomologicalComplex.homologyMap (cechDeRhamRefinementMap R 𝒪 ψ) n :=
  (cechDeRhamRefinementHomotopy R 𝒪 φ ψ).homologyMap_eq n

end CechTotal

end TauCeti.KaehlerDeRham
