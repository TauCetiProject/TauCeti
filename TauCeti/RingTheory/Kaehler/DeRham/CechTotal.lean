/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.Algebra.Category.ModuleCat.Limits
public import Mathlib.Algebra.Homology.TotalComplexSymmetry
public import TauCeti.CategoryTheory.Sites.SheafCohomology.Cech.Total.Basic
public import TauCeti.RingTheory.Kaehler.DeRham.Functor

/-!
# The Čech–de Rham total complex of a presheaf of algebras

Given a commutative ring `R`, a category `C` with finite products, an indexed family `U : ι → C`,
and a presheaf of commutative `R`-algebras `𝒪 : Cᵒᵖ ⥤ CommAlgCat R`, composing `𝒪` with
`TauCeti.KaehlerDeRham.cochainComplexFunctor R` and feeding it into
`TauCeti.CategoryTheory.cechTotalComplexFunctor U` yields the **Čech–de Rham total complex
functor** `TauCeti.KaehlerDeRham.cechDeRhamTotalComplexFunctor R U` and its object value
`TauCeti.KaehlerDeRham.cechDeRhamTotalComplex R U 𝒪`.

Classically, when `C = Opens X` for an `R`-scheme `X` with structure presheaf `𝒪_X` and `U` is a
finite affine open cover whose finite intersections are also affine, the cohomology of this total
complex computes the algebraic de Rham cohomology of `X / R` (see R. Hartshorne, *On the de Rham
cohomology of algebraic varieties*, Publ. Math. IHÉS **45** (1975), Ch. II); that comparison is not
formalized here. Refinement maps, naturality, and refinement homotopies apply directly via
`TauCeti.CategoryTheory.cechTotalComplexMap` and `cechTotalComplexMapHomotopy` at
`P := 𝒪 ⋙ cochainComplexFunctor R`.

## Sign convention comparison

`TauCeti.CategoryTheory.cechTotalComplexFunctor` totalizes the Čech–de Rham bicomplex
`cechDeRhamBicomplex R U 𝒪` with Čech degree `a` first and de Rham degree `b` second, so its total
differential is `δ + (-1)^a d_dR`. Flipping the bicomplex (`(cechDeRhamBicomplex R U 𝒪).flip`)
puts de Rham degree `b` first and Čech degree `a` second, giving the convention `d_dR + (-1)^b δ`.
The canonical sign isomorphism `cechDeRhamTotalComplexFlipIso R U 𝒪` (via Mathlib's
`HomologicalComplex₂.totalFlipIso`) identifies the two total complexes.

## Main definitions

* `TauCeti.KaehlerDeRham.cechDeRhamBicomplex`: the zero-extended Čech–de Rham bicomplex.
* `TauCeti.KaehlerDeRham.cechDeRhamTotalComplexFunctor`: the functor sending a presheaf of
  commutative `R`-algebras `𝒪 : Cᵒᵖ ⥤ CommAlgCat R` to its Čech–de Rham total complex with respect
  to `U : ι → C`.
* `TauCeti.KaehlerDeRham.cechDeRhamTotalComplex`: the Čech–de Rham total complex of `𝒪` with
  respect to `U`.
* `TauCeti.KaehlerDeRham.cechDeRhamTotalComplexFlipIso`: canonical isomorphism between the
  `d_dR + (-1)^b δ` totalization (`(cechDeRhamBicomplex R U 𝒪).flip.total (ComplexShape.up ℤ)`)
  and `cechDeRhamTotalComplex R U 𝒪` (`δ + (-1)^a d_dR`).

## References

* R. Hartshorne, *On the de Rham cohomology of algebraic varieties*, Publ. Math. IHÉS **45**
  (1975), 5–99, Ch. II.
-/

public section

noncomputable section

open CategoryTheory Limits Opposite

namespace TauCeti.KaehlerDeRham

universe r u w v c

section CechTotal

variable (R : Type r) [CommRing R]
variable {C : Type c} [Category.{v} C] [HasFiniteProducts C]
variable {ι : Type w}

/-- The zero-extended Čech–de Rham bicomplex of a presheaf of commutative `R`-algebras
`𝒪 : Cᵒᵖ ⥤ CommAlgCat.{u} R` with respect to an indexed family `U : ι → C`, with Čech degree
first and de Rham degree second. -/
def cechDeRhamBicomplex (U : ι → C) (𝒪 : Cᵒᵖ ⥤ CommAlgCat.{u} R) :
    HomologicalComplex₂ (ModuleCat.{max r u w} R) (ComplexShape.up ℤ) (ComplexShape.up ℤ) :=
  ((cechComplexFunctor U).obj
    (𝒪 ⋙ cochainComplexFunctor.{u, r, w} R)).extend ComplexShape.embeddingUpNat

/-- Definitional unfolding of `cechDeRhamBicomplex`. -/
theorem cechDeRhamBicomplex_def (U : ι → C) (𝒪 : Cᵒᵖ ⥤ CommAlgCat.{u} R) :
    cechDeRhamBicomplex R U 𝒪 =
      ((cechComplexFunctor U).obj
        (𝒪 ⋙ cochainComplexFunctor.{u, r, w} R)).extend ComplexShape.embeddingUpNat :=
  (rfl)

/-- The **Čech–de Rham total complex functor** sending a presheaf of commutative `R`-algebras
`𝒪 : Cᵒᵖ ⥤ CommAlgCat.{u} R` to its Čech–de Rham total complex with respect to `U : ι → C`. -/
def cechDeRhamTotalComplexFunctor (U : ι → C) :
    (Cᵒᵖ ⥤ CommAlgCat.{u} R) ⥤ CochainComplex (ModuleCat.{max r u w} R) ℤ :=
  (Functor.whiskeringRight Cᵒᵖ (CommAlgCat.{u} R)
    (CochainComplex (ModuleCat.{max r u w} R) ℤ)).obj (cochainComplexFunctor.{u, r, w} R) ⋙
    TauCeti.CategoryTheory.cechTotalComplexFunctor U

/-- The **Čech–de Rham total complex** of a presheaf of commutative `R`-algebras
`𝒪 : Cᵒᵖ ⥤ CommAlgCat.{u} R` with respect to an indexed family `U : ι → C`. -/
def cechDeRhamTotalComplex (U : ι → C) (𝒪 : Cᵒᵖ ⥤ CommAlgCat.{u} R) :
    CochainComplex (ModuleCat.{max r u w} R) ℤ :=
  (cechDeRhamTotalComplexFunctor R U).obj 𝒪

/-- Unfolding `cechDeRhamTotalComplex` via `cechTotalComplexFunctor`. -/
theorem cechDeRhamTotalComplex_def (U : ι → C) (𝒪 : Cᵒᵖ ⥤ CommAlgCat.{u} R) :
    cechDeRhamTotalComplex R U 𝒪 =
      (TauCeti.CategoryTheory.cechTotalComplexFunctor U).obj
        (𝒪 ⋙ cochainComplexFunctor.{u, r, w} R) :=
  (rfl)

/-- `cechDeRhamTotalComplex R U 𝒪` is the total complex of `cechDeRhamBicomplex R U 𝒪`. -/
theorem cechDeRhamTotalComplex_eq_total (U : ι → C) (𝒪 : Cᵒᵖ ⥤ CommAlgCat.{u} R) :
    cechDeRhamTotalComplex R U 𝒪 =
      (cechDeRhamBicomplex R U 𝒪).total (ComplexShape.up ℤ) :=
  (rfl)

/-- Canonical sign isomorphism comparing the flipped totalization (differential `d_dR + (-1)^b δ`)
with `cechDeRhamTotalComplex R U 𝒪` (differential `δ + (-1)^a d_dR`). -/
def cechDeRhamTotalComplexFlipIso (U : ι → C) (𝒪 : Cᵒᵖ ⥤ CommAlgCat.{u} R) :
    (cechDeRhamBicomplex R U 𝒪).flip.total (ComplexShape.up ℤ) ≅
      cechDeRhamTotalComplex R U 𝒪 :=
  (cechDeRhamBicomplex R U 𝒪).totalFlipIso (ComplexShape.up ℤ)

end CechTotal

end TauCeti.KaehlerDeRham
