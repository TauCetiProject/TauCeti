/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.CommAlgCat.Basic
public import TauCeti.Algebra.Homology.DG.Algebra.Category
public import TauCeti.Algebra.Homology.DG.Algebra.Hom.CochainComplex
public import TauCeti.RingTheory.Kaehler.DeRham.Basic

/-!
# The algebraic de Rham functor

The de Rham DG algebra of a commutative `R`-algebra `A` is `ExteriorAlgebra A Ω[A⁄R]`, with
the existing integer grading and exterior derivative. Algebra maps induce DG algebra maps.
This file bundles these constructions as `TauCeti.KaehlerDeRham.functor` (into `DGAlgCat R`) and
`TauCeti.KaehlerDeRham.cochainComplexFunctor` (into `CochainComplex (ModuleCat R) ℤ`), so a
diagram of commutative algebras gives a diagram of de Rham DG algebras or cochain complexes by
functor composition. In particular, this supplies the DG algebra step for polynomial forms on
simplices and the coefficient functor for Čech–de Rham total complexes.

The construction reuses `KaehlerDeRham.isDGAlgebra`, `map`, `map_id`, `map_comp`,
`IsDGAlgebra.toCochainComplex`, and `DGAlgHom.toCochainMap`.
It requires no characteristic or smoothness assumptions.
-/

public section

open CategoryTheory

universe u r w

namespace TauCeti.KaehlerDeRham

/-- The algebraic de Rham DG algebra, functorially in a commutative algebra over `R`. -/
noncomputable def functor (R : Type r) [CommRing R] :
    CommAlgCat.{u} R ⥤ DGAlgCat.{u} R where
  obj A := DGAlgCat.of R (A := ExteriorAlgebra A Ω[A⁄R]) (isDGAlgebra R A)
  map {A B} f := DGAlgCat.ofHom
    (A := ExteriorAlgebra A Ω[A⁄R]) (B := ExteriorAlgebra B Ω[B⁄R]) (map f.hom)
  map_id A := by
    apply DGAlgCat.hom_ext
    simp
  map_comp f g := by
    apply DGAlgCat.hom_ext
    simp

/-- The functor assigns the native de Rham DG algebra to each commutative algebra. -/
@[simp]
theorem functor_obj {R : Type r} [CommRing R] (A : CommAlgCat.{u} R) :
    (functor R).obj A = DGAlgCat.of R
      (A := ExteriorAlgebra A Ω[A⁄R]) (isDGAlgebra R A) := by
  simp only [functor]

/-- The underlying DG algebra map of the functor is the native de Rham map. -/
@[simp]
theorem functor_map_hom {R : Type r} [CommRing R] {A B : CommAlgCat.{u} R} (f : A ⟶ B) :
    HEq ((functor R).map f).hom (map f.hom) := by
  simp only [functor]
  exact heq_of_eq (DGAlgCat.hom_ofHom (map f.hom))

/-- The functor map is the native de Rham map transported along the object formulas. -/
theorem functor_map_eq {R : Type r} [CommRing R] {A B : CommAlgCat.{u} R} (f : A ⟶ B) :
    (functor R).map f = eqToHom (functor_obj A) ≫ DGAlgCat.ofHom (map f.hom) ≫
      eqToHom (functor_obj B).symm := by
  have hA : eqToHom (functor_obj A) =
      𝟙 (DGAlgCat.of R (A := ExteriorAlgebra A Ω[A⁄R]) (isDGAlgebra R A)) :=
    eqToHom_refl _ _
  have hB : eqToHom (functor_obj B).symm =
      𝟙 (DGAlgCat.of R (A := ExteriorAlgebra B Ω[B⁄R]) (isDGAlgebra R B)) :=
    eqToHom_refl _ _
  rw [hA, hB]
  simp only [functor, Category.id_comp, Category.comp_id]

/-- The algebraic de Rham cochain complex as a functor from commutative `R`-algebras to
integer-graded cochain complexes of `R`-modules, lifted to universe `max r u w` so it admits
products indexed by types in universe `w`. Exposed so its object and morphism formulas match
`(isDGAlgebra R A).toCochainComplex` and `(map f.hom).toCochainMap` directly without `eqToHom`. -/
@[expose]
noncomputable def cochainComplexFunctor (R : Type r) [CommRing R] :
    CommAlgCat.{u} R ⥤ CochainComplex (ModuleCat.{max r u w} R) ℤ where
  obj A := (isDGAlgebra R A).toCochainComplex.{r, u, max r u w}
  map {A B} f := (map f.hom).toCochainMap.{r, u, u, max r u w}
  map_id A := by
    simp only [CommAlgCat.hom_id, map_id, DGAlgHom.toCochainMap_id]
  map_comp {A B D} f g := by
    simp only [CommAlgCat.hom_comp, map_comp, DGAlgHom.toCochainMap_comp.{r, u, u, u, max r u w}]

/-- On objects, `cochainComplexFunctor R` returns `(isDGAlgebra R A).toCochainComplex`. -/
@[simp]
theorem cochainComplexFunctor_obj (R : Type r) [CommRing R] (A : CommAlgCat.{u} R) :
    (cochainComplexFunctor.{u, r, w} R).obj A =
      (isDGAlgebra R A).toCochainComplex.{r, u, max r u w} :=
  (rfl)

/-- On morphisms, `cochainComplexFunctor R` returns `(map f.hom).toCochainMap`. -/
@[simp]
theorem cochainComplexFunctor_map (R : Type r) [CommRing R] {A B : CommAlgCat.{u} R}
    (f : A ⟶ B) :
    (cochainComplexFunctor.{u, r, w} R).map f =
      (map f.hom).toCochainMap.{r, u, u, max r u w} :=
  (rfl)

end TauCeti.KaehlerDeRham
