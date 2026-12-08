/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.CommAlgCat.Basic
public import TauCeti.Algebra.Homology.DG.Algebra.Category
public import TauCeti.RingTheory.Kaehler.DeRham.Basic

/-!
# The algebraic de Rham functor

The de Rham DG algebra of a commutative `R`-algebra `A` is `ExteriorAlgebra A Ω[A⁄R]`, with
the existing integer grading and exterior derivative. Algebra maps induce DG algebra maps.
This file bundles these constructions as `TauCeti.KaehlerDeRham.functor`, so a diagram of
commutative algebras gives a diagram of de Rham DG algebras by functor composition. In
particular, this supplies the DG algebra step for polynomial forms on simplices.

The construction reuses `KaehlerDeRham.isDGAlgebra`, `map`, `map_id` and `map_comp`.
It requires no characteristic or smoothness assumptions.
-/

public section

open CategoryTheory

universe u r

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
  -- Within this module the object formulas are definitionally reflexive, so the
  -- transports are definitionally identity morphisms by the definition of eqToHom.
  change DGAlgCat.ofHom (map f.hom) =
    (𝟙 (DGAlgCat.of R (A := ExteriorAlgebra A Ω[A⁄R]) (isDGAlgebra R A))) ≫
      DGAlgCat.ofHom (map f.hom) ≫
        (𝟙 (DGAlgCat.of R (A := ExteriorAlgebra B Ω[B⁄R]) (isDGAlgebra R B)))
  simp only [Category.id_comp, Category.comp_id]

end TauCeti.KaehlerDeRham
