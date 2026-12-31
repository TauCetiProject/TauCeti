/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Bicategory.Grothendieck
public import TauCeti.Algebra.Homology.ModuleCat.DerivedCategory.Pseudofunctor
public import TauCeti.RingTheory.CotangentComplex.Basic

/-!
# The cotangent complex as a functor on the arrow category

A commutative square of rings from `A → B` to `A' → B'` induces a morphism from `L_(B/A)` to the
restriction of scalars of `L_(B'/A')` in `D(B)` (`Algebra.CotangentComplex.map`), adjoint to the
base change morphism `L_(B/A) ⊗^L_B B' ⟶ L_(B'/A')` (`Algebra.CotangentComplex.baseChangeMap`).
This file assembles these morphisms into a functor.

The cotangent complexes of different ring maps lie in different derived categories. So the target of
the functor is the category of pairs of a commutative ring `B` and an object of `D(B)`, the
Grothendieck construction of `CommRingCat.derivedRestrictScalarsPseudofunctor`. The functor
`Algebra.cotangentComplexFunctor` sends an arrow `A → B` to the pair `(B, L_(B/A))`. No truncation
is applied.

## Main definitions

* `Algebra.cotangentComplexFunctor`: the functor `(A → B) ↦ (B, L_(B/A))` on the arrow category of
  commutative rings.

## Main results

* `Algebra.cotangentComplexFunctor_obj_fiber` and `Algebra.cotangentComplexFunctor_map_fiber`: its
  values are the cotangent complexes and the morphisms `Algebra.CotangentComplex.map`.
* `Algebra.cotangentComplexFunctor_comp_forget`: it lies over the functor `(A → B) ↦ B`.

## References

* The Stacks Project, Section 92.6 (Tag 08QL).
-/

public section

noncomputable section

open CategoryTheory Pseudofunctor

universe w u

namespace Algebra

variable [∀ R : CommRingCat.{u}, HasDerivedCategory.{w} (ModuleCat.{u} R)]

/-- **The cotangent complex as a functor** on the arrow category of commutative rings. It sends
`A → B` to the pair of the ring `B` and the object `L_(B/A)` of `D(B)`, and a commutative square to
the pair of its map on targets and the morphism `Algebra.CotangentComplex.map`. The body is exposed
so that the values can be used as objects and morphisms of `D(B)`. -/
@[expose] def cotangentComplexFunctor : Arrow CommRingCat.{u} ⥤
    CoGrothendieck CommRingCat.derivedRestrictScalarsPseudofunctor.{w, u, u} where
  obj f :=
    letI := f.hom.hom.toAlgebra
    { base := f.right
      fiber := CotangentComplex f.left f.right }
  map {f g} φ :=
    letI := f.hom.hom.toAlgebra
    letI := g.hom.hom.toAlgebra
    { base := φ.right
      fiber := CotangentComplex.map φ.left.hom φ.right.hom
        (congrArg CommRingCat.Hom.hom φ.w).symm }
  -- In both laws, the last step composes with an identity whose object is a value of the
  -- pseudofunctor, which is by definition an object of `D(B)`.
  map_id f := by
    let := f.hom.hom.toAlgebra
    refine CoGrothendieck.Hom.ext _ _ rfl ?_
    rw [CoGrothendieck.categoryStruct_id_fiber,
      CommRingCat.derivedRestrictScalarsPseudofunctor_mapId, eqToHom_refl]
    exact CotangentComplex.map_id.trans (Category.comp_id _).symm
  map_comp {f g k} φ ψ := by
    let := f.hom.hom.toAlgebra
    let := g.hom.hom.toAlgebra
    let := k.hom.hom.toAlgebra
    refine CoGrothendieck.Hom.ext _ _ rfl ?_
    rw [CoGrothendieck.categoryStruct_comp_fiber,
      CommRingCat.derivedRestrictScalarsPseudofunctor_mapComp, eqToHom_refl]
    exact (CotangentComplex.map_comp φ.left.hom φ.right.hom
      (congrArg CommRingCat.Hom.hom φ.w).symm ψ.left.hom ψ.right.hom
      (congrArg CommRingCat.Hom.hom ψ.w).symm).trans (Category.comp_id _).symm

section

variable (f : Arrow CommRingCat.{u})

/-- The underlying ring of the value of `cotangentComplexFunctor` at `A → B` is `B`. -/
@[simp]
lemma cotangentComplexFunctor_obj_base :
    (cotangentComplexFunctor.{w}.obj f).base = f.right := (rfl)

/-- The value of `cotangentComplexFunctor` at `A → B` is the cotangent complex `L_(B/A)`. -/
@[simp]
lemma cotangentComplexFunctor_obj_fiber :
    letI := f.hom.hom.toAlgebra
    (cotangentComplexFunctor.{w}.obj f).fiber = CotangentComplex f.left f.right := (rfl)

variable {f} {g : Arrow CommRingCat.{u}} (φ : f ⟶ g)

/-- The value of `cotangentComplexFunctor` at a square lies over the map on targets. -/
@[simp]
lemma cotangentComplexFunctor_map_base :
    (cotangentComplexFunctor.{w}.map φ).base = φ.right := (rfl)

/-- The value of `cotangentComplexFunctor` at a square is the morphism of cotangent complexes
which it induces. -/
@[simp]
lemma cotangentComplexFunctor_map_fiber :
    letI := f.hom.hom.toAlgebra
    letI := g.hom.hom.toAlgebra
    (cotangentComplexFunctor.{w}.map φ).fiber =
      CotangentComplex.map φ.left.hom φ.right.hom (congrArg CommRingCat.Hom.hom φ.w).symm := (rfl)

end

/-- The functor `(A → B) ↦ (B, L_(B/A))` lies over the functor `(A → B) ↦ B`. -/
@[simp]
lemma cotangentComplexFunctor_comp_forget :
    cotangentComplexFunctor.{w, u} ⋙ CoGrothendieck.forget _ = Arrow.rightFunc := (rfl)

end Algebra
