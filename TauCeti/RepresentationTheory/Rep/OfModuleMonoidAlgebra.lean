/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Preadditive.Projective.Resolution
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.RepresentationTheory.Rep.Iso
import TauCeti.CategoryTheory.Abelian.Projective.Resolution

/-!
# Morphisms and projective resolutions from `k[G]`-modules

The functor `Rep.ofModuleMonoidAlgebra` views a `k[G]`-module `N` as a representation of `G`. It is
additive, and the morphisms from its value on `N` to a representation `A` are the `k[G]`-linear maps
from `N` to the module of `A`. If `N` is free, they are the families of elements of `A` indexed by a
basis of `N`. This computes the complex of maps from a free resolution to `A`.
The lemmas `Rep.ofModuleMonoidAlgebra_map_hom_apply` and
`Rep.ofModuleMonoidAlgebra_map_hom_apply_eq` evaluate mapped morphisms and their equalities.
`Rep.equivalenceModuleMonoidAlgebra_unitIso_inv_app_hom_apply` evaluates the inverse unit.
For a monoid `G` and a commutative ring `k`, this functor also transports projective resolutions.

## Main definitions

* `Rep.ofModuleMonoidAlgebraHomLinearEquiv N A`: morphisms of representations out of a
  `k[G]`-module `N` as `k[G]`-linear maps.
* `Rep.ofModuleMonoidAlgebraHomEquivOfBasis β A`: for a basis `β` of `N`, the morphisms as families
  of elements of `A`, the values on the basis.
* `Rep.projectiveResolutionOfModuleMonoidAlgebra Y P`: the resolution of `Y` from a projective
  resolution `P` of its module, with complex and term isomorphisms
  `Rep.projectiveResolutionOfModuleMonoidAlgebraComplexIso` and
  `Rep.projectiveResolutionOfModuleMonoidAlgebraTermIso`. The latter commute with the differentials
  (`Rep.projectiveResolutionOfModuleMonoidAlgebraTermIso_comm`) and identify the augmentation in
  degree zero (`Rep.projectiveResolutionOfModuleMonoidAlgebra_π_f_zero`).
-/

public section

noncomputable section

universe u v w

open CategoryTheory ComplexShape

open scoped MonoidAlgebra

namespace Rep

variable {k : Type u} {G : Type v} [CommRing k] [Monoid G]

/-- The functor from monoid algebra modules to representations preserves addition of morphisms. -/
instance : (ofModuleMonoidAlgebra.{w} (k := k) (G := G)).Additive := ⟨rfl⟩

/-- Viewing a module map as a morphism of representations preserves its values. -/
@[simp]
theorem ofModuleMonoidAlgebra_map_hom_apply {M N : ModuleCat.{w} k[G]} (f : M ⟶ N) (x : M) :
    (ofModuleMonoidAlgebra.map f).hom x = f.hom x :=
  -- Restriction of scalars keeps the underlying function of the module map.
  (rfl)

-- Simplify the equality before the value rule leaves its type on the restricted module.
/-- Equality of a mapped value with an element of `N` can be checked in `N` itself. -/
@[simp↓ high]
theorem ofModuleMonoidAlgebra_map_hom_apply_eq {M N : ModuleCat.{w} k[G]}
    (f : M ⟶ N) (x : M) (y : N) :
    (ofModuleMonoidAlgebra.map f).hom x = y ↔ f.hom x = y :=
  iff_of_eq (congrArg (fun z : N ↦ z = y) (ofModuleMonoidAlgebra_map_hom_apply f x))

-- Evaluate before Functor.comp_obj and Functor.id_obj simplify the types of the morphism.
/-- The inverse unit sends a module element to the corresponding vector of the representation. -/
@[simp↓ high]
theorem equivalenceModuleMonoidAlgebra_unitIso_inv_app_hom_apply (Y : Rep.{w} k G)
    (x : Y.ρ.asModule) :
    (equivalenceModuleMonoidAlgebra.unitIso.inv.app Y).hom x = Y.ρ.asModuleEquiv x :=
  -- The inverse of unitIsoAddEquiv forgets the restriction of scalars before asModuleEquiv.
  (rfl)

variable (N : ModuleCat.{w} k[G]) (A : Rep.{w} k G)

/-- The morphisms from the representation of a `k[G]`-module `N` to a representation `A` are the
`k[G]`-linear maps from `N` to the module of `A`. This is the adjunction of
`Rep.equivalenceModuleMonoidAlgebra`. -/
def ofModuleMonoidAlgebraHomLinearEquiv :
    (ofModuleMonoidAlgebra.obj N ⟶ A) ≃ₗ[k] (N →ₗ[k[G]] A.ρ.asModule) where
  __ := (equivalenceModuleMonoidAlgebra.symm.toAdjunction.homEquiv N A).trans ModuleCat.homEquiv
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable {N A}

-- Evaluate before the generic simplification of the outer asModuleEquiv.
/-- The linear map of a morphism has the values of the morphism. -/
@[simp↓ high]
theorem asModuleEquiv_ofModuleMonoidAlgebraHomLinearEquiv_apply
    (f : ofModuleMonoidAlgebra.obj N ⟶ A) (x : N) :
    A.ρ.asModuleEquiv (ofModuleMonoidAlgebraHomLinearEquiv N A f x) = f.hom x :=
  -- Both functors of the equivalence and its counit keep the underlying elements.
  (rfl)

/-- The morphism of a linear map has the values of the linear map. -/
@[simp]
theorem ofModuleMonoidAlgebraHomLinearEquiv_symm_apply_hom (f : N →ₗ[k[G]] A.ρ.asModule) (x : N) :
    ((ofModuleMonoidAlgebraHomLinearEquiv N A).symm f).hom x = A.ρ.asModuleEquiv (f x) := by
  rw [← asModuleEquiv_ofModuleMonoidAlgebraHomLinearEquiv_apply, LinearEquiv.apply_symm_apply]

variable {σ : Type*} (β : Module.Basis σ k[G] N)

variable (A) in
/-- The morphisms from the representation of a free `k[G]`-module to a representation `A` are the
families of elements of `A` indexed by a basis: a morphism corresponds to its values on the
basis. -/
def ofModuleMonoidAlgebraHomEquivOfBasis :
    (ofModuleMonoidAlgebra.obj N ⟶ A) ≃ₗ[k] (σ → A) :=
  ofModuleMonoidAlgebraHomLinearEquiv N A ≪≫ₗ (β.constr k).symm ≪≫ₗ
    .piCongrRight fun _ ↦ A.ρ.asModuleEquiv

/-- The family of a morphism consists of its values on the basis. -/
@[simp]
theorem ofModuleMonoidAlgebraHomEquivOfBasis_apply (f : ofModuleMonoidAlgebra.obj N ⟶ A) (s : σ) :
    ofModuleMonoidAlgebraHomEquivOfBasis A β f s = f.hom (β s) := by
  -- The inverse of basis extension evaluates at the basis vector.
  exact asModuleEquiv_ofModuleMonoidAlgebraHomLinearEquiv_apply f (β s)

/-- The description of the morphisms by a basis is natural in the target. -/
theorem ofModuleMonoidAlgebraHomEquivOfBasis_comp {B : Rep.{w} k G}
    (f : ofModuleMonoidAlgebra.obj N ⟶ A) (φ : A ⟶ B) :
    ofModuleMonoidAlgebraHomEquivOfBasis B β (f ≫ φ) =
      φ.hom ∘ ofModuleMonoidAlgebraHomEquivOfBasis A β f := by
  funext s
  rw [Function.comp_apply, ofModuleMonoidAlgebraHomEquivOfBasis_apply,
    ofModuleMonoidAlgebraHomEquivOfBasis_apply]
  exact comp_apply f φ (β s)

/-- The morphism of a family has the members of the family as its values on the basis. -/
@[simp]
theorem ofModuleMonoidAlgebraHomEquivOfBasis_symm_apply_hom (v : σ → A) (s : σ) :
    ((ofModuleMonoidAlgebraHomEquivOfBasis A β).symm v).hom (β s) = v s := by
  rw [← ofModuleMonoidAlgebraHomEquivOfBasis_apply, LinearEquiv.apply_symm_apply]

section MappedResolution

/-- The projective resolution of a representation obtained from its module resolution. -/
def projectiveResolutionOfModuleMonoidAlgebra (Y : Rep.{w} k G)
    (P : ProjectiveResolution (toModuleMonoidAlgebra.obj Y)) : ProjectiveResolution Y :=
  (ofModuleMonoidAlgebra.mapProjectiveResolution P).ofIso
    (equivalenceModuleMonoidAlgebra.unitIso.app Y).symm

/-- Changing the augmentation along the unit leaves the mapped complex unchanged. -/
def projectiveResolutionOfModuleMonoidAlgebraComplexIso (Y : Rep.{w} k G)
    (P : ProjectiveResolution (toModuleMonoidAlgebra.obj Y)) :
    (projectiveResolutionOfModuleMonoidAlgebra Y P).complex ≅
      ((ofModuleMonoidAlgebra.mapHomologicalComplex (down ℕ)).obj P.complex) :=
  -- The complex field of `ProjectiveResolution.ofIso` is the original complex.
  Iso.refl _

/-- The term isomorphisms from the mapped module resolution. -/
def projectiveResolutionOfModuleMonoidAlgebraTermIso (Y : Rep.{w} k G)
    (P : ProjectiveResolution (toModuleMonoidAlgebra.obj Y)) (n : ℕ) :
    (projectiveResolutionOfModuleMonoidAlgebra Y P).complex.X n ≅
      ofModuleMonoidAlgebra.obj (P.complex.X n) :=
  HomologicalComplex.Hom.isoApp (projectiveResolutionOfModuleMonoidAlgebraComplexIso Y P) n

/-- The hom component of the complex isomorphism in degree `n` is the term hom map. -/
@[simp]
theorem projectiveResolutionOfModuleMonoidAlgebraComplexIso_hom_f (Y : Rep.{w} k G)
    (P : ProjectiveResolution (toModuleMonoidAlgebra.obj Y)) (n : ℕ) :
    (projectiveResolutionOfModuleMonoidAlgebraComplexIso Y P).hom.f n =
      (projectiveResolutionOfModuleMonoidAlgebraTermIso Y P n).hom :=
  (rfl)

/-- The inv component of the complex isomorphism in degree `n` is the term inv map. -/
@[simp]
theorem projectiveResolutionOfModuleMonoidAlgebraComplexIso_inv_f (Y : Rep.{w} k G)
    (P : ProjectiveResolution (toModuleMonoidAlgebra.obj Y)) (n : ℕ) :
    (projectiveResolutionOfModuleMonoidAlgebraComplexIso Y P).inv.f n =
      (projectiveResolutionOfModuleMonoidAlgebraTermIso Y P n).inv :=
  (rfl)

/-- The term isomorphisms commute with the differentials. -/
@[reassoc]
theorem projectiveResolutionOfModuleMonoidAlgebraTermIso_comm (Y : Rep.{w} k G)
    (P : ProjectiveResolution (toModuleMonoidAlgebra.obj Y)) (n : ℕ) :
    (projectiveResolutionOfModuleMonoidAlgebraTermIso Y P (n + 1)).hom ≫
        ofModuleMonoidAlgebra.map (P.complex.d (n + 1) n) =
      (projectiveResolutionOfModuleMonoidAlgebra Y P).complex.d (n + 1) n ≫
        (projectiveResolutionOfModuleMonoidAlgebraTermIso Y P n).hom :=
  (projectiveResolutionOfModuleMonoidAlgebraComplexIso Y P).hom.comm (n + 1) n

/-- At degree zero the augmentation is the module augmentation followed by the inverse unit. -/
@[reassoc]
theorem projectiveResolutionOfModuleMonoidAlgebra_π_f_zero (Y : Rep.{w} k G)
    (P : ProjectiveResolution (toModuleMonoidAlgebra.obj Y)) :
    (projectiveResolutionOfModuleMonoidAlgebra Y P).π.f 0 =
      (projectiveResolutionOfModuleMonoidAlgebraTermIso Y P 0).hom ≫
        ofModuleMonoidAlgebra.map (P.π.f 0) ≫
        (equivalenceModuleMonoidAlgebra.unitIso.app Y).inv := by
  refine (ProjectiveResolution.ofIso_π_f_zero
    (ofModuleMonoidAlgebra.mapProjectiveResolution P)
    (equivalenceModuleMonoidAlgebra.unitIso.app Y).symm).trans ?_
  -- The term transport and the single-complex comparison at zero are identities.
  simp only [projectiveResolutionOfModuleMonoidAlgebraTermIso, HomologicalComplex.Hom.isoApp,
    projectiveResolutionOfModuleMonoidAlgebraComplexIso,
    Functor.id_obj, Functor.comp_obj,
    ChainComplex.single₀_obj_zero, Functor.mapProjectiveResolution_π, HomologicalComplex.comp_f,
    Functor.mapHomologicalComplex_obj_X, Functor.mapHomologicalComplex_map_f,
    HomologicalComplex.singleMapHomologicalComplex_hom_app_self, ChainComplex.single₀ObjXSelf,
    Iso.refl_hom, Iso.refl_inv, Category.comp_id, Iso.symm_hom, Iso.app_inv]
  exact (Category.id_comp (ofModuleMonoidAlgebra.map (P.π.f 0) ≫
    (equivalenceModuleMonoidAlgebra.unitIso.app Y).inv)).symm

end MappedResolution

end Rep
