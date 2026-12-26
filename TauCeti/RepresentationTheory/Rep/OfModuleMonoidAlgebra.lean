/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.RepresentationTheory.Rep.Iso

/-!
# Morphisms out of the representation of a `k[G]`-module

The functor `Rep.ofModuleMonoidAlgebra` views a `k[G]`-module `N` as a representation of `G`. It is
additive, and the morphisms from its value on `N` to a representation `A` are the `k[G]`-linear maps
from `N` to the module of `A`. If `N` is free, they are the families of elements of `A` indexed by a
basis of `N`. This computes the complex of maps from a free resolution to `A`.

## Main definitions

* `Rep.ofModuleMonoidAlgebraHomLinearEquiv N A`: morphisms of representations out of a
  `k[G]`-module `N` as `k[G]`-linear maps.
* `Rep.ofModuleMonoidAlgebraHomEquivOfBasis β A`: for a basis `β` of `N`, the morphisms as families
  of elements of `A`, the values on the basis.

## Main results

* `Rep.ofModuleMonoidAlgebra_hom_smul`: a morphism out of the representation of a `k[G]`-module
  commutes with the action of `k[G]`.
-/

public section

noncomputable section

universe u v w

open CategoryTheory

open scoped MonoidAlgebra

namespace Rep

variable {k : Type u} {G : Type v} [CommRing k] [Monoid G]

instance : (ofModuleMonoidAlgebra.{w} (k := k) (G := G)).Additive := ⟨rfl⟩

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

/-- The linear map of a morphism has the values of the morphism. -/
@[simp]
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

/-- A morphism of representations out of a `k[G]`-module commutes with the action of `k[G]`. -/
theorem ofModuleMonoidAlgebra_hom_smul (f : ofModuleMonoidAlgebra.obj N ⟶ A) (r : k[G]) (x : N) :
    (f.hom (r • x : N) : A) = A.ρ.asAlgebraHom r (f.hom x) := by
  rw [← asModuleEquiv_ofModuleMonoidAlgebraHomLinearEquiv_apply, map_smul,
    Representation.asModuleEquiv_map_smul,
    asModuleEquiv_ofModuleMonoidAlgebraHomLinearEquiv_apply]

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
  rw [← asModuleEquiv_ofModuleMonoidAlgebraHomLinearEquiv_apply]
  simp [ofModuleMonoidAlgebraHomEquivOfBasis, Module.Basis.constr]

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

end Rep
