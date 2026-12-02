/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.CommAlgCat.BaseChange
public import TauCeti.RingTheory.WeilRestriction.Basic

/-!
# Points of an affine Weil restriction

`WeilRestriction.functor` evaluates the affine point functor after `CommAlgCat.extendScalars`.
`WeilRestriction.functorMap` gives contravariance in the coordinate algebra. These constructions
do not require the scalar extension to be finite or projective. For a finite projective extension
and a commutative coordinate algebra, `WeilRestriction.coyonedaIsoFunctor` identifies the point
functor with the one corepresented by `WeilRestriction`, using `WeilRestriction.homEquiv`.
See Stacks Project, Tag 05Y8.
-/

public section

open CategoryTheory
open scoped TensorProduct

universe u v w z

namespace TauCeti.Algebra.WeilRestriction

variable (k : Type u) (K : Type v) [CommRing k] [CommRing K] [Algebra k K]
variable (A : Type z) [Semiring A] [Algebra K A]

/-- The functor sending a test algebra `R` to the `K`-algebra homomorphisms
from `A` to `K ⊗[k] R`. For commutative `A`, these are the `R`-points of
the affine Weil restriction of `Spec A` along `k → K`. -/
noncomputable def functor : CommAlgCat.{w} k ⥤ Type (max v w z) where
  obj R := A →ₐ[K] K ⊗[k] R
  map f := TypeCat.ofHom fun x ↦ ((CommAlgCat.extendScalars k K).map f).hom.comp x
  map_id _ := ConcreteCategory.hom_ext _ _ fun _ ↦ by simp
  map_comp _ _ := ConcreteCategory.hom_ext _ _ fun _ ↦ by
    simp [Algebra.TensorProduct.map_id_comp, AlgHom.comp_assoc]

/-- The point type of `WeilRestriction.functor` at a test algebra `R`. -/
@[simp] theorem functor_obj {R : CommAlgCat.{w} k} :
    (functor k K A).obj R = (A →ₐ[K] K ⊗[k] R) := (rfl)

/-- A map of test algebras acts on Weil restriction points by postcomposition with its
scalar extension `Algebra.TensorProduct.lTensor`, under the identification
`WeilRestriction.functor_obj`. -/
@[simp↓] theorem functor_map_apply {R S : CommAlgCat.{w} k} (f : R ⟶ S)
    (x : (functor k K A).obj R) :
    (functor k K A).map f x =
      (Equiv.cast (functor_obj k K A (R := S))).symm
        ((Algebra.TensorProduct.lTensor K f.hom).comp
          (Equiv.cast (functor_obj k K A (R := R)) x)) := (rfl)

section CoordinateMaps

variable {K A} {B C : Type z} [Semiring B] [Algebra K B] [Semiring C] [Algebra K C]

/-- A coordinate algebra map `φ : B →ₐ[K] A` induces a map of affine Weil restriction
point functors in the opposite direction. -/
noncomputable def functorMap (φ : B →ₐ[K] A) : functor.{u, v, w, z} k K A ⟶ functor k K B where
  app R := TypeCat.ofHom fun x : (functor k K A).obj R ↦
    (Equiv.cast (functor_obj k K B (R := R))).symm
      ((Equiv.cast (functor_obj k K A (R := R)) x).comp φ)
  naturality R S f := ConcreteCategory.hom_ext _ _ fun x ↦ by
    simp only [types_comp_apply, TypeCat.ofHom_apply, ↓functor_map_apply,
      Equiv.apply_symm_apply, AlgHom.comp_assoc]

/-- The component of `WeilRestriction.functorMap` at `R` precomposes with `φ`. -/
@[simp↓] theorem functorMap_app (φ : B →ₐ[K] A) (R : CommAlgCat.{w} k)
    (x : (functor k K A).obj R) :
    (functorMap k φ).app R x =
      (Equiv.cast (functor_obj k K B (R := R))).symm
        ((Equiv.cast (functor_obj k K A (R := R)) x).comp φ) := (rfl)

/-- The identity on a coordinate algebra induces the identity on its Weil restriction
point functor `WeilRestriction.functor`. -/
@[simp] theorem functorMap_id : functorMap k (AlgHom.id K A) = 𝟙 (functor.{u, v, w, z} k K A) := by
  ext : 1
  funext R
  refine ConcreteCategory.hom_ext _ _ fun x ↦ ?_
  simp [-Equiv.cast_apply]

/-- Coordinate algebra maps act contravariantly on Weil restriction point functors. -/
@[simp] theorem functorMap_comp (ψ : C →ₐ[K] B) (φ : B →ₐ[K] A) :
    functorMap k (φ.comp ψ) = functorMap k φ ≫ functorMap k ψ := by
  ext : 1
  funext R
  refine ConcreteCategory.hom_ext _ _ fun x ↦ ?_
  simp [-Equiv.cast_apply, AlgHom.comp_assoc]

end CoordinateMaps

section Corepresentability

variable (A₀ : Type (max v z)) [CommRing A₀] [Algebra K A₀]
variable [Module.Finite k K] [Module.Projective k K]

/-- For a finite projective scalar extension, the point functor of the commutative coordinate
algebra `A₀` is corepresented by `WeilRestriction k K A₀`, via `WeilRestriction.homEquiv`. -/
noncomputable def coyonedaIsoFunctor :
    coyoneda.obj (Opposite.op (CommAlgCat.of k (WeilRestriction k K A₀))) ≅
      functor.{u, v, max u v z, max v z} k K A₀ :=
  Functor.CorepresentableBy.toIso
    { homEquiv := fun {R} ↦ ConcreteCategory.homEquiv.trans
        ((homEquiv k K A₀ R).trans (Equiv.cast (functor_obj k K A₀ (R := R))).symm)
      homEquiv_comp := fun {_ S} f g ↦ by
        simp only [Equiv.trans_apply, ↓functor_map_apply, Equiv.apply_symm_apply]
        exact congrArg (Equiv.cast (functor_obj k K A₀ (R := S))).symm
          (homEquiv_comp g.hom f.hom) }

/-- The corepresentability isomorphism sends an algebra map to the point it classifies under
`WeilRestriction.homEquiv`. -/
@[simp↓] theorem coyonedaIsoFunctor_hom_app_apply {R : CommAlgCat.{max u v z} k}
    {g : CommAlgCat.of k (WeilRestriction k K A₀) ⟶ R} :
    (coyonedaIsoFunctor k K A₀).hom.app R g =
      (Equiv.cast (functor_obj k K A₀ (R := R))).symm (homEquiv k K A₀ R g.hom) := (rfl)

end Corepresentability

end TauCeti.Algebra.WeilRestriction
