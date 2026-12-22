/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.FGModuleCat.Reflection
public import TauCeti.RepresentationTheory.Species.Adjunction

/-!
# Indecomposable classes of an arrow and its right dual

For a bimodule finite on both sides, the tensor adjunction gives a reflection
bijection on indecomposable classes, including the two exceptional simples.
-/

public section

open CategoryTheory Comma

universe u

namespace TauCeti.Species.Arrow

/-- Isomorphism classes of indecomposable representations of a left-finite
arrow in the left-module convention. -/
abbrev IndecomposableClasses (M : Arrow.{u}) (h : M.FiniteLeft) :=
  Skeleton (ObjectProperty.FullSubcategory
    (Indecomposable (C := Comma (M.tensorFunctor h) (𝟭 _))))

variable {M : Arrow.{u}} (h : M.FiniteLeft) (hr : M.FiniteRight)

/-- The tensor functor of the right dual is additive. This specialization also applies
when the vertices in the tensor adjunction are written in terms of the original arrow. -/
instance rightDualTensorAdditive (hn : M.rightDual.FiniteLeft) :
    (M.rightDual.tensorFunctor hn).Additive :=
  let add (N : Arrow.{u}) (hn : N.FiniteLeft) : (N.tensorFunctor hn).Additive := inferInstance
  add M.rightDual hn

/-- Reflection on indecomposable classes, pairing the sink and transposed source simples. -/
noncomputable def rightDualIndecomposableEquiv :
    M.IndecomposableClasses h ≃
      M.rightDual.IndecomposableClasses (M.finiteLeft_rightDual_iff.mpr hr) :=
  (M.tensorAdjunction h hr).indecomposableSkeletonEquiv

/-- The sink simple goes to the transposed source simple. -/
@[simp]
theorem rightDualIndecomposableEquiv_atSink :
    rightDualIndecomposableEquiv h hr (toSkeleton ⟨_, indecomposable_atSink⟩) =
      toSkeleton ⟨_, (M.tensorAdjunction h hr).commaEquivalence.indecomposable_functor_obj
        indecomposable_atSource⟩ :=
  (M.tensorAdjunction h hr).indecomposableSkeletonEquiv_atSink

/-- An epic structure map gives the class of its sink reflection. -/
@[simp]
theorem rightDualIndecomposableEquiv_toSkeleton_of_epi {X : Comma (M.tensorFunctor h) (𝟭 _)}
    (hX : Indecomposable X) [Epi X.hom] :
    rightDualIndecomposableEquiv h hr (toSkeleton ⟨X, hX⟩) =
      toSkeleton ⟨_, (M.tensorAdjunction h hr).indecomposable_commaSinkReflection_obj_of_epi hX⟩ :=
  (M.tensorAdjunction h hr).indecomposableSkeletonEquiv_toSkeleton_of_epi hX

/-- The inverse reflection sends the transposed source simple to the sink simple. -/
@[simp]
theorem rightDualIndecomposableEquiv_symm_atSource :
    (rightDualIndecomposableEquiv h hr).symm
        (toSkeleton ⟨_, (M.tensorAdjunction h hr).commaEquivalence.indecomposable_functor_obj
          indecomposable_atSource⟩) =
      toSkeleton ⟨_, indecomposable_atSink⟩ :=
  (M.tensorAdjunction h hr).indecomposableSkeletonEquiv_symm_atSource

/-- A monic transpose gives the class of its source reflection under the inverse. -/
@[simp]
theorem rightDualIndecomposableEquiv_symm_toSkeleton_of_mono
    {Y : Comma (M.rightDual.tensorFunctor (M.finiteLeft_rightDual_iff.mpr hr)) (𝟭 _)}
    (hY : Indecomposable Y) [Mono ((M.tensorAdjunction h hr).commaEquivalence.inverse.obj Y).hom] :
    (rightDualIndecomposableEquiv h hr).symm (toSkeleton ⟨Y, hY⟩) =
      toSkeleton ⟨_,
        (M.tensorAdjunction h hr).indecomposable_commaSourceReflection_obj_of_mono hY⟩ :=
  (M.tensorAdjunction h hr).indecomposableSkeletonEquiv_symm_toSkeleton_of_mono hY

end TauCeti.Species.Arrow
