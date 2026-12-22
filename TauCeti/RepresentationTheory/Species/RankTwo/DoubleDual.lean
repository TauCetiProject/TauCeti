/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Species.RankTwo.Classes

/-!
# Representations of the mixed double dual

Evaluation identifies a left-finite arrow with the right dual of its left dual.
Tensoring this isomorphism with the source space transports representations without
changing either vertex space. This allows right-dual reflection to be used backwards
in the finite dualization argument of Dowbor, Ringel and Simson, *Hereditary artinian
rings of finite representation type*, Proposition 1, p. 233.
-/

public section

open CategoryTheory

universe u

namespace TauCeti.Species.Arrow

variable {M : Arrow.{u}} (h : M.FiniteLeft)

local notation "N" => M.leftDual.rightDual
local notation "hd" => M.leftDual.finiteLeft_rightDual_iff.mpr (M.finiteRight_leftDual_iff.mpr h)

/-- Replacing the arrow by the right dual of its left dual preserves the classes
of indecomposable representations. -/
noncomputable def doubleDualIndecomposableEquiv :
    M.IndecomposableClasses h ≃ (N).IndecomposableClasses hd := by
  let e := Comma.mapLeftIso (𝟭 _) (doubleDualTensorIso h)
  let P : ObjectProperty (Comma ((N).tensorFunctor hd) (𝟭 _)) := Indecomposable
  letI : P.IsClosedUnderIsomorphisms := ⟨fun i hi ↦ Indecomposable.of_iso hi i⟩
  exact (e.congrFullSubcategory (Q := P) (P := Indecomposable)
    (funext fun X ↦ propext (e.indecomposable_functor_obj_iff X))).skeletonIsoCat.objEquiv

/-- Forward transport on representatives is induced by evaluation on the arrow. -/
@[simp]
theorem doubleDualIndecomposableEquiv_toSkeleton {X : Comma (M.tensorFunctor h) (𝟭 _)}
    (hX : Indecomposable X) :
    doubleDualIndecomposableEquiv h (toSkeleton ⟨X, hX⟩) =
      toSkeleton ⟨_, (Comma.mapLeftIso (𝟭 _) (doubleDualTensorIso h)).indecomposable_functor_obj
        hX⟩ := by
  unfold doubleDualIndecomposableEquiv
  rw [IsoCat.objEquiv_apply]
  exact Functor.mapSkeleton_obj_toSkeleton _ _

/-- Inverse transport on representatives is induced by the inverse equivalence. -/
@[simp]
theorem doubleDualIndecomposableEquiv_symm_toSkeleton {Y : Comma ((N).tensorFunctor hd) (𝟭 _)}
    (hY : Indecomposable Y) :
    (doubleDualIndecomposableEquiv h).symm (toSkeleton ⟨Y, hY⟩) =
      toSkeleton ⟨_,
        (Comma.mapLeftIso (𝟭 _) (doubleDualTensorIso h)).symm.indecomposable_functor_obj hY⟩ := by
  rw [Equiv.symm_apply_eq, doubleDualIndecomposableEquiv_toSkeleton]
  exact congr_toSkeleton_of_iso
    (ObjectProperty.isoMk _ ((Comma.mapLeftIso (𝟭 _) (doubleDualTensorIso h)).counitIso.app Y).symm)

end TauCeti.Species.Arrow
