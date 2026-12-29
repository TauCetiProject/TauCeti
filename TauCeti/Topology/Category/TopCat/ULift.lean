/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Category.TopCat.ULift
public import TauCeti.Topology.Homeomorph.ULift

/-!
# Lifting continuous maps between universes

Given a continuous map from a bundled topological space to a space in a possibly different
universe, lift both spaces to their common universe. Pointwise agreement of two continuous maps
on a common source then gives a commuting square of lifted morphisms.
-/

public section

open CategoryTheory

namespace ContinuousMap

universe u v

variable {B X Y : TopCat.{u}} {T : Type v} [TopologicalSpace T]

/-- Lift the source and target of a continuous map to their common universe. -/
def uliftContinuousMap (f : C(X, T)) :
    TopCat.uliftFunctor.{v, u}.obj X ⟶ TopCat.of (ULift.{u} T) :=
  TopCat.ofHom <| Homeomorph.ulift.symm.toContinuousMap.comp
    (f.comp X.uliftFunctorObjHomeo.symm.toContinuousMap)

/-- The lifted map sends the lift of a point to the lift of its image. -/
theorem uliftContinuousMap_apply (f : C(X, T)) (x : X) :
    uliftContinuousMap f (X.uliftFunctorObjHomeo x) = ULift.up (f x) := (rfl)

/-- The continuous map underlying the lifted morphism. -/
@[simp]
theorem uliftContinuousMap_hom (f : C(X, T)) :
    (uliftContinuousMap f).hom = Homeomorph.ulift.symm.toContinuousMap.comp
      (f.comp X.uliftFunctorObjHomeo.symm.toContinuousMap) := (rfl)

/-- Pointwise agreement after precomposition gives equality of the lifted composites. -/
theorem uliftContinuousMap_comp_eq {i : B ⟶ X} {a : B ⟶ Y} (f : C(X, T)) (g : C(Y, T))
    (hfg : ∀ b, f (i b) = g (a b)) :
    TopCat.uliftFunctor.{v, u}.map i ≫ uliftContinuousMap f =
      TopCat.uliftFunctor.{v, u}.map a ≫ uliftContinuousMap g := by
  apply TopCat.ext
  intro q
  rw [TopCat.comp_app, TopCat.comp_app]
  obtain ⟨b, rfl⟩ := B.uliftFunctorObjHomeo.surjective q
  rw [TopCat.uliftFunctorObjHomeo_naturality_apply, TopCat.uliftFunctorObjHomeo_naturality_apply,
    uliftContinuousMap_apply, uliftContinuousMap_apply]
  exact congrArg ULift.up (hfg b)

end ContinuousMap
