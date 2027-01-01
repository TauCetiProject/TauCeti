/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.FGModuleCat.Abelian
public import TauCeti.CategoryTheory.Inserter.Preadditive
public import TauCeti.CategoryTheory.Limits.Shapes.ZeroObjects
public import TauCeti.CategoryTheory.Preadditive.Indecomposable.Skeleton
public import TauCeti.CategoryTheory.Preadditive.Pi
public import TauCeti.RepresentationTheory.Species.Relabel
import TauCeti.Algebra.Category.FGModuleCat.Zero
import TauCeti.CategoryTheory.Limits.Shapes.ZeroMorphisms

/-!
# Additive structure and indecomposables of species representations

Addition of morphisms is computed at each vertex, so reindexing along any vertex map
is additive. The dimension vector detects zero objects. We use a skeleton of the full
subcategory of indecomposable representations to count isomorphism classes.
-/

public section

open CategoryTheory CategoryTheory.Limits

universe u v w

namespace TauCeti.Species

variable {ι : Type v} {κ : Type w} (S : Species.{u} ι)

/-- Reindexing the vertex spaces and structure maps preserves addition of morphisms. -/
instance additive_comapFunctor (f : κ → ι) : (S.comapFunctor f).Additive where
  map_add := rfl

/-- A representation is zero precisely when all vertex dimensions vanish. -/
@[simp]
theorem dimensionVector_eq_zero_iff (X : S.Rep) : S.dimensionVector X = 0 ↔ IsZero X := by
  have hz (i : ι) : S.dimensionVector X i = 0 ↔ IsZero (X.obj i) := by
    rw [dimensionVector_apply, Nat.cast_eq_zero, Module.finrank_zero_iff,
      FGModuleCat.isZero_iff_subsingleton]
  constructor
  · intro h
    apply (Inserter.proj _ _).isZero_of_isZero_obj
    exact IsZero.pi fun i ↦ (hz i).mp (congrFun h i)
  · intro h
    have hX : IsZero X.obj := (Inserter.proj _ _).map_isZero h
    exact funext fun i ↦ (hz i).mpr ((Pi.eval _ i).map_isZero hX)

/-- Isomorphism classes of indecomposable representations of a species. -/
abbrev IndecomposableClasses :=
  Skeleton (ObjectProperty.FullSubcategory (Indecomposable (C := S.Rep)))

end TauCeti.Species
