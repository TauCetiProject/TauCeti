/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Continuous.TopRep
public import TauCeti.RepresentationTheory.Continuous.Coinduced

/-!
# Coinduced topological representations in `TopRep`

Given a continuous group homomorphism `φ : J →ₜ* H` and a continuous `J`-representation `X` in
`TopRep`, this file packages the coinduction API from
`TauCeti.RepresentationTheory.Continuous.Coinduced` in the category `TopRep`:

* `TopRep.coind`: the coinduced topological representation `TopRep.of (X.ρ.coind φ)`.
* `TopRep.coindFunctor`: coinduction as a functor `TopRep k J ⥤ TopRep k H`.
* `TopRep.coindEvalOne`: evaluation at `1 : H` as a morphism `res φ (coind φ X) ⟶ X` in
  `TopRep k J`, natural in `X` (`TopRep.res_coindFunctor_map_comp_coindEvalOne`).
* `TopRep.coindEvalOneNatTrans`: evaluation at `1` as a natural transformation
  `coindFunctor k φ ⋙ resFunctor φ ⟶ 𝟭 (TopRep k J)`.
* `TopRep.coindIdIso`: when `φ = id` and the action on `X` is jointly continuous, evaluation at `1`
  is an isomorphism `coind (ContinuousMonoidHom.id J) X ≅ X`.

Adapted from the closed Tau Ceti PR #50128 by chrisflav.
-/

public section

open CategoryTheory

namespace TopRep

universe u v' v w

section Coind

variable {k : Type u} [Ring k] [TopologicalSpace k]
  {J : Type v'} [Group J] [TopologicalSpace J]
  {H : Type v} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]

/-- The coinduced topological representation `TopRep.of (X.ρ.coind φ)` along a continuous group
homomorphism `φ : J →ₜ* H`. -/
abbrev coind (φ : J →ₜ* H) (X : TopRep.{w} k J) : TopRep.{max v w} k H :=
  of (X.ρ.coind φ)

variable (k) in
/-- Coinduction along a continuous group homomorphism `φ : J →ₜ* H` as a functor
`TopRep.{w} k J ⥤ TopRep.{max v w} k H`. -/
@[expose]
def coindFunctor (φ : J →ₜ* H) : TopRep.{w} k J ⥤ TopRep.{max v w} k H where
  obj X := coind φ X
  map f := ofHom (ContRepresentation.coindMap φ f.hom)
  map_id X := hom_ext (ContRepresentation.coindMap_id φ X.ρ)
  map_comp f g := hom_ext (ContRepresentation.coindMap_comp φ g.hom f.hom)

/-- The object part of `TopRep.coindFunctor` is `TopRep.coind`. -/
@[simp]
theorem coindFunctor_obj (φ : J →ₜ* H) (X : TopRep.{w} k J) :
    (coindFunctor k φ).obj X = coind φ X :=
  (rfl)

/-- The morphism part of `TopRep.coindFunctor` is `ContRepresentation.coindMap`. -/
@[simp]
theorem coindFunctor_map_hom (φ : J →ₜ* H) {X Y : TopRep.{w} k J} (f : X ⟶ Y) :
    ((coindFunctor k φ).map f).hom = ContRepresentation.coindMap φ f.hom :=
  (rfl)

/-- Coinduction acts additively on coefficient maps. -/
instance (φ : J →ₜ* H) : (coindFunctor.{u, v', v, w} k φ).Additive where
  map_add {X Y f g} := by
    ext x
    apply Subtype.ext
    ext h
    exact (ContRepresentation.coindMap_apply_val_apply φ (f + g).hom x h).trans
      (congrArg₂ (· + ·) (ContRepresentation.coindMap_apply_val_apply φ f.hom x h)
        (ContRepresentation.coindMap_apply_val_apply φ g.hom x h)).symm

/-- Evaluation at `1 : H` as a morphism `res φ (coind φ X) ⟶ X` in `TopRep k J`, when `X.V`
already lies in the universe `max v w` of `C(H, X.V)`. -/
def coindEvalOne (φ : J →ₜ* H) (X : TopRep.{max v w} k J) :
    res (φ : J →* H) (coind φ X) ⟶ X :=
  ofHom (X.ρ.coindEvalOne φ)

/-- The underlying intertwining map of `TopRep.coindEvalOne` is
`ContRepresentation.coindEvalOne`. -/
@[simp]
theorem coindEvalOne_hom (φ : J →ₜ* H) (X : TopRep.{max v w} k J) :
    (coindEvalOne φ X).hom = X.ρ.coindEvalOne φ :=
  (rfl)

-- Not `@[simp]`: `simp` already proves it from `coindEvalOne_hom` and
-- `ContRepresentation.coindEvalOne_apply`.
/-- `TopRep.coindEvalOne` evaluates a coinduced function at `1`. -/
theorem coindEvalOne_apply (φ : J →ₜ* H) (X : TopRep.{max v w} k J) (f : X.ρ.coindV φ) :
    coindEvalOne φ X f = f.val 1 := by
  -- Unfold `TopRep` morphism application to `Hom.hom` so `coindEvalOne_hom` applies.
  change (coindEvalOne φ X).hom f = f.val 1
  simp

/-- Naturality of `TopRep.coindEvalOne` with respect to morphisms of `J`-representations. -/
theorem res_coindFunctor_map_comp_coindEvalOne (φ : J →ₜ* H) {X Y : TopRep.{max v w} k J}
    (f : X ⟶ Y) :
    (resFunctor (φ : J →* H)).map ((coindFunctor k φ).map f) ≫ coindEvalOne φ Y =
      coindEvalOne φ X ≫ f :=
  hom_ext (ContRepresentation.comp_coindEvalOne φ f.hom).symm

variable (k) in
/-- Evaluation at `1 : H` as a natural transformation from coinduction along `φ` followed by
restriction along `φ` to the identity functor of `TopRep k J`. Its component at `X` is
`TopRep.coindEvalOne φ X`. -/
def coindEvalOneNatTrans (φ : J →ₜ* H) :
    coindFunctor k φ ⋙ resFunctor (φ : J →* H) ⟶ 𝟭 (TopRep.{max v w} k J) where
  app X := coindEvalOne φ X
  naturality _ _ f := res_coindFunctor_map_comp_coindEvalOne φ f

/-- The component at `X` of `TopRep.coindEvalOneNatTrans` is `TopRep.coindEvalOne φ X`. -/
@[simp]
theorem coindEvalOneNatTrans_app (φ : J →ₜ* H) (X : TopRep.{max v w} k J) :
    (coindEvalOneNatTrans k φ).app X = coindEvalOne φ X :=
  (rfl)

/-- For `φ = id` on `J` and a jointly continuous action on `X`, coinduction is isomorphic to `X`
via evaluation at `1`. -/
def coindIdIso [IsTopologicalGroup J] (X : TopRep.{max v' w} k J)
    (hX : Continuous fun p : J × X.V ↦ X.ρ p.1 p.2) :
    coind (ContinuousMonoidHom.id J) X ≅ X where
  hom := coindEvalOne (ContinuousMonoidHom.id J) X
  inv := ofHom (ContRepresentation.coindIdEquiv X.ρ hX).symm.toContIntertwiningMap
  hom_inv_id := by
    refine hom_ext (DFunLike.ext _ _ fun f ↦ ?_)
    -- Unfold `TopRep` composition across `res (id J) _` to `coindEvalOne` and `coindIdEquiv`.
    change (ContRepresentation.coindIdEquiv X.ρ hX).symm
      (coindEvalOne (ContinuousMonoidHom.id J) X f) = f
    rw [coindEvalOne_apply, ← ContRepresentation.coindIdEquiv_apply X.ρ hX f]
    exact (ContRepresentation.coindIdEquiv X.ρ hX).symm_apply_apply f
  inv_hom_id := by
    refine hom_ext (DFunLike.ext _ _ fun x ↦ ?_)
    -- Unfold `TopRep` composition across `res (id J) _` to `coindEvalOne` and `coindIdEquiv`.
    change coindEvalOne (ContinuousMonoidHom.id J) X
      ((ContRepresentation.coindIdEquiv X.ρ hX).symm x) = x
    rw [coindEvalOne_apply, ← ContRepresentation.coindIdEquiv_apply X.ρ hX _]
    exact (ContRepresentation.coindIdEquiv X.ρ hX).apply_symm_apply x

/-- The forward morphism of `TopRep.coindIdIso` is evaluation at `1`. -/
@[simp]
theorem coindIdIso_hom [IsTopologicalGroup J] (X : TopRep.{max v' w} k J)
    (hX : Continuous fun p : J × X.V ↦ X.ρ p.1 p.2) :
    (coindIdIso X hX).hom = coindEvalOne (ContinuousMonoidHom.id J) X :=
  (rfl)

/-- The inverse morphism of `TopRep.coindIdIso` is the orbit-map inverse to evaluation at `1`. -/
@[simp]
theorem coindIdIso_inv [IsTopologicalGroup J] (X : TopRep.{max v' w} k J)
    (hX : Continuous fun p : J × X.V ↦ X.ρ p.1 p.2) :
    (coindIdIso X hX).inv =
      ofHom (ContRepresentation.coindIdEquiv X.ρ hX).symm.toContIntertwiningMap :=
  (rfl)

end Coind

end TopRep
