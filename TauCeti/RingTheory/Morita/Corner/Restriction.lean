/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Morita.Corner.Basic

/-!
# Elements of restriction through a corner ring

For an idempotent `e` and a map `φ : A →+* eBe`, the composite of the corner functor and
restriction of scalars has carrier `eM`. This file supplies its inclusion, constructors,
projection, and compatibility with scalar actions and module homomorphisms.
-/

public section

open CategoryTheory
open scoped Pointwise

namespace IsIdempotentElem.CornerRestriction

universe u₁ u₂ v

variable {A : Type u₁} {B : Type u₂} [Ring A] [Ring B] {e : B}
  (he : IsIdempotentElem e) (φ : A →+* he.Corner) (M : ModuleCat.{v} B)

/-- Inclusion of the restricted corner piece into its original module. -/
def inclusion : (ModuleCat.restrictScalars φ).obj (he.cornerFunctor.obj M) →+ M :=
  (e • (⊤ : Submodule ℤ M)).subtype.toAddMonoidHom

/-- Inclusion reads the underlying vector of a corner element. This equation is not a simp
rule, so simplification can use the inclusion API without exposing subtype projections. -/
theorem inclusion_apply (x : (ModuleCat.restrictScalars φ).obj (he.cornerFunctor.obj M)) :
    inclusion he φ M x = x.val := (rfl)

/-- Inclusion of a restricted corner piece is injective. -/
theorem inclusion_injective : Function.Injective (inclusion he φ M) :=
  Subtype.val_injective

variable {he φ M}

/-- Elements of a restricted corner piece are determined by their inclusions. -/
@[ext]
theorem ext {x y : (ModuleCat.restrictScalars φ).obj (he.cornerFunctor.obj M)}
    (h : inclusion he φ M x = inclusion he φ M y) : x = y :=
  inclusion_injective he φ M h

/-- A vector fixed by the idempotent defines an element of the restricted corner piece. -/
def mk (x : M) (hx : e • x = x) :
    (ModuleCat.restrictScalars φ).obj (he.cornerFunctor.obj M) :=
  ⟨x, he.mem_smul_top_iff_smul_eq_self.mpr hx⟩

/-- Including a constructed corner vector returns the original vector. -/
@[simp]
theorem inclusion_mk (x : M) (hx : e • x = x) :
    inclusion he φ M (mk x hx) = x := (rfl)

/-- The idempotent fixes every vector in the restricted corner piece. -/
@[simp]
theorem smul_inclusion (x : (ModuleCat.restrictScalars φ).obj (he.cornerFunctor.obj M)) :
    e • inclusion he φ M x = inclusion he φ M x :=
  he.smul_eq_self_of_mem_smul_top x.property

/-- Projection onto a restricted corner piece is the action of the idempotent. -/
def proj : M →+ (ModuleCat.restrictScalars φ).obj (he.cornerFunctor.obj M) where
  toFun x := mk (e • x) (by rw [smul_smul, he.eq])
  map_zero' := Subtype.ext (smul_zero e)
  map_add' x y := Subtype.ext (smul_add e x y)

/-- Including a projection gives the action of the idempotent. -/
@[simp]
theorem inclusion_proj (x : M) : inclusion he φ M (proj x) = e • x := (rfl)

/-- Projection is a retraction of inclusion. -/
@[simp]
theorem proj_inclusion (x : (ModuleCat.restrictScalars φ).obj (he.cornerFunctor.obj M)) :
    proj (inclusion he φ M x) = x := by
  apply ext
  exact smul_inclusion x

/-- Scalars on the restricted piece act through their image in the corner ring. This equation
is not a simp rule: restriction of scalars already simplifies the scalar action. -/
theorem inclusion_smul (a : A)
    (x : (ModuleCat.restrictScalars φ).obj (he.cornerFunctor.obj M)) :
    inclusion he φ M (a • x) = (φ a).val • inclusion he φ M x :=
  (congrArg Subtype.val (ModuleCat.restrictScalars.smul_def φ a x)).trans
    (IsIdempotentElem.Corner.coe_smul _ _ x)

/-- Restricted homomorphisms act by applying the original homomorphism to each vector. This
equation is not a simp rule: simplification already unfolds the composite functor on maps. -/
theorem inclusion_map {N : ModuleCat.{v} B} (f : M ⟶ N)
    (x : (ModuleCat.restrictScalars φ).obj (he.cornerFunctor.obj M)) :
    inclusion he φ N ((he.cornerFunctor ⋙ ModuleCat.restrictScalars φ).map f x) =
      f (inclusion he φ M x) :=
  he.coe_cornerFunctor_map_hom_apply f x

end IsIdempotentElem.CornerRestriction
