/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.Types.Products
public import Mathlib.CategoryTheory.Sites.Whiskering
public import Mathlib.Topology.Sheaves.SheafCondition.Sites

/-!
# Sheaves on the empty open subspace

Mathlib's `TopCat.Sheaf.isTerminalOfEqEmpty` says that the sections of a sheaf over an empty open
form a terminal object. For a concrete coefficient category whose forgetful functor preserves
sheaves, the sections over an empty open therefore form a subsingleton. On the subspace `⊥` every
open is empty, so when the coefficient category has zero morphisms every sheaf on it is a zero
object.

## Main results

* `TopCat.Sheaf.subsingleton_obj_of_eq_empty`: the sections of a sheaf with values in a concrete
  category over an empty open form a subsingleton.
* `TopCat.Sheaf.surjective_app_of_nonempty_imp`: hence a morphism of sheaves is surjective on the
  sections over an open as soon as it is when that open is nonempty.
* `TopologicalSpace.Opens.isZero_sheaf_bot`: every sheaf on the empty open subspace is zero.
-/

public section

open CategoryTheory Limits Opposite TopologicalSpace

universe u uA vA

namespace TopCat.Sheaf

variable {X : TopCat.{u}} {D : Type*} [Category* D] {FD : D → D → Type*} {CD : D → Type*}
  [∀ X Y, FunLike (FD X Y) (CD X) (CD Y)] [ConcreteCategory D FD]

/-- Over an empty open `U`, the sections of a sheaf with values in a concrete category form a
subsingleton: viewed as a sheaf of types, its sections over `U` are a terminal object. -/
theorem subsingleton_obj_of_eq_empty
    [(Opens.grothendieckTopology X).HasSheafCompose (CategoryTheory.forget D)]
    (F : X.Sheaf D) {U : Opens X} (hU : (U : Set X) = ∅) :
    Subsingleton (ToType (F.obj.obj (op U))) :=
  (Types.isTerminalEquivUnique _ (isTerminalOfEqEmpty
    ((sheafCompose _ (CategoryTheory.forget D)).obj F) (SetLike.coe_injective hU))).instSubsingleton

/-- A morphism `f : F ⟶ G` of sheaves with values in a concrete category is surjective on the
sections over an open `U` whose source sections are nonempty, as soon as it is when `U` is
nonempty: over an empty `U` the target sections form a subsingleton. -/
theorem surjective_app_of_nonempty_imp
    [(Opens.grothendieckTopology X).HasSheafCompose (CategoryTheory.forget D)]
    {F G : X.Sheaf D} (f : F ⟶ G) {U : Opens X} [Nonempty (ToType (F.obj.obj (op U)))]
    (h : (U : Set X).Nonempty → Function.Surjective (f.hom.app (op U))) :
    Function.Surjective (f.hom.app (op U)) := by
  rcases (U : Set X).eq_empty_or_nonempty with hU | hU
  · have := subsingleton_obj_of_eq_empty G hU
    exact fun s ↦ ⟨Classical.arbitrary _, Subsingleton.elim _ _⟩
  · exact h hU

end TopCat.Sheaf

namespace TopologicalSpace.Opens

variable {X : TopCat.{u}} {A : Type uA} [Category.{vA} A]

/-- Every sheaf on the empty subspace is zero when the coefficient category has zero morphisms. -/
lemma isZero_sheaf_bot [HasZeroMorphisms A]
    (F : (TopCat.of (⊥ : Opens X)).Sheaf A) : IsZero F := by
  apply (IsZero.iff_id_eq_zero F).2
  apply Sheaf.hom_ext
  apply NatTrans.ext
  funext T
  have hT : T.unop = ⊥ := by
    apply Opens.ext
    ext x
    exact False.elim x.property
  exact (F.isTerminalOfEqEmpty hT).hom_ext _ _

end TopologicalSpace.Opens
