/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.Grp.Limits
public import Mathlib.Topology.ContinuousMap.Algebra
public import Mathlib.Topology.Sheaves.Sheaf
import Mathlib.Topology.Sheaves.Forget
import Mathlib.Topology.Sheaves.LocalPredicate

/-!
# The sheaf of continuous maps to a topological abelian group

For a topological space `X` and a topological abelian group `A`, the groups `C(U, A)` form a sheaf
of abelian groups on `X`. Mathlib has the sheaf of types `TopCat.sheafToTop`, and the presheaf of
abelian groups on schemes `AlgebraicGeometry.continuousMapPresheafAb`, whose form is followed here.

## Main definitions

* `TopCat.continuousMapAddCommGrpSheaf`: the sheaf `U ↦ C(U, A)` of abelian groups on `X`.
-/

public section

open CategoryTheory TopologicalSpace Opposite

universe u v

namespace TopCat

variable (X : TopCat.{u}) (A : Type v) [TopologicalSpace A] [AddCommGroup A]
  [IsTopologicalAddGroup A]

/-- The presheaf of abelian groups `U ↦ C(U, A)`; its restriction maps are the restrictions of
continuous maps. -/
@[expose] def continuousMapAddCommGrpPresheaf : X.Presheaf AddCommGrpCat.{max u v} where
  obj U := AddCommGrpCat.of C(U.unop, A)
  map i := AddCommGrpCat.ofHom (ContinuousMap.compAddMonoidHom' (.inclusion i.unop.le))

@[simp]
theorem continuousMapAddCommGrpPresheaf_obj (U : (Opens X)ᵒᵖ) :
    (continuousMapAddCommGrpPresheaf X A).obj U = AddCommGrpCat.of C(U.unop, A) :=
  (rfl)

variable {X A} in
@[simp]
theorem continuousMapAddCommGrpPresheaf_map_apply {U V : (Opens X)ᵒᵖ} (i : U ⟶ V)
    (f : C(U.unop, A)) :
    (continuousMapAddCommGrpPresheaf X A).map i f = f.comp (.inclusion i.unop.le) :=
  (rfl)

/-- Continuous maps to `A` glue: the presheaf `U ↦ C(U, A)` is a sheaf. -/
theorem isSheaf_continuousMapAddCommGrpPresheaf :
    (continuousMapAddCommGrpPresheaf X A).IsSheaf := by
  -- The underlying presheaf of types is the presheaf of functions that satisfy the local predicate
  -- of continuity.
  let e : subpresheafToTypes (continuousPrelocal X A) ≅
      continuousMapAddCommGrpPresheaf X A ⋙ forget AddCommGrpCat :=
    NatIso.ofComponents fun U ↦
      { hom := ↾fun f ↦ (⟨f.val, f.property⟩ : C(U.unop, A))
        inv := ↾fun f : C(U.unop, A) ↦ ⟨f, f.continuous⟩ }
  refine (Presheaf.isSheaf_iff_isSheaf_comp' (forget AddCommGrpCat.{max u v})
    (continuousMapAddCommGrpPresheaf X A)).mpr ?_
  exact (CategoryTheory.Presheaf.isSheaf_of_iso_iff e).mp
    (subpresheafToTypes.isSheaf (continuousLocal X A))

/-- The sheaf of abelian groups `U ↦ C(U, A)` of continuous maps to a topological abelian group
`A`. -/
@[expose] def continuousMapAddCommGrpSheaf : X.Sheaf AddCommGrpCat.{max u v} :=
  ⟨continuousMapAddCommGrpPresheaf X A, isSheaf_continuousMapAddCommGrpPresheaf X A⟩

@[simp]
theorem continuousMapAddCommGrpSheaf_obj :
    (continuousMapAddCommGrpSheaf X A).obj = continuousMapAddCommGrpPresheaf X A :=
  (rfl)

end TopCat
