/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Intertwining

/-!
# Postcomposition by group-algebra actions

When the source representation is trivial, the group action on linear maps is
postcomposition on the target. The same holds for the action of the group algebra.
-/

public section

namespace Representation

variable {R G V W : Type*} [CommSemiring R] [Group G] [AddCommMonoid V] [Module R V]
  [AddCommMonoid W] [Module R W]

/-- The extension to the group algebra of the postcomposition action on linear maps
is postcomposition by the extended action on the target. -/
@[simp] theorem linHom_one_asAlgebraHom_apply (τ : Representation R G W)
    (a : MonoidAlgebra R G) (f : V →ₗ[R] W) :
    ((1 : Representation R G V).linHom τ).asAlgebraHom a f = (τ.asAlgebraHom a).comp f := by
  induction a using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => simp [ha, hb, LinearMap.add_comp]
  | single g r => simp [asAlgebraHom_single, LinearMap.smul_comp, Module.End.one_eq_id]

end Representation
