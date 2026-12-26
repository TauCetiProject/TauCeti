/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.ConstMulAction
public import Mathlib.Topology.Homeomorph.Defs

/-!
# An action by continuous maps as a homomorphism to the homeomorphism group

A group `G` acting on a topological space `X` by continuous maps acts by homeomorphisms
(`Homeomorph.smul`). `MulAction.toHomeomorphHom G X` is the resulting homomorphism
`G →* (X ≃ₜ X)`, the topological form of `MulAction.toPermHom`.
-/

public section

namespace MulAction

variable (G X : Type*) [Group G] [TopologicalSpace X] [MulAction G X] [ContinuousConstSMul G X]

/-- The homomorphism from a group acting by continuous maps to the group of homeomorphisms. -/
def toHomeomorphHom : G →* (X ≃ₜ X) where
  toFun g := Homeomorph.smul g
  map_one' := Homeomorph.ext fun x ↦ one_smul G x
  map_mul' g h := Homeomorph.ext fun x ↦ mul_smul g h x

variable {G X}

@[simp]
theorem toHomeomorphHom_apply (g : G) (x : X) : toHomeomorphHom G X g x = g • x :=
  (rfl)

end MulAction
