/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.ContinuousMap.Basic
public import Mathlib.Topology.Homeomorph.Defs

/-!
# The fibre of a continuous map as a preimage and as a subtype

The fibre of a continuous map `p : C(X, Z)` over `z` has two common carriers: the preimage
`p ⁻¹' {z}` of the singleton, as in transport along the paths of a Hurewicz fibration, and the
subtype `{x // p x = z}` of the points over `z`, as in the fibres of a Moore-path replacement.
They carry the same points and the same subspace topology; this file records the homeomorphism
between them (`ContinuousMap.preimageSingletonHomeomorphSubtype`), so that maps defined on either
carrier can be composed.
-/

public section

namespace ContinuousMap

variable {X Z : Type*} [TopologicalSpace X] [TopologicalSpace Z]

/-- The fibre `p⁻¹(z)`, the preimage of `{z}`, is the subtype of the points over `z`, by the
identity on points. -/
def preimageSingletonHomeomorphSubtype (p : C(X, Z)) (z : Z) : (p ⁻¹' {z}) ≃ₜ {x // p x = z} where
  toFun x := ⟨x.val, x.property⟩
  invFun x := ⟨x.val, x.property⟩
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

@[simp]
theorem coe_preimageSingletonHomeomorphSubtype_apply (p : C(X, Z)) (z : Z) (x : p ⁻¹' {z}) :
    (p.preimageSingletonHomeomorphSubtype z x : X) = x :=
  (rfl)

@[simp]
theorem coe_preimageSingletonHomeomorphSubtype_symm_apply (p : C(X, Z)) (z : Z)
    (x : {x // p x = z}) :
    ((p.preimageSingletonHomeomorphSubtype z).symm x : X) = x :=
  (rfl)

end ContinuousMap
