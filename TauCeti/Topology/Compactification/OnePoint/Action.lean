/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Action.Option
public import Mathlib.GroupTheory.GroupAction.SubMulAction.OfStabilizer
public import Mathlib.Topology.Algebra.ConstMulAction
public import TauCeti.Topology.Compactification.OnePoint.ComplSingleton
import TauCeti.Topology.Compactification.OnePoint.Map

/-!
# Actions on one-point compactifications

An action of a monoid on a space `X` extends to the one-point compactification of `X`, with the
point at infinity fixed. A group acting on `X` by homeomorphisms acts on the compactification by
homeomorphisms.

The stabilizer of `∞` is the whole group. Its action on the complement of `∞`, which is the
invariant subset `SubMulAction.ofStabilizer G ∞`, is the action on `X`.

## Main declarations

* `OnePoint.instMulAction`, `OnePoint.instContinuousConstSMul`: the action on `OnePoint X`.
* `OnePoint.stabilizer_infty`: the stabilizer of `∞` is the whole group.
* `OnePoint.homeomorphOfStabilizerInfty`: the homeomorphism of `X` with the complement of `∞`. It
  and its inverse are equivariant (`OnePoint.toOfStabilizerInfty`,
  `OnePoint.ofOfStabilizerInfty`).
-/

public section

open MulAction
open scoped OnePoint

namespace OnePoint

variable {G X : Type*}

/-- An action on `X` extends to `OnePoint X`, with `∞` fixed. Since `OnePoint X` is defined as
`Option X`, this is Mathlib's action on `Option X`. -/
instance instSMul [SMul G X] : SMul G (OnePoint X) := inferInstanceAs (SMul G (Option X))

@[simp]
theorem smul_infty [SMul G X] (g : G) : g • (∞ : OnePoint X) = ∞ := (rfl)

@[simp, norm_cast]
theorem coe_smul [SMul G X] (g : G) (x : X) : ((g • x : X) : OnePoint X) = g • (x : OnePoint X) :=
  (rfl)

instance instMulAction [Monoid G] [MulAction G X] : MulAction G (OnePoint X) :=
  inferInstanceAs (MulAction G (Option X))

/-- A group acting on `X` by homeomorphisms acts on `OnePoint X` by homeomorphisms. -/
instance instContinuousConstSMul [Group G] [MulAction G X] [TopologicalSpace X]
    [ContinuousConstSMul G X] : ContinuousConstSMul G (OnePoint X) :=
  ⟨fun g ↦ (TauCeti.continuous_onePointMap_of_isProperMap (Homeomorph.smul g).isProperMap).congr
    fun x ↦ by induction x using OnePoint.rec <;> simp⟩

section OfStabilizer

variable (G X) [Group G] [MulAction G X]

/-- The whole group fixes the point at infinity. -/
@[simp]
theorem stabilizer_infty : stabilizer G (∞ : OnePoint X) = ⊤ :=
  eq_top_iff.2 fun g _ ↦ mem_stabilizer_iff.2 (smul_infty g)

variable [TopologicalSpace X]

/-- The homeomorphism `OnePoint.homeomorphNeInfty` of `X` with the complement of `∞`, with values in
the invariant subset on which the stabilizer of `∞` acts. -/
noncomputable def homeomorphOfStabilizerInfty :
    X ≃ₜ SubMulAction.ofStabilizer G (∞ : OnePoint X) :=
  (homeomorphNeInfty X).trans <|
    (Homeomorph.refl _).subtype fun _ ↦ by simp [SubMulAction.mem_ofStabilizer_iff]

variable {X} in
/-- `homeomorphOfStabilizerInfty G X` sends `x` to `x`. -/
@[simp]
theorem coe_homeomorphOfStabilizerInfty_apply (x : X) :
    (homeomorphOfStabilizerInfty G X x : OnePoint X) = x := by
  simp [homeomorphOfStabilizerInfty]

variable {G X} in
/-- The inverse of `homeomorphOfStabilizerInfty G X` sends a point of `OnePoint X` other than `∞` to
itself. -/
@[simp]
theorem coe_homeomorphOfStabilizerInfty_symm_apply
    (y : SubMulAction.ofStabilizer G (∞ : OnePoint X)) :
    ((homeomorphOfStabilizerInfty G X).symm y : OnePoint X) = y := by
  rw [← coe_homeomorphOfStabilizerInfty_apply G, Homeomorph.apply_symm_apply]

/-- The homeomorphism `homeomorphOfStabilizerInfty G X` as an equivariant map, from the action of
`G` on `X` to the action of the stabilizer of `∞` on the complement of `∞`. -/
noncomputable def toOfStabilizerInfty :
    MulActionHom
      (fun g : G ↦ (⟨g, mem_stabilizer_iff.2 (smul_infty g)⟩ : stabilizer G (∞ : OnePoint X))) X
      (SubMulAction.ofStabilizer G (∞ : OnePoint X)) where
  toFun := homeomorphOfStabilizerInfty G X
  map_smul' g x := Subtype.ext <| by simp [Subgroup.smul_def]

@[simp]
theorem coe_toOfStabilizerInfty :
    ⇑(toOfStabilizerInfty G X) = homeomorphOfStabilizerInfty G X := (rfl)

/-- The inverse of `homeomorphOfStabilizerInfty G X` as an equivariant map, from the action of the
stabilizer of `∞` on the complement of `∞` to the action of `G` on `X`. -/
noncomputable def ofOfStabilizerInfty :
    MulActionHom (Subtype.val : stabilizer G (∞ : OnePoint X) → G)
      (SubMulAction.ofStabilizer G (∞ : OnePoint X)) X :=
  (toOfStabilizerInfty G X).inverse' (homeomorphOfStabilizerInfty G X).symm (fun _ ↦ rfl)
    (homeomorphOfStabilizerInfty G X).left_inv (homeomorphOfStabilizerInfty G X).right_inv

@[simp]
theorem coe_ofOfStabilizerInfty :
    ⇑(ofOfStabilizerInfty G X) = (homeomorphOfStabilizerInfty G X).symm := (rfl)

end OfStabilizer

end OnePoint
