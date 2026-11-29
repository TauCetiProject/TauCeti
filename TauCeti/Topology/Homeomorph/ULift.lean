/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Homeomorph.Lemmas

/-!
# Homeomorphisms between subsets and their universe lifts

This file records the canonical homeomorphism `Homeomorph.Set.ulift` between the
universe-lifted preimage `ULift.down ⁻¹' s` in `ULift.{v, u} X` and a subset `s : Set X`,
together with its pointwise evaluation lemmas `Homeomorph.Set.ulift_apply` and
`Homeomorph.Set.ulift_symm_apply`.

## Main definitions

* `Homeomorph.Set.ulift`: canonical homeomorphism `↥(ULift.down ⁻¹' s : Set (ULift.{v, u} X)) ≃ₜ s`.

## Main results

* `Homeomorph.Set.ulift_apply`, `Homeomorph.Set.ulift_symm_apply`: pointwise evaluation lemmas
  for `Homeomorph.Set.ulift` and its inverse.
-/

@[expose] public section

namespace Homeomorph

/-- Canonical homeomorphism between the universe-lifted preimage `ULift.down ⁻¹' s` in
`ULift.{v, u} X` and `s : Set X`. -/
def Set.ulift.{v, u} {X : Type u} [TopologicalSpace X] (s : Set X) :
    ↥(ULift.down ⁻¹' s : Set (ULift.{v, u} X)) ≃ₜ s :=
  (Homeomorph.ulift.{v, u} (X := X)).subtype fun _ ↦ Iff.rfl

/-- `Homeomorph.Set.ulift` forgets the universe lift. -/
@[simp]
theorem Set.ulift_apply.{v, u} {X : Type u} [TopologicalSpace X] (s : Set X)
    (x : ↥(ULift.down ⁻¹' s : Set (ULift.{v, u} X))) :
    Set.ulift.{v, u} s x = ⟨x.val.down, x.property⟩ :=
  (rfl)

/-- The inverse of `Homeomorph.Set.ulift` lifts a point of `s` into `ULift.down ⁻¹' s`. -/
@[simp]
theorem Set.ulift_symm_apply.{v, u} {X : Type u} [TopologicalSpace X] (s : Set X) (x : s) :
    (Set.ulift.{v, u} s).symm x = ⟨ULift.up x.val, x.property⟩ :=
  (rfl)

end Homeomorph
