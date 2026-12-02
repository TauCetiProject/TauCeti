/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.GroupWithZero

/-!
# The units of a topological group with zero as the complement of zero

For a group with zero `G₀` with continuous inversion away from `0`, Mathlib's
`unitsHomeomorphNeZero` identifies `G₀ˣ` with the subtype `{g : G₀ // g ≠ 0}`. This file states
the same homeomorphism with codomain the open set `{0}ᶜ`, the form in which constructions on open
subsets, such as extension by zero of compactly supported functions, take it.
-/

public section

noncomputable section

namespace TauCeti

variable (G₀ : Type*) [GroupWithZero G₀] [TopologicalSpace G₀] [ContinuousInv₀ G₀]

/-- The homeomorphism `G₀ˣ ≃ₜ G₀ ∖ {0}`, `u ↦ u`: Mathlib's `unitsHomeomorphNeZero`, landing in
the set `{0}ᶜ`. -/
def unitsHomeomorphComplZero : G₀ˣ ≃ₜ ({0}ᶜ : Set G₀) :=
  unitsHomeomorphNeZero.trans <|
    (Homeomorph.refl G₀).subtype fun _ => Set.mem_compl_singleton_iff.symm

@[simp]
theorem coe_unitsHomeomorphComplZero (u : G₀ˣ) :
    (unitsHomeomorphComplZero G₀ u : G₀) = u :=
  (rfl)

@[simp]
theorem coe_unitsHomeomorphComplZero_symm (x : ({0}ᶜ : Set G₀)) :
    ((unitsHomeomorphComplZero G₀).symm x : G₀) = x := by
  rw [← coe_unitsHomeomorphComplZero, Homeomorph.apply_symm_apply]

end TauCeti
