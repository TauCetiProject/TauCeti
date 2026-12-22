/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.StratifiedAlgebras.ProperCostandard.Basic
public import Mathlib.CategoryTheory.ObjectProperty.ClosedUnderIsomorphisms

/-!
# Proper costandard factors of finite flags
-/

public section

open CategoryTheory

namespace TauCeti.StratifiedAlgebras

universe u v w

variable {R : Type u} [Ring R] {I : Type w} [LT I] {L E : I → ModuleCat.{v} R}
  (ι : ∀ i, L i ⟶ E i)

/-- Proper costandards with labels in `s`, up to isomorphism. -/
abbrev properCostandardObjects (s : Set I) : ObjectProperty (ModuleCat.{v} R) :=
  (ObjectProperty.ofObj fun j : s ↦ properCostandard ι j).isoClosure

/-- Membership means that some allowed label presents the module as a proper costandard. -/
theorem properCostandardObjects_iff {s : Set I} {M : ModuleCat.{v} R} :
    properCostandardObjects ι s M ↔ ∃ j ∈ s, Nonempty (M ≅ properCostandard ι j) := by
  simp only [properCostandardObjects, ObjectProperty.prop_isoClosure_iff, ObjectProperty.ofObj_iff]
  exact ⟨fun ⟨_, ⟨j, rfl⟩, e⟩ ↦ ⟨j, j.property, e⟩,
    fun ⟨j, hj, e⟩ ↦ ⟨_, ⟨⟨j, hj⟩, rfl⟩, e⟩⟩

/-- Each allowed proper costandard belongs to the family. -/
theorem properCostandardObjects_properCostandard {s : Set I} {j : I} (hj : j ∈ s) :
    properCostandardObjects ι s (properCostandard ι j) :=
  (properCostandardObjects_iff ι).mpr ⟨j, hj, ⟨Iso.refl _⟩⟩

/-- Enlarging the allowed label set preserves membership in the proper costandard family. -/
theorem properCostandardObjects_monotone : Monotone (properCostandardObjects ι) := by
  intro s t h
  apply ObjectProperty.monotone_isoClosure
  rw [ObjectProperty.ofObj_le_iff]
  exact fun j ↦ ObjectProperty.ofObj_apply (fun i : t ↦ properCostandard ι i) ⟨j, h j.property⟩

end TauCeti.StratifiedAlgebras
