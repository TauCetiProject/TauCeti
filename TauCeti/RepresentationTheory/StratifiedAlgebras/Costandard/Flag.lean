/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.StratifiedAlgebras.Costandard.Basic
public import Mathlib.CategoryTheory.ObjectProperty.ClosedUnderIsomorphisms

/-!
# Costandard factors of finite flags
-/

public section

open CategoryTheory

namespace TauCeti.StratifiedAlgebras

universe u v w

variable {R : Type u} [Ring R] {I : Type w} [LE I] (E : I → ModuleCat.{v} R)

/-- Costandards with labels in `s`, up to isomorphism. -/
abbrev costandardObjects (s : Set I) : ObjectProperty (ModuleCat.{v} R) :=
  (ObjectProperty.ofObj fun j : s ↦ costandard E j).isoClosure

/-- Membership means that some allowed label presents the module as a costandard. -/
theorem costandardObjects_iff {s : Set I} {M : ModuleCat.{v} R} :
    costandardObjects E s M ↔ ∃ j ∈ s, Nonempty (M ≅ costandard E j) := by
  simp only [costandardObjects, ObjectProperty.prop_isoClosure_iff, ObjectProperty.ofObj_iff]
  exact ⟨fun ⟨_, ⟨j, rfl⟩, e⟩ ↦ ⟨j, j.property, e⟩,
    fun ⟨j, hj, e⟩ ↦ ⟨_, ⟨⟨j, hj⟩, rfl⟩, e⟩⟩

/-- Each allowed costandard belongs to the family. -/
theorem costandardObjects_costandard {s : Set I} {j : I} (hj : j ∈ s) :
    costandardObjects E s (costandard E j) :=
  (costandardObjects_iff E).mpr ⟨j, hj, ⟨Iso.refl _⟩⟩

/-- Enlarging the allowed label set preserves membership in the costandard family. -/
theorem costandardObjects_monotone : Monotone (costandardObjects E) := by
  intro s t h
  apply ObjectProperty.monotone_isoClosure
  rw [ObjectProperty.ofObj_le_iff]
  exact fun j ↦ ObjectProperty.ofObj_apply (fun i : t ↦ costandard E i) ⟨j, h j.property⟩

end TauCeti.StratifiedAlgebras
