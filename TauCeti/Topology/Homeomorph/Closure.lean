/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Homeomorph.Lemmas
public import Mathlib.Topology.Separation.Hausdorff

/-!
# Compact continuous injections onto a closure

Let `π : K → X` be a continuous injection from a compact space into a Hausdorff space, taking its
values in the closure of a set `S` whose points it all reaches. Then `π` is a homeomorphism onto
the closure of `S` (`Continuous.exists_homeomorph_closure_of_injective`): it is a closed embedding,
and its range is closed and contains `S`. This identifies a compact space with a compactification
of a set it parametrises, for instance a space of broken trajectories read on finitely many levels.
-/

public section

open Function Set Topology

namespace Continuous

variable {K X : Type*} [TopologicalSpace K] [CompactSpace K] [TopologicalSpace X] [T2Space X]
  {π : K → X} {S : Set X}

/-- **A compact continuous injection onto a closure.** A continuous injection `π` from a compact
space into a Hausdorff space whose values lie in the closure of `S` and whose range contains `S` is
a homeomorphism onto the closure of `S`. -/
theorem exists_homeomorph_closure_of_injective (hπ : Continuous π) (hinj : Injective π)
    (hmem : ∀ k, π k ∈ closure S) (hS : S ⊆ range π) :
    ∃ Ψ : K ≃ₜ closure S, ∀ k, (Ψ k : X) = π k := by
  have hΨ : IsClosedEmbedding fun k ↦ (⟨π k, hmem k⟩ : closure S) :=
    (hπ.subtype_mk hmem).isClosedEmbedding fun k k' h ↦ hinj (congrArg Subtype.val h)
  -- It is onto, since its range is closed and contains `S`.
  have hsurj : Surjective fun k ↦ (⟨π k, hmem k⟩ : closure S) := by
    rintro ⟨x, hx⟩
    obtain ⟨k, rfl⟩ := closure_minimal hS (isCompact_range hπ).isClosed hx
    exact ⟨k, rfl⟩
  exact ⟨hΨ.isEmbedding.toHomeomorphOfSurjective hsurj,
    fun k ↦ congrArg Subtype.val (IsEmbedding.toHomeomorphOfSurjective_apply _ _ k)⟩

end Continuous
