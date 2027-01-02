/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Bundle

/-!
# Pulled-back sections

A section `σ` of a family `E` over `B` pulls back along any map `f : B' → B` to the section
`y ↦ σ (f y)` of Mathlib's pullback family `f *ᵖ E` (`TauCeti.sectionPullback`).
If `f` is injective and the members of the family are nonempty, every section of `f *ᵖ E` arises in
this way (`TauCeti.sectionPullback_surjective`).

This needs no structure on the fibres. Like `TauCeti.Topology.FiberBundle.Pullback.Atlas`, it is
kept apart from `TauCeti.Topology.FiberBundle.Pullback`, whose scalar action instances on the
pullback fibres interfere with instance search for Mathlib's module structure on them, so that
vector-bundle code can import it.
-/

public section

open Bundle

namespace TauCeti

variable {B B' : Type*} {E : B → Type*}

/-- The pullback `y ↦ σ (f y)` of a section `σ` of `E` along a map `f`, a section of the pullback
family `f *ᵖ E`. -/
def sectionPullback (f : B' → B) (σ : ∀ b, E b) : ∀ y, (f *ᵖ E) y :=
  fun y ↦ σ (f y)

@[simp]
theorem sectionPullback_apply (f : B' → B) (σ : ∀ b, E b) (y : B') :
    sectionPullback f σ y = σ (f y) :=
  (rfl)

/-- Every section of the pullback of a family of nonempty types along an injective map is the
pullback of a section. This is the version of `Function.Injective.surjective_comp_right` for
dependent functions. -/
theorem sectionPullback_surjective [∀ b, Nonempty (E b)] {f : B' → B}
    (hf : Function.Injective f) : Function.Surjective (sectionPullback (E := E) f) := by
  intro t
  have h (b : B) : ∃ v : E b, ∀ (y : B') (hy : f y = b), v = (hy ▸ t y : E b) := by
    by_cases hb : ∃ y, f y = b
    · obtain ⟨y, rfl⟩ := hb
      refine ⟨t y, fun y' hy' ↦ ?_⟩
      obtain rfl := hf hy'
      rfl
    · exact ⟨Classical.arbitrary _, fun y hy ↦ (hb ⟨y, hy⟩).elim⟩
  choose σ hσ using h
  exact ⟨σ, funext fun y ↦ (sectionPullback_apply f σ y).trans (hσ (f y) y rfl)⟩

end TauCeti
