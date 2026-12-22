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
@[expose]
def sectionPullback (f : B' → B) (σ : ∀ b, E b) : ∀ y, (f *ᵖ E) y :=
  fun y ↦ σ (f y)

@[simp]
theorem sectionPullback_apply (f : B' → B) (σ : ∀ b, E b) (y : B') :
    sectionPullback f σ y = σ (f y) :=
  (rfl)

end TauCeti
