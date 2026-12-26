/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Algebra.Support

/-!
# Compact support under pointwise evaluation

Evaluating a family `A x` on two functions that agree off a compact set gives
functions that also agree there. In particular they have compact support together.
-/

public section

open Filter Topology

namespace TauCeti

variable {S E G : Type*} [TopologicalSpace S] [Zero G] {s b : S → E} {A : S → E → G}

/-- A pointwise quantity vanishes off a compact set on a perturbed section iff it
does so on the reference. No spatial regularity of the quantity is required. -/
theorem hasCompactSupport_eval_iff (hs : s =ᶠ[coclosedCompact S] b) :
    HasCompactSupport (fun x ↦ A x (s x)) ↔ HasCompactSupport (fun x ↦ A x (b x)) := by
  rw [hasCompactSupport_iff_eventuallyEq, hasCompactSupport_iff_eventuallyEq]
  have h : (fun x ↦ A x (s x)) =ᶠ[coclosedCompact S] fun x ↦ A x (b x) :=
    hs.mono fun x hx ↦ congrArg (A x) hx
  exact ⟨h.symm.trans, h.trans⟩

end TauCeti
