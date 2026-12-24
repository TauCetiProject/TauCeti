/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Homotopy.Extension.Cube

/-!
# A retraction of the unit square onto three of its edges

The union of the three edges `s = 1`, `t = 0` and `t = 1` of the unit square `I × I` is a retract
of the square (`TauCeti.exists_edgeRetraction`). In the coordinates `(1 - s, t)` the retraction is
one of the cylinder `I × I` onto `{0} × I ∪ I × {0, 1}`, which the homotopy extension property of
the end points `{0, 1}` of `I` provides (`TauCeti.hasHomotopyExtensionProperty_zero_one`).

A disc bounding a loop, written as a map of the square, sends these three edges to the base point.
Composing with the retraction is how maps and frames over the square are made constant there.

## Main results

* `TauCeti.exists_edgeRetraction`: a retraction of the unit square onto three of its edges.
-/

public section

open Set unitInterval

namespace TauCeti

/-- **A retraction of the unit square onto three of its edges**, `s = 1`, `t = 0` and `t = 1`. -/
theorem exists_edgeRetraction :
    ∃ ρ : I × I → I × I, Continuous ρ ∧ (∀ z, (ρ z).1 = 1 ∨ (ρ z).2 = 0 ∨ (ρ z).2 = 1) ∧
      ∀ z, (z.1 = 1 ∨ z.2 = 0 ∨ z.2 = 1) → ρ z = z := by
  obtain ⟨r, hr, hr'⟩ := hasHomotopyExtensionProperty_zero_one.exists_retraction
  refine ⟨fun z ↦ (symm (r (symm z.1, z.2)).1, (r (symm z.1, z.2)).2), by fun_prop, fun z ↦ ?_,
    fun z hz ↦ ?_⟩
  · have h := mem_cylinderExtensionDomain_iff.1 (hr (symm z.1, z.2))
    exact h.imp (fun h ↦ by simp [h]) id
  · have h : (symm z.1, z.2) ∈ cylinderExtensionDomain ({0, 1} : Set I) :=
      mem_cylinderExtensionDomain_iff.2 (hz.imp (fun h ↦ by simp [h]) id)
    simp [hr' _ h]

end TauCeti
