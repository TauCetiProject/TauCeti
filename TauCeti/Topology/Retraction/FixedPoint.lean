/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Homeomorph.Defs
import Mathlib.Dynamics.FixedPoints.Basic

/-!
# The fixed-point property passes to retracts

A topological space has the fixed-point property when every continuous self-map has a fixed point.
This property passes to retracts: whenever `r : X → Y` is a continuous left inverse of a
continuous map `i : Y → X`, every continuous self-map of `Y` has a fixed point if every continuous
self-map of `X` does (`Function.LeftInverse.forall_exists_isFixedPt`). In particular, homeomorphic
spaces have the fixed-point property together (`Homeomorph.forall_exists_isFixedPt_iff`), which
transports Brouwer's fixed-point theorem from the disk to every space homeomorphic to it.
-/

public section

open Function

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- The fixed-point property passes to retracts: if `r : X → Y` is a continuous left inverse of a
continuous map `i : Y → X` and every continuous self-map of `X` has a fixed point, then every
continuous self-map of `Y` has a fixed point. -/
theorem Function.LeftInverse.forall_exists_isFixedPt {r : X → Y} {i : Y → X}
    (h : LeftInverse r i) (hr : Continuous r) (hi : Continuous i)
    (hX : ∀ f : C(X, X), ∃ x, IsFixedPt f x) :
    ∀ g : C(Y, Y), ∃ y, IsFixedPt g y := fun g ↦ by
  obtain ⟨x, hx⟩ := hX ⟨i ∘ g ∘ r, hi.comp ((map_continuous g).comp hr)⟩
  exact ⟨r x, hx.map fun z ↦ by simp only [ContinuousMap.coe_mk, comp_apply, h (g (r z))]⟩

/-- Homeomorphic spaces have the fixed-point property together: every continuous self-map of `X`
has a fixed point exactly when every continuous self-map of `Y` does. -/
theorem Homeomorph.forall_exists_isFixedPt_iff (h : X ≃ₜ Y) :
    (∀ f : C(X, X), ∃ x, IsFixedPt f x) ↔ ∀ g : C(Y, Y), ∃ y, IsFixedPt g y :=
  ⟨h.right_inv.forall_exists_isFixedPt h.continuous h.continuous_symm,
    h.left_inv.forall_exists_isFixedPt h.continuous_symm h.continuous⟩
