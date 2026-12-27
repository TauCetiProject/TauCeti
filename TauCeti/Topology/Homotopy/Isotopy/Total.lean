/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Homotopy.Isotopy.Basic
import Mathlib.Tactic.TypeStar

/-!
# Ambient isotopies from total homeomorphisms

A homeomorphism of the time-space product that preserves time and fixes the slice at time zero
defines an ambient isotopy by its spatial projection.
-/

public section

namespace TauCeti.AmbientIsotopy

open unitInterval

variable {Y : Type*} [TopologicalSpace Y]

/-- A homeomorphism of `I × Y` that preserves time and fixes the time-zero slice pointwise
induces an ambient isotopy of `Y`. -/
def ofTotalHomeomorph (H : I × Y ≃ₜ I × Y) (ht : ∀ p, (H p).1 = p.1)
    (hzero : ∀ y, (H (0, y)).2 = y) : AmbientIsotopy Y where
  toContinuousMap := ⟨fun p ↦ (H p).2, continuous_snd.comp H.continuous⟩
  isHomeomorph_total' := by
    have htotal : (fun p : I × Y ↦ (p.1, (H p).2)) = H :=
      funext fun p ↦ Prod.ext (ht p).symm rfl
    rw [htotal]
    exact H.isHomeomorph
  map_zero_left' := hzero

/-- The motion of the induced ambient isotopy is the spatial projection of `H`. -/
@[simp]
theorem ofTotalHomeomorph_apply (H : I × Y ≃ₜ I × Y) (ht : ∀ p, (H p).1 = p.1)
    (hzero : ∀ y, (H (0, y)).2 = y) (p : I × Y) :
    (ofTotalHomeomorph H ht hzero).toContinuousMap p = (H p).2 := by
  rfl

end TauCeti.AmbientIsotopy
