/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.ContinuousMap.Interpolate

/-!
# Stopping a continuous path

`TauCeti.stopAt a` holds a path constant after time `a`. For fixed `a`, this operation is
continuous in the compact-open topology by `TauCeti.continuous_stopAt`.

The linear interpolation `TauCeti.interpolate n f` stopped at `a` depends only on the values
`f k`, `k ≤ ⌈n a⌉` (`TauCeti.stopAt_interpolate_congr`).
-/

public section

open unitInterval

namespace TauCeti

/-- The path `f` **stopped at time `a`**: `t ↦ f (min t a)`. -/
noncomputable def stopAt {α : Type*} [TopologicalSpace α] (a : I) (f : C(I, α)) : C(I, α) :=
  f.comp ⟨fun t ↦ min t a, continuous_id.min continuous_const⟩

@[simp]
theorem stopAt_apply {α : Type*} [TopologicalSpace α] (a : I) (f : C(I, α)) (t : I) :
    stopAt a f t = f (min t a) := (rfl)

/-- Stopping at a fixed time is continuous for the compact-open topology. -/
@[fun_prop]
theorem continuous_stopAt {α : Type*} [TopologicalSpace α] (a : I) :
    Continuous (stopAt (α := α) a) :=
  ContinuousMap.continuous_precomp _

/-- The interpolation at speed `n` stopped at time `a` depends only on the values at the grid points
`k ≤ ⌈n a⌉`. When `n a` is not an integer, the values at the grid points `k ≤ ⌊n a⌋` do not
suffice. -/
theorem stopAt_interpolate_congr {n : ℕ} {f g : ℕ → ℝ} {a : I}
    (h : ∀ k ≤ ⌈(n : ℝ) * a⌉₊, f k = g k) :
    stopAt a (interpolate n f) = stopAt a (interpolate n g) := by
  ext t
  rw [stopAt_apply, stopAt_apply]
  refine interpolate_apply_congr fun k hk ↦ h k (hk.trans (Nat.ceil_le_ceil ?_))
  exact mul_le_mul_of_nonneg_left (Subtype.coe_le_coe.2 (min_le_right t a)) n.cast_nonneg

end TauCeti
