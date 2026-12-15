/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Semicontinuity.Basic

/-!
# Lower semicontinuous regularization

The greatest lower semicontinuous minorant of a function into a complete linear order is
its lower limit along the neighbourhood filter at each point. This construction repairs the
loss of lower semicontinuity when taking pointwise infima. The comparison principle
`LowerSemicontinuousAt.le_lscRegularization` only needs a local inequality.
-/

public section

open Filter Topology

namespace TauCeti

variable {X β : Type*} [TopologicalSpace X] [CompleteLinearOrder β] {u v : X → β} {x : X}

/-- The lower semicontinuous regularization of `u`, including the value at the point itself
in the lower limit. -/
noncomputable def lscRegularization (u : X → β) (x : X) : β :=
  liminf u (𝓝 x)

/-- The neighbourhood formula for the regularization. -/
theorem lscRegularization_def (u : X → β) (x : X) :
    lscRegularization u x = liminf u (𝓝 x) := (rfl)

/-- The punctured lower limit must be capped at the original value. -/
theorem lscRegularization_eq_min (u : X → β) (x : X) :
    lscRegularization u x = min (u x) (liminf u (𝓝[≠] x)) := by
  rw [lscRegularization_def, ← pure_sup_nhdsNE x, liminf_sup_filter, liminf_pure]

/-- Regularization can only decrease values. -/
theorem lscRegularization_le (u : X → β) : lscRegularization u ≤ u :=
  fun x ↦ (lscRegularization_eq_min u x).trans_le (min_le_left _ _)

/-- Regularization preserves pointwise order. -/
theorem monotone_lscRegularization : Monotone (lscRegularization (X := X) (β := β)) :=
  fun _ _ h x ↦ by
    rw [lscRegularization_def, lscRegularization_def]
    exact liminf_le_liminf (.of_forall h)

/-- The regularization is lower semicontinuous even for an arbitrary input. -/
theorem lowerSemicontinuous_lscRegularization (u : X → β) :
    LowerSemicontinuous (lscRegularization u) := by
  simp_rw [funext (lscRegularization_def u), liminf_eq_iSup_iInf]
  exact lowerSemicontinuous_iSup_nhds fun s ↦ ⨅ y ∈ s, u y

/-- Any local minorant lower semicontinuous at `x` bounds the regularization from below
at `x`. -/
theorem _root_.LowerSemicontinuousAt.le_lscRegularization (hu : LowerSemicontinuousAt u x)
    (h : u ≤ᶠ[𝓝 x] v) : u x ≤ lscRegularization v x := by
  rw [lscRegularization_def]
  exact hu.le_liminf.trans (liminf_le_liminf h)

/-- The regularization is the greatest lower semicontinuous minorant. -/
theorem isGreatest_lscRegularization (u : X → β) :
    IsGreatest {v | LowerSemicontinuous v ∧ v ≤ u} (lscRegularization u) :=
  ⟨⟨lowerSemicontinuous_lscRegularization u, lscRegularization_le u⟩,
    fun _ hv x ↦ LowerSemicontinuousAt.le_lscRegularization (hv.1 x) (.of_forall hv.2)⟩

/-- A function is fixed by regularization precisely when it is lower semicontinuous. -/
@[simp] theorem lscRegularization_eq_self_iff :
    lscRegularization u = u ↔ LowerSemicontinuous u := by
  refine ⟨fun h ↦ h ▸ lowerSemicontinuous_lscRegularization u, fun hu ↦ ?_⟩
  exact le_antisymm (lscRegularization_le u) ((isGreatest_lscRegularization u).2 ⟨hu, le_rfl⟩)

/-- Regularizing twice has the same effect as regularizing once. -/
@[simp] theorem lscRegularization_idem (u : X → β) :
    lscRegularization (lscRegularization u) = lscRegularization u :=
  lscRegularization_eq_self_iff.2 (lowerSemicontinuous_lscRegularization u)

end TauCeti
