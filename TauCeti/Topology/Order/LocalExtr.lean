/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Group.Defs
public import Mathlib.Topology.Order.LocalExtr

/-!
# Local extrema of sections and touching functions

If `(x, s)` minimizes `q` over `K × S` and `x` lies in the interior of `K`, then `x` is a local
minimum of `y ↦ q y (γ y)` for every local section `γ` of `S` through `s`
(`TauCeti.isLocalMin_of_isMinOn_prod`). This is how a lower envelope `x ↦ min_{s ∈ S} q x s`,
which is in general not differentiable, is tested by smooth functions at its minimum.
We also turn upper and lower contact into local extrema of a difference.
-/

public section

namespace TauCeti

open Set Filter Topology

/-- **The minimum test for a lower envelope.** If `(x, s)` minimizes `q` over `K × S` and `x` lies
in the interior of `K`, then `x` is a local minimum of `y ↦ q y (γ y)` for every local section `γ`
of `S` through `s`. -/
theorem isLocalMin_of_isMinOn_prod {X ι β : Type*} [TopologicalSpace X] [Preorder β] {K : Set X}
    {S : Set ι} {q : X → ι → β} {x : X} {s : ι} {γ : X → ι} (hx : x ∈ interior K)
    (hmin : IsMinOn (fun p : X × ι ↦ q p.1 p.2) (K ×ˢ S) (x, s)) (hγx : γ x = s)
    (hγ : ∀ᶠ y in 𝓝 x, γ y ∈ S) :
    IsLocalMin (fun y ↦ q y (γ y)) x := by
  filter_upwards [mem_interior_iff_mem_nhds.1 hx, hγ] with y hy hγy
  rw [hγx]
  exact isMinOn_iff.1 hmin (y, γ y) ⟨hy, hγy⟩

section Touching

variable {X A : Type*} [TopologicalSpace X] [AddCommGroup A] [PartialOrder A] [IsOrderedAddMonoid A]
  {u φ : X → A} {x : X}

/-- A non-strict upper contact makes `u - φ` locally maximal. -/
theorem isLocalMax_sub_of_eventuallyLE (hφu : φ x = u x) (hle : u ≤ᶠ[𝓝 x] φ) :
    IsLocalMax (fun y ↦ u y - φ y) x := by
  filter_upwards [hle] with y hy
  simpa only [hφu, sub_self, sub_nonpos] using hy

/-- A non-strict lower contact makes `u - φ` locally minimal. -/
theorem isLocalMin_sub_of_eventuallyLE (hφu : φ x = u x) (hle : φ ≤ᶠ[𝓝 x] u) :
    IsLocalMin (fun y ↦ u y - φ y) x := by
  filter_upwards [hle] with y hy
  simpa only [hφu, sub_self, sub_nonneg] using hy

/-- A strict punctured upper contact gives a local maximum on the full neighbourhood. -/
theorem isLocalMax_sub_of_eventually_lt (hφu : φ x = u x) (hlt : ∀ᶠ y in 𝓝[≠] x, u y < φ y) :
    IsLocalMax (fun y ↦ u y - φ y) x := by
  apply isLocalMax_sub_of_eventuallyLE hφu
  rw [← nhdsNE_sup_pure x]
  exact eventually_sup.2 ⟨hlt.mono fun _ h ↦ h.le, eventually_pure.2 hφu.ge⟩

/-- A strict punctured lower contact gives a local minimum on the full neighbourhood. -/
theorem isLocalMin_sub_of_eventually_lt (hφu : φ x = u x) (hlt : ∀ᶠ y in 𝓝[≠] x, φ y < u y) :
    IsLocalMin (fun y ↦ u y - φ y) x := by
  apply isLocalMin_sub_of_eventuallyLE hφu
  rw [← nhdsNE_sup_pure x]
  exact eventually_sup.2 ⟨hlt.mono fun _ h ↦ h.le, eventually_pure.2 hφu.le⟩

end Touching

end TauCeti
