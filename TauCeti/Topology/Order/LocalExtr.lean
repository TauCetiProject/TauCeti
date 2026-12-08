/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Group.Defs
public import Mathlib.Topology.Order.LocalExtr

/-!
# Local extrema

This file collects topological results about local extrema:

* `TauCeti.isLocalMin_of_isMinOn_prod`: if `(x, s)` minimizes `q` over `K × S` and `x` lies in
  the interior of `K`, then `x` is a local minimum of `y ↦ q y (γ y)` for every local section `γ`
  of `S` through `s`. This is how a lower envelope `x ↦ min_{s ∈ S} q x s`, which is in general
  not differentiable, is tested by smooth functions at its minimum.
* `TauCeti.closure_setOf_lt_eq_iff` and `TauCeti.frontier_setOf_lt_eq_iff`: characterizations of
  when the closure of a strict superlevel set `{x | t < u x}` is `{x | t ≤ u x}` and when its
  frontier is the level set `{x | u x = t}` in terms of the absence of local maxima on that level.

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

/-- The closure of the strict superlevel set `{x | t < u x}` is `{x | t ≤ u x}` if and only if
`{x | t ≤ u x}` is closed and no point of the level `{x | u x = t}` is a local maximum of `u`. -/
theorem closure_setOf_lt_eq_iff {X α : Type*} [TopologicalSpace X] [LinearOrder α]
    {u : X → α} {t : α} :
    closure {x | t < u x} = {x | t ≤ u x} ↔
      IsClosed {x | t ≤ u x} ∧ ∀ x, u x = t → ¬ IsLocalMax u x := by
  refine ⟨fun h ↦ ⟨h ▸ isClosed_closure, fun x hx hmax ↦ ?_⟩, fun ⟨hclosed, hmax⟩ ↦ ?_⟩
  · have hmem : x ∈ closure {y | t < u y} := by simp [h, hx]
    rw [mem_closure_iff_frequently] at hmem
    exact hmem (hmax.mono fun y hy ↦ not_lt.2 (hx ▸ hy))
  · refine Subset.antisymm (closure_minimal (fun _ hx ↦ le_of_lt hx) hclosed) fun x hx ↦ ?_
    rcases lt_or_eq_of_le hx with hlt | heq
    · exact subset_closure hlt
    · by_contra hmem
      rw [mem_closure_iff_frequently, not_frequently] at hmem
      exact hmax x heq.symm (hmem.mono fun y hy ↦ heq ▸ not_lt.1 hy)

/-- The frontier of the strict superlevel set `{x | t < u x}` is `{x | u x = t}` if and only if
`{x | t < u x}` is open, `{x | t ≤ u x}` is closed, and no point of the level `{x | u x = t}` is a
local maximum of `u`. -/
theorem frontier_setOf_lt_eq_iff {X α : Type*} [TopologicalSpace X] [LinearOrder α]
    {u : X → α} {t : α} :
    frontier {x | t < u x} = {x | u x = t} ↔
      IsOpen {x | t < u x} ∧ IsClosed {x | t ≤ u x} ∧ ∀ x, u x = t → ¬ IsLocalMax u x := by
  constructor
  · intro h
    have hopen : IsOpen {x | t < u x} :=
      disjoint_frontier_iff_isOpen.1 (h ▸ disjoint_left.2 fun _ hx hlt ↦ hlt.ne' hx)
    have hcl : closure {x | t < u x} = {x | t ≤ u x} := by
      rw [closure_eq_self_union_frontier, h]
      ext x
      simp [le_iff_lt_or_eq, eq_comm]
    exact ⟨hopen, closure_setOf_lt_eq_iff.1 hcl⟩
  · rintro ⟨hopen, hclosed, hmax⟩
    rw [hopen.frontier_eq, closure_setOf_lt_eq_iff.2 ⟨hclosed, hmax⟩]
    ext x
    simp [le_antisymm_iff, and_comm]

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
