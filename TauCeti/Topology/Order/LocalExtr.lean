/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Group.Defs
public import Mathlib.Topology.Order.Basic
public import Mathlib.Topology.Order.LocalExtr
import Mathlib.Topology.Order.DenselyOrdered

/-!
# Local extrema, sublevel and superlevel sets, and touching functions

For a function into a total preorder, `x` lies in the closure of `{y | u x < u y}` exactly when
`u` has no local maximum at `x` (`TauCeti.mem_closure_setOfPred_lt_iff_not_isLocalMax`). For a
linearly ordered target this gives criteria for the closure and frontier of strict superlevel and
sublevel sets (`TauCeti.closure_setOfPred_lt_eq_iff`, `TauCeti.frontier_setOfPred_lt_eq_iff`,
`TauCeti.closure_setOfPred_gt_eq_iff`, `TauCeti.frontier_setOfPred_gt_eq_iff`), and by taking
complements, for the interior and frontier of non-strict superlevel and sublevel sets
(`TauCeti.interior_setOfPred_le_eq_iff`, `TauCeti.frontier_setOfPred_le_eq_iff`,
`TauCeti.interior_setOfPred_ge_eq_iff`, `TauCeti.frontier_setOfPred_ge_eq_iff`).

The strict region `{z | z.2 < ψ z.1}` below the graph of a continuous function `ψ` with values in a
densely ordered linear order with its order topology has the graph as its frontier, if no value of
`ψ` is a least element (`TauCeti.frontier_setOfPred_snd_lt_apply_fst`).

If `(x, s)` minimizes `q` over `K × S` and `x` lies in the interior of `K`, then `x` is a local
minimum of `y ↦ q y (γ y)` for every local section `γ` of `S` through `s`
(`TauCeti.isLocalMin_of_isMinOn_prod`). This is how a lower envelope `x ↦ min_{s ∈ S} q x s`,
which is in general not differentiable, is tested by smooth functions at its minimum.

Upper and lower contact give local extrema of a difference. For instance, if `u ≤ φ` near `x`
and `φ x = u x`, then `u - φ` has a local maximum at `x` (`TauCeti.isLocalMax_sub_of_eventuallyLE`).
-/

public section

namespace TauCeti

open Set Filter Topology

/-- For a function into a total preorder, values strictly above `u x` occur arbitrarily close
to `x` exactly when `x` is not a local maximum of `u`. -/
theorem mem_closure_setOfPred_lt_iff_not_isLocalMax {X α : Type*} [TopologicalSpace X]
    [Preorder α] [@Std.Total α (· ≤ ·)] {u : X → α} {x : X} :
    x ∈ closure {y | u x < u y} ↔ ¬ IsLocalMax u x := by
  simp only [mem_closure_iff_frequently, mem_ofPred_eq, Filter.Frequently, Std.not_lt,
    IsLocalMax, IsMaxFilter]

-- State the dual explicitly so both criteria take totality of ≤. The to_dual attribute
-- would reverse the relation in the Std.Total instance as well.
/-- For a function into a total preorder, values strictly below `u x` occur arbitrarily close
to `x` exactly when `x` is not a local minimum of `u`. -/
theorem mem_closure_setOfPred_gt_iff_not_isLocalMin {X α : Type*} [TopologicalSpace X]
    [Preorder α] [@Std.Total α (· ≤ ·)] {u : X → α} {x : X} :
    x ∈ closure {y | u y < u x} ↔ ¬ IsLocalMin u x := by
  simp only [mem_closure_iff_frequently, mem_ofPred_eq, Filter.Frequently, Std.not_lt,
    IsLocalMin, IsMinFilter]

section LevelSets

variable {X α : Type*} [TopologicalSpace X] [LinearOrder α] {u : X → α} {t : α}

/-- The closure of the strict superlevel set `{x | t < u x}` is `{x | t ≤ u x}` if and only if
`{x | t ≤ u x}` is closed and no point of the level `{x | u x = t}` is a local maximum of `u`. -/
theorem closure_setOfPred_lt_eq_iff :
    closure {x | t < u x} = {x | t ≤ u x} ↔
      IsClosed {x | t ≤ u x} ∧ ∀ x, u x = t → ¬ IsLocalMax u x := by
  constructor
  · intro h
    refine ⟨h ▸ isClosed_closure, fun x hx ↦ ?_⟩
    rw [← mem_closure_setOfPred_lt_iff_not_isLocalMax, hx, h]
    exact hx.ge
  · rintro ⟨hclosed, hmax⟩
    refine Subset.antisymm (closure_minimal (fun _ hx ↦ le_of_lt hx) hclosed) fun x hx ↦ ?_
    rcases lt_or_eq_of_le hx with hlt | heq
    · exact subset_closure hlt
    · rw [heq, mem_closure_setOfPred_lt_iff_not_isLocalMax]
      exact hmax x heq.symm

/-- The closure of the strict sublevel set `{x | u x < t}` is `{x | u x ≤ t}` if and only if
`{x | u x ≤ t}` is closed and no point of the level `{x | u x = t}` is a local minimum of `u`. -/
@[to_dual existing closure_setOfPred_lt_eq_iff]
theorem closure_setOfPred_gt_eq_iff :
    closure {x | u x < t} = {x | u x ≤ t} ↔
      IsClosed {x | u x ≤ t} ∧ ∀ x, u x = t → ¬ IsLocalMin u x := by
  -- Rewrite both extremum conditions as closure membership before reversing the inequalities.
  simpa only [Function.comp_apply, OrderDual.toDual_lt_toDual, OrderDual.toDual_le_toDual,
    OrderDual.toDual_inj, ← mem_closure_setOfPred_lt_iff_not_isLocalMax,
    ← mem_closure_setOfPred_gt_iff_not_isLocalMin] using
    closure_setOfPred_lt_eq_iff (u := OrderDual.toDual ∘ u) (t := OrderDual.toDual t)

/-- The frontier of the strict superlevel set `{x | t < u x}` is `{x | u x = t}` if and only if
`{x | t < u x}` is open, `{x | t ≤ u x}` is closed, and no point of the level `{x | u x = t}` is a
local maximum of `u`. -/
@[to_dual frontier_setOfPred_gt_eq_iff
/-- The frontier of the strict sublevel set `{x | u x < t}` is `{x | u x = t}` if and only if
`{x | u x < t}` is open, `{x | u x ≤ t}` is closed, and no point of the level `{x | u x = t}` is a
local minimum of `u`. -/]
theorem frontier_setOfPred_lt_eq_iff :
    frontier {x | t < u x} = {x | u x = t} ↔
      IsOpen {x | t < u x} ∧ IsClosed {x | t ≤ u x} ∧ ∀ x, u x = t → ¬ IsLocalMax u x := by
  rw [← closure_setOfPred_lt_eq_iff]
  constructor
  · intro h
    have hopen : IsOpen {x | t < u x} :=
      disjoint_frontier_iff_isOpen.1 (h ▸ disjoint_left.2 fun _ hx hlt ↦ hlt.ne' hx)
    refine ⟨hopen, ?_⟩
    rw [closure_eq_self_union_frontier, h]
    ext x
    simp [le_iff_lt_or_eq, eq_comm]
  · rintro ⟨hopen, hcl⟩
    rw [hopen.frontier_eq, hcl]
    ext x
    simp [le_antisymm_iff, and_comm]

/-- The interior of the superlevel set `{x | t ≤ u x}` is `{x | t < u x}` if and only if
`{x | t < u x}` is open and no point of the level `{x | u x = t}` is a local minimum of `u`. -/
@[to_dual interior_setOfPred_ge_eq_iff
/-- The interior of the sublevel set `{x | u x ≤ t}` is `{x | u x < t}` if and only if
`{x | u x < t}` is open and no point of the level `{x | u x = t}` is a local maximum of `u`. -/]
theorem interior_setOfPred_le_eq_iff :
    interior {x | t ≤ u x} = {x | t < u x} ↔
      IsOpen {x | t < u x} ∧ ∀ x, u x = t → ¬ IsLocalMin u x := by
  rw [← compl_inj_iff, ← closure_compl, ← isClosed_compl_iff]
  simp only [compl_ofPred, not_le, not_lt, closure_setOfPred_gt_eq_iff]

/-- The frontier of the superlevel set `{x | t ≤ u x}` is `{x | u x = t}` if and only if
`{x | t ≤ u x}` is closed, `{x | t < u x}` is open, and no point of the level `{x | u x = t}` is a
local minimum of `u`. -/
@[to_dual frontier_setOfPred_ge_eq_iff
/-- The frontier of the sublevel set `{x | u x ≤ t}` is `{x | u x = t}` if and only if
`{x | u x ≤ t}` is closed, `{x | u x < t}` is open, and no point of the level `{x | u x = t}` is a
local maximum of `u`. -/]
theorem frontier_setOfPred_le_eq_iff :
    frontier {x | t ≤ u x} = {x | u x = t} ↔
      IsClosed {x | t ≤ u x} ∧ IsOpen {x | t < u x} ∧ ∀ x, u x = t → ¬ IsLocalMin u x := by
  rw [← frontier_compl, ← isOpen_compl_iff (s := {x | t ≤ u x}),
    ← isClosed_compl_iff (s := {x | t < u x})]
  simp only [compl_ofPred, not_le, not_lt, frontier_setOfPred_gt_eq_iff]

end LevelSets

/-- The frontier of the region strictly below the graph of a continuous function `ψ`, with values
in a densely ordered linear order with its order topology and none of whose values is a least
element, is the graph. -/
theorem frontier_setOfPred_snd_lt_apply_fst {X Y : Type*} [TopologicalSpace X] [LinearOrder Y]
    [TopologicalSpace Y] [OrderTopology Y] [DenselyOrdered Y] {ψ : X → Y} (hψ : Continuous ψ)
    (h : ∀ x, ∃ y, y < ψ x) : frontier {z : X × Y | z.2 < ψ z.1} = {z | z.2 = ψ z.1} := by
  refine (frontier_lt_subset_eq continuous_snd (hψ.comp continuous_fst)).antisymm ?_
  rintro ⟨x, y⟩ (rfl : y = ψ x)
  rw [(isOpen_lt continuous_snd (hψ.comp continuous_fst)).frontier_eq]
  have : (𝓝[<] ψ x).NeBot := nhdsLT_neBot_of_exists_lt (h x)
  have ht : Tendsto (fun y ↦ (x, y)) (𝓝[<] ψ x) (𝓝 (x, ψ x)) :=
    ((by fun_prop : Continuous fun y : Y ↦ (x, y)).tendsto _).mono_left nhdsWithin_le_nhds
  exact ⟨mem_closure_of_tendsto ht self_mem_nhdsWithin, lt_irrefl (ψ x)⟩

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
