/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Topology.Order.Monotone

/-!
# First exit from an open set

A curve `γ`, continuous on `[a, b]`, which starts in an open set `U` and finishes outside it has a
first exit time `τ ∈ (a, b]`: `γ` maps `[a, τ)` into `U` and `γ τ` lies on the frontier of `U`
(`ContinuousOn.exists_mem_Ioc_mem_frontier_mapsTo_Ico`). The exit time is the infimum of the
relatively closed set of times in `[a, b]` at which `γ` is outside `U`. This is the first step of
the trapping arguments for differential equations, where a quantity controlled on `[a, τ]` shows
that `γ τ` cannot lie on the frontier.
-/

public section

open Set

variable {α X : Type*} [ConditionallyCompleteLinearOrder α] [TopologicalSpace α] [OrderTopology α]
  [DenselyOrdered α] [TopologicalSpace X] {γ : α → X} {a b : α} {U : Set X}

/-- **First exit from an open set.** If `γ` is continuous on `[a, b]`, with `γ a` in an open set
`U` and `γ b` outside it, then there is a first time `τ ∈ (a, b]` at which `γ` leaves `U`: `γ`
maps `[a, τ)` into `U` and `γ τ` lies on the frontier of `U`. -/
theorem ContinuousOn.exists_mem_Ioc_mem_frontier_mapsTo_Ico (hγ : ContinuousOn γ (Icc a b))
    (hab : a ≤ b) (hU : IsOpen U) (ha : γ a ∈ U) (hb : γ b ∉ U) :
    ∃ τ ∈ Ioc a b, γ τ ∈ frontier U ∧ MapsTo γ (Ico a τ) U := by
  -- `τ` is the infimum of the closed set `S` of times at which `γ` is outside `U`.
  set S := Icc a b ∩ γ ⁻¹' Uᶜ
  have hSb : BddBelow S := ⟨a, fun u hu ↦ hu.1.1⟩
  have hτ : sInf S ∈ S :=
    (hγ.preimage_isClosed_of_isClosed isClosed_Icc hU.isClosed_compl).csInf_mem
      ⟨b, right_mem_Icc.2 hab, hb⟩ hSb
  set τ := sInf S
  have hτa : a < τ := hτ.1.1.lt_of_ne fun h ↦ hτ.2 (h ▸ ha)
  have hmaps : MapsTo γ (Ico a τ) U := fun u hu ↦ by
    by_contra h
    exact (csInf_le hSb ⟨⟨hu.1, hu.2.le.trans hτ.1.2⟩, h⟩).not_gt hu.2
  refine ⟨τ, ⟨hτa, hτ.1.2⟩, hU.frontier_eq ▸ ⟨?_, hτ.2⟩, hmaps⟩
  -- By continuity, `γ τ` is a limit of points of `U`.
  have hcl : τ ∈ closure (Ico a τ) := by
    rw [closure_Ico hτa.ne]
    exact right_mem_Icc.2 hτa.le
  exact ((hγ τ hτ.1).mono (Ico_subset_Icc_self.trans (Icc_subset_Icc_right hτ.1.2))).mem_closure
    hcl hmaps
