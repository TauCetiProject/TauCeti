/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Compactness.Paracompact
public import Mathlib.Topology.Maps.Proper.Basic

/-!
# Paracompactness and proper maps

The source of a proper map to a paracompact space is paracompact. Given an open cover of the source,
finitely many of its members cover each fibre, and hence the preimage of a neighbourhood of the
base point of that fibre, since the map is closed. A locally finite refinement of the cover of the
target by these neighbourhoods pulls back to a locally finite refinement of the given cover.

## Main results

* `IsProperMap.paracompactSpace`: the source of a proper map to a paracompact space is paracompact.
-/

public section

open Set

/-- The source of a proper map to a paracompact space is paracompact. -/
theorem IsProperMap.paracompactSpace {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [ParacompactSpace Y] {f : X → Y} (hf : IsProperMap f) : ParacompactSpace X where
  locallyFinite_refinement ι u hu huniv := by
    -- Finitely many members of the cover contain the fibre over `y`.
    have hfib (y : Y) : ∃ F : Finset ι, f ⁻¹' {y} ⊆ ⋃ i ∈ F, u i :=
      (hf.isCompact_preimage isCompact_singleton).elim_finite_subcover u hu
        (huniv ▸ subset_univ _)
    choose F hF using hfib
    -- They contain the preimage of the neighbourhood `V y` of `y`, as `f` is closed.
    let V (y : Y) : Set Y := (f '' (⋃ i ∈ F y, u i)ᶜ)ᶜ
    have hV (y : Y) : IsOpen (V y) :=
      (hf.isClosedMap _ (isOpen_biUnion fun i _ ↦ hu i).isClosed_compl).isOpen_compl
    have hyV (y : Y) : y ∈ V y := by
      rintro ⟨x, hx, rfl⟩
      exact hx (hF (f x) rfl)
    have hVF (y : Y) (x : X) (hx : f x ∈ V y) : ∃ i ∈ F y, x ∈ u i := by
      by_contra h
      exact hx ⟨x, by simpa using h, rfl⟩
    obtain ⟨W, hW, hWuniv, hWfin, hWV⟩ := precise_refinement V hV
      (eq_univ_of_forall fun y ↦ mem_iUnion.2 ⟨y, hyV y⟩)
    refine ⟨ι, fun i ↦ ⋃ y ∈ {y | i ∈ F y}, f ⁻¹' W y ∩ u i, fun i ↦ ?_, ?_, fun x ↦ ?_,
      fun i ↦ ⟨i, iUnion₂_subset fun _ _ ↦ inter_subset_right⟩⟩
    · exact isOpen_biUnion fun y _ ↦ ((hW y).preimage hf.continuous).inter (hu i)
    · refine eq_univ_of_forall fun x ↦ ?_
      obtain ⟨y, hy⟩ := mem_iUnion.1 (hWuniv.ge (mem_univ (f x)))
      obtain ⟨i, hi, hxi⟩ := hVF y x (hWV y hy)
      exact mem_iUnion.2 ⟨i, mem_iUnion₂.2 ⟨y, hi, hy, hxi⟩⟩
    · obtain ⟨N, hN, hfin⟩ := hWfin (f x)
      refine ⟨f ⁻¹' N, hf.continuous.continuousAt hN,
        (hfin.biUnion fun y _ ↦ (F y).finite_toSet).subset ?_⟩
      rintro i ⟨z, hz, hzN⟩
      obtain ⟨y, hi, hzy, -⟩ := mem_iUnion₂.1 hz
      exact mem_iUnion₂.2 ⟨y, ⟨f z, hzy, hzN⟩, hi⟩
