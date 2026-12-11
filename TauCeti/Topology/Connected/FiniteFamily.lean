/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Connected.Clopen
public import Mathlib.Topology.Separation.Hausdorff

/-!
# Continuous choices from a finite family

A continuous function taking its values in a finite family of continuous functions must choose
the same member throughout a connected parameter space, provided that member is pointwise
distinct from all the others. This is useful for comparing different continuous labellings of
simple roots: agreement at one parameter forces agreement everywhere.

Locally, distinctness can be replaced by persistence of collisions: if every family member
agreeing with the chosen member at the central parameter continues to agree nearby, a
continuous selection agrees with that member on a neighborhood. In particular, a continuous
selection among continuous branches through the points of a multiset is, near the central
parameter, the branch through its central value
(`TauCeti.eventually_apply_eq_of_eventually_mem_map`).
-/

public section

open Set Topology

namespace TauCeti

/-- A continuous selection from a finite continuous family agrees locally with a chosen
member if their values agree at the central parameter and collisions with that member
persist nearby. -/
theorem eventuallyEq_of_continuousAt_mem_range {B Y ι : Type*} [TopologicalSpace B]
    [TopologicalSpace Y] [T2Space Y] [Finite ι] {r : ι → B → Y} {f : B → Y} {b₀ : B}
    (hr : ∀ j, ContinuousAt (r j) b₀) (hf : ContinuousAt f b₀)
    (hmem : ∀ᶠ b in 𝓝 b₀, f b ∈ range (fun j ↦ r j b)) {i : ι}
    (h₀ : r i b₀ = f b₀)
    (hcollision : ∀ j, r j b₀ = r i b₀ → r j =ᶠ[𝓝 b₀] r i) :
    r i =ᶠ[𝓝 b₀] f := by
  have hsep : ∀ᶠ b in 𝓝 b₀, ∀ j, r j b = f b → r j b = r i b := by
    refine Filter.eventually_all.2 fun j ↦ ?_
    by_cases hj : r j b₀ = r i b₀
    · exact (hcollision j hj).mono fun _ hb _ ↦ hb
    · exact ((hr j).ne_iff_eventually_ne hf).1 (h₀ ▸ hj) |>.mono fun _ hb heq ↦ (hb heq).elim
  filter_upwards [hmem, hsep] with b ⟨j, hj⟩ hsb
  exact (hsb j hj).symm.trans hj

/-- **A continuous selection among finitely many branches follows one branch.** Let `f w`, for `w`
in a multiset `s`, be maps into a Hausdorff space, continuous at `x` with `f w x = w`, and let `u`
be continuous at `x` with `u z` one of the values `f w z`, `w ∈ s`, for every `z` near `x`. Then
near `x` the map `u` is the branch through `u x`: `f (u x) z = u z`. For instance, a continuous
root of a family of polynomials follows the branch of roots through its value. -/
theorem eventually_apply_eq_of_eventually_mem_map {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [T2Space Y] {s : Multiset Y} {f : Y → X → Y} {u : X → Y} {x : X}
    (hf : ∀ w ∈ s, f w x = w ∧ ContinuousAt (f w) x) (hu : ContinuousAt u x)
    (hmem : ∀ᶠ z in 𝓝 x, u z ∈ s.map fun w ↦ f w z) : ∀ᶠ z in 𝓝 x, f (u x) z = u z := by
  classical
  -- the branches are indexed by the distinct points of `s`, and the one through `u x` is unique
  have hf' (w : s.toFinset) := hf w (Multiset.mem_toFinset.1 w.property)
  have hx : u x ∈ s.toFinset := by
    obtain ⟨w, hw, hwx⟩ := Multiset.mem_map.1 hmem.self_of_nhds
    rwa [← hwx, (hf w hw).1, Multiset.mem_toFinset]
  exact eventuallyEq_of_continuousAt_mem_range (r := fun w : s.toFinset ↦ f w) (i := ⟨u x, hx⟩)
    (fun w ↦ (hf' w).2) hu (hmem.mono fun z hz ↦ by
      obtain ⟨w, hw, hwz⟩ := Multiset.mem_map.1 hz
      exact ⟨⟨w, Multiset.mem_toFinset.2 hw⟩, hwz⟩) (hf' ⟨u x, hx⟩).1
    fun j hj ↦ by rw [Subtype.ext ((hf' j).1.symm.trans (hj.trans (hf' ⟨u x, hx⟩).1))]

/-- A continuous choice from finitely many continuous functions on a preconnected space agrees
everywhere with the member it chooses at one point, provided that member is pointwise distinct
from all the others. -/
theorem eq_of_continuous_mem_range {B Y ι : Type*} [TopologicalSpace B]
    [PreconnectedSpace B] [TopologicalSpace Y] [T2Space Y] [Finite ι]
    {r : ι → B → Y} {f : B → Y} {i : ι} {b₀ : B} (hr : ∀ j, Continuous (r j))
    (hf : Continuous f) (hdistinct : ∀ b j, r j b = r i b → j = i)
    (hmem : ∀ b, f b ∈ range (fun j ↦ r j b)) (h₀ : r i b₀ = f b₀) : r i = f := by
  have hopen : IsOpen {b | r i b = f b} := isOpen_iff_mem_nhds.2 fun b hb ↦
    eventuallyEq_of_continuousAt_mem_range (fun j ↦ (hr j).continuousAt) hf.continuousAt
      (.of_forall hmem) hb fun j hj ↦ by rw [hdistinct b j hj]
  exact funext <| eq_univ_iff_forall.1 <|
    IsClopen.eq_univ ⟨isClosed_eq (hr i) hf, hopen⟩ ⟨b₀, h₀⟩

end TauCeti
