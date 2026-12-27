/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Spectral.Thomason
public import TauCeti.Topology.Compactness.Compact

/-!
# Visibility and specialization chains

A visible point has Thomason closure. Weak visibility only asks that its singleton be a
difference of Thomason sets. We test both conditions using quasi-compact opens of the original
space. When every point is comparable to the given point, the two tests coincide in a T0
prespectral space.

This accounts for the obstruction at the closed end of the height chain in the spectrum of
finite p-local spectra. The finite heights form a nonempty specialization chain with no last
element, so their union cannot be the quasi-compact open required for weak visibility.

## References

* P. Balmer and G. Favi, *Generalized tensor idempotents and the telescope conjecture*,
  Example 7.11.
* T. Barthel, D. Heard and B. Sanders, *Stratification in tensor triangular geometry with
  applications to spectral Mackey functors*, Remark 11.11.
-/

public section

open Set Topology TopologicalSpace

namespace TauCeti

variable {X : Type*} [TopologicalSpace X] (x : X)

/-- Visibility is equivalent to quasi-compactness of the complement of the point closure. -/
theorem isOpen_closure_singleton_inverseTopology_iff :
    IsOpen[inverseTopology X] (closure {x}) ↔ IsCompact (closure ({x} : Set X))ᶜ := by
  refine ⟨fun h ↦ ?_, isOpen_inverseTopology_of_isClosed isClosed_closure⟩
  obtain ⟨S, hS, hEq⟩ := isOpen_inverseTopology_iff_sUnion.mp h
  obtain ⟨t, ht, hx⟩ := mem_sUnion.mp (hEq ▸ (subset_closure (mem_singleton x)) :
    x ∈ ⋃₀ S)
  have he : closure {x} = t :=
    (closure_minimal (singleton_subset_iff.mpr hx) (hS t ht).1).antisymm
      (hEq.symm ▸ subset_sUnion_of_mem ht)
  rw [he]
  exact (hS t ht).2

/-- In a prespectral space, a point is weakly visible precisely when a quasi-compact open
avoids it and contains every other generalization of it. -/
theorem isLocallyClosed_singleton_inverseTopology_iff [PrespectralSpace X] :
    @IsLocallyClosed X (inverseTopology X) {x} ↔
      ∃ U : Set X, IsOpen U ∧ IsCompact U ∧ x ∉ U ∧ ∀ y, y ⤳ x → y ≠ x → y ∈ U := by
  constructor
  · intro h
    obtain ⟨A, B, hA, hB, he⟩ := h
    have hx : x ∈ A ∩ B := he ▸ mem_singleton x
    obtain ⟨S, hS, hEq⟩ := isOpen_inverseTopology_iff_sUnion.mp hA
    obtain ⟨t, ht, hxt⟩ := mem_sUnion.mp (hEq ▸ hx.1 : x ∈ ⋃₀ S)
    refine ⟨tᶜ, (hS t ht).1.isOpen_compl, (hS t ht).2, fun h ↦ h hxt, ?_⟩
    intro y hy hne hyt
    apply hne
    apply mem_singleton_iff.mp
    rw [he]
    exact ⟨hEq.symm ▸ mem_sUnion_of_mem hyt ht,
      @Specializes.mem_closed X (inverseTopology X) _ _ _ hy.inverseTopology hB hx.2⟩
  · rintro ⟨U, ho, hc, hx, hgen⟩
    refine ⟨Uᶜ, @closure X (inverseTopology X) {x},
      (isClosed_inverseTopology_of_isOpen ho hc).isOpen_compl,
      @isClosed_closure X (inverseTopology X) _, ?_⟩
    ext y
    rw [mem_inter_iff, mem_compl_iff, ← @specializes_iff_mem_closure X (inverseTopology X),
      specializes_inverseTopology_iff, mem_singleton_iff]
    exact ⟨by rintro rfl; exact ⟨hx, specializes_refl _⟩,
      fun h ↦ Classical.byContradiction fun hne ↦ h.1 (hgen y h.2 hne)⟩

/-- If every point is comparable with `x`, there is only one pair of specialization-stable
sets whose difference isolates `x`. In particular this determines both Thomason sets in
a presentation of a weakly visible point on a specialization chain. -/
theorem eq_closure_of_sdiff_eq_singleton (h : ∀ y, y ⤳ x ∨ x ⤳ y)
    {U V : Set X} (hU : StableUnderSpecialization U) (hV : StableUnderSpecialization V)
    (he : U \ V = {x}) : U = closure {x} ∧ V = closure {x} \ {x} := by
  have hx : x ∈ U \ V := he.symm ▸ mem_singleton x
  have lower : ∀ y ∈ V, x ⤳ y := fun y hy ↦
    (h y).resolve_left fun hyx ↦ hx.2 (hV hyx hy)
  have hu : U = closure {x} := by
    ext y
    rw [← specializes_iff_mem_closure]
    refine ⟨fun hy ↦ ?_, fun hxy ↦ hU hxy hx.1⟩
    by_cases hyv : y ∈ V
    · exact lower y hyv
    · have hyx : y ∈ U \ V := ⟨hy, hyv⟩
      rw [he, mem_singleton_iff] at hyx
      exact hyx ▸ specializes_refl _
  refine ⟨hu, ?_⟩
  have sub : V ⊆ U := fun y hy ↦ hU (lower y hy) hx.1
  rw [← hu, ← he, Set.sdiff_sdiff_cancel_left sub]

/-- In a T₀ prespectral space, a point comparable with every point under specialization
is weakly visible if and only if it is visible. -/
theorem isLocallyClosed_singleton_inverseTopology_iff_isOpen_closure [PrespectralSpace X]
    [T0Space X] (h : ∀ y, y ⤳ x ∨ x ⤳ y) :
    @IsLocallyClosed X (inverseTopology X) {x} ↔ IsOpen[inverseTopology X] (closure {x}) := by
  refine ⟨fun hx ↦ ?_, isLocallyClosed_singleton_inverseTopology_of_isOpen_closure x⟩
  obtain ⟨U, ho, hc, hxU, hgen⟩ := (isLocallyClosed_singleton_inverseTopology_iff x).mp hx
  apply (isOpen_closure_singleton_inverseTopology_iff x).mpr
  have he : (closure ({x} : Set X))ᶜ = U := by
    ext y
    rw [mem_compl_iff, ← specializes_iff_mem_closure]
    exact ⟨fun hy ↦ hgen y ((h y).resolve_right hy) (by rintro rfl; exact hy (specializes_refl _)),
      fun hy hxy ↦ hxU (hxy.mem_open ho hy)⟩
  rwa [he]

/-- If the points outside the closure form a nonempty specialization chain, visibility
is equivalent to that chain having a last point. This detects the missing predecessor at
a limit height. -/
theorem isOpen_closure_singleton_inverseTopology_iff_exists_forall_specializes
    (hne : (closure ({x} : Set X))ᶜ.Nonempty)
    (hc : IsChain (· ⤳ ·) (closure ({x} : Set X))ᶜ) :
    IsOpen[inverseTopology X] (closure {x}) ↔
      ∃ y ∈ (closure ({x} : Set X))ᶜ, ∀ z ∈ (closure ({x} : Set X))ᶜ, z ⤳ y := by
  rw [isOpen_closure_singleton_inverseTopology_iff]
  exact isCompact_iff_exists_forall_specializes hne hc

end TauCeti
