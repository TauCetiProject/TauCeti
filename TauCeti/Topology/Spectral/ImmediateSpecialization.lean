/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Spectral.Submersion
import TauCeti.Topology.Sober

/-!
# Immediate specializations and spectral submersions

To check openness of a constructible subset of a spectral space, it suffices to check
stability under immediate generalizations. A specialization crossing into the subset can
be shortened to one with no intermediate point, even in infinite Krull dimension.

Thus lifting immediate specializations suffices for descent of quasi-compact opens.
Conversely, over a space consisting of a single specialization pair, a spectral submersion
lifts the pair. These are the topological steps in the spectral characterization of
arc-covers (Bhatt and Mathew, *The arc-topology*, Proposition 2.19).
-/

public section

open Set Topology

namespace TauCeti

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

attribute [local instance] specializationOrder in
/-- A constructible subset of a spectral space is open exactly when it contains every
immediate generalization of each of its points. Here the specialization order puts the
more general point above the more special one. -/
theorem _root_.Topology.IsConstructible.isOpen_iff_forall_covBy [SpectralSpace X] {U : Set X}
    (hU : IsConstructible U) :
    IsOpen U ↔ ∀ x y : X, y ⋖ x → y ∈ U → x ∈ U := by
  refine ⟨fun h _ _ hxy ↦ Specializes.mem_open hxy.le h, fun h ↦ ?_⟩
  have h₀ : IsProConstructible Uᶜ := hU.compl.isProConstructible
  have h₁ : IsProConstructible U := hU.isProConstructible
  rw [← isClosed_compl_iff, h₀.isClosed_iff_stableUnderSpecialization]
  intro x y hxy hx hy
  -- Choose a closed point among the generalizations of y outside U.
  let S := Uᶜ ∩ {z | z ⤳ y}
  have : CompactSpace S := (h₀.inter (isProConstructible_setOfPred_specializes y)).compactSpace
  obtain ⟨p, -, hp⟩ := isClosed_univ.exists_closed_singleton
    ⟨(⟨x, hx, hxy⟩ : S), trivial⟩
  -- Choose a generic point among the specializations of p inside U.
  have : QuasiSober U := h₁.quasiSober
  obtain ⟨q, hpq, hqy, hq⟩ :=
    (isClosed_closure.preimage (continuous_subtypeVal (p := (· ∈ U)))).exists_maximal_specializes
      (x := ⟨y, hy⟩) (specializes_iff_mem_closure.mp p.property.2)
  have hne : (q : X) ≠ p := fun e ↦ p.property.1 (e ▸ q.property)
  refine p.property.1 (h p q (WCovBy.covBy_of_ne ?_ hne) q.property)
  refine wcovBy_of_eq_or_eq (specializes_iff_mem_closure.mpr hpq) ?_
  intro z hzq hpz
  by_cases hz : z ∈ U
  · exact Or.inl (congrArg Subtype.val (hq ⟨z, hz⟩ (Specializes.mem_closure hpz)
      ((subtype_specializes_iff _ _).mpr hzq)))
  · let r : S := ⟨z, hz, Specializes.trans hzq ((subtype_specializes_iff _ _).mp hqy)⟩
    have hr : r ∈ ({p} : Set S) :=
      ((subtype_specializes_iff p r).mpr hpz).mem_closed hp rfl
    exact Or.inr (congrArg Subtype.val (mem_singleton_iff.mp hr))

/-- Over a space consisting of a single specialization pair, a spectral submersion lifts
the pair. The two endpoints may coincide. -/
theorem IsSpectralSubmersion.exists_specializes_of_forall_eq_or_eq
    [PrespectralSpace X] [QuasiSober X] [QuasiSeparatedSpace X]
    [T0Space Y] [PrespectralSpace Y] {f : X → Y} (hf : IsSpectralSubmersion f)
    {a b : Y} (hab : a ⤳ b) (hY : ∀ y, y = a ∨ y = b) :
    ∃ x y : X, x ⤳ y ∧ f x = a ∧ f y = b := by
  by_contra! h
  have hfin : (univ : Set Y).Finite :=
    ((finite_singleton b).insert a).subset fun y _ ↦ hY y
  have : CompactSpace X := isCompact_univ_iff.mp
    (hf.isSpectralMap.isCompact_preimage_of_isOpen isOpen_univ hfin.isCompact)
  have hc := (isProConstructible_singleton a).preimage hf.isSpectralMap
  have hclosed : IsClosed (f ⁻¹' {a}) := by
    refine hc.isClosed_iff_stableUnderSpecialization.mpr fun x y hxy hx ↦ ?_
    exact (hY (f y)).resolve_right (h x y hxy hx)
  have hk := ((isProConstructible_singleton b).preimage hf.isSpectralMap).isCompact
  have hne : a ≠ b := by
    obtain ⟨x, hx⟩ := hf.surjective a
    exact fun e ↦ h x x specializes_rfl hx (hx.trans e)
  have he : ({b} : Set Y) = {a}ᶜ := by
    ext y
    simp only [mem_singleton_iff, mem_compl_iff]
    exact ⟨fun e ↦ e ▸ Ne.symm hne, (hY y).resolve_left⟩
  have ho : IsOpen (f ⁻¹' {b}) := by
    rw [he, preimage_compl]
    exact hclosed.isOpen_compl
  exact hne (hab.mem_open (hf.isOpen_of_isOpen_preimage_of_isCompact_preimage ho hk) rfl)

end TauCeti
