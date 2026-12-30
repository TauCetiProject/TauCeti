/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Spectral.ProConstructible
import TauCeti.Topology.Sober

/-!
# Immediate specializations and constructible sets

To check openness of a constructible subset of a spectral space, it suffices to check
stability under immediate generalizations. A specialization crossing into the subset can
be shortened to one with no intermediate point, even in infinite Krull dimension.

This criterion is used to descend quasi-compact opens along arc-covers in the proof of
the spectral characterization of arc-covers (Bhatt and Mathew, *The arc-topology*,
Proposition 2.19).
-/

public section

open Set Topology

namespace TauCeti

variable {X : Type*} [TopologicalSpace X]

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

end TauCeti
