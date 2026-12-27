/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Spectral.WLocal.Basic

/-! # Sections of open covers

The splitting condition in DiamondsAndVStacks D1.1 admits a formulation using the
disjoint union of the members of the cover.
-/

@[expose] public section

namespace TauCeti

universe u

/-- Every open cover of `X` splits exactly when the projection from the disjoint union of
the members of each indexed open cover admits a continuous section. -/
theorem openCoversSplit_iff_exists_continuous_section (X : Type u) [TopologicalSpace X] :
    OpenCoversSplit X ↔
      ∀ (ι : Type u) (U : ι → Set X), (∀ i, IsOpen (U i)) → ⋃ i, U i = Set.univ →
        ∃ s : X → Σ i, U i, Continuous s ∧ ∀ x, (s x).2.val = x := by
  rw [openCoversSplit_iff_iUnion]
  constructor
  · intro h ι U ho hc
    obtain ⟨g, hg, hloc⟩ := h ι U ho hc
    refine ⟨fun x ↦ ⟨g x, x, hg x⟩, continuous_def.mpr ?_, fun _ ↦ rfl⟩
    intro V hV
    refine isOpen_iff_forall_mem_open.mpr fun x hx ↦ ?_
    have hopen := (ho (g x)).isOpenMap_subtypeVal _ (isOpen_sigma_iff.mp hV (g x))
    refine ⟨{y | g y = g x} ∩ _, ?_, (hloc.isOpen_fiber _).inter hopen,
      rfl, ⟨⟨x, hg x⟩, hx, rfl⟩⟩
    rintro y ⟨he, z, hz, rfl⟩
    have eq : (⟨g z.val, z.val, hg z.val⟩ : Σ i, U i) = ⟨g x, z⟩ :=
      Sigma.ext he ((Subtype.heq_iff_coe_eq fun y ↦
        iff_of_eq (congrArg (fun i ↦ y ∈ U i) he)).mpr rfl)
    exact (congrArg (· ∈ V) eq).mpr hz
  · intro h ι U ho hc
    obtain ⟨s, hs, hsec⟩ := h ι U ho hc
    refine ⟨fun x ↦ (s x).1, fun x ↦ ?_, IsLocallyConstant.iff_isOpen_fiber.mpr fun i ↦
      (isOpen_sigma_fst_preimage {i}).preimage hs⟩
    simpa only [hsec x] using (s x).2.property

end TauCeti
