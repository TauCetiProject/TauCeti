/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.LocalAtTarget

/-!
# Quotient maps are local on the target

A continuous map is a quotient map if and only if its restrictions over the members of an open cover
of the target are quotient maps. This is the analogue for quotient maps of
`TopologicalSpace.IsOpenCover.isOpenMap_iff_restrictPreimage` and
`TopologicalSpace.IsOpenCover.isClosedMap_iff_restrictPreimage`.

## Main results

* `TopologicalSpace.IsOpenCover.isQuotientMap_iff_restrictPreimage`: being a quotient map is local
  on the target.

## References

* N. Bourbaki, *General Topology*, Chapter I, §3.
-/

public section

open Topology

namespace TopologicalSpace.IsOpenCover

/-- A continuous map is a quotient map if and only if its restriction over each member of an open
cover of the target is a quotient map. -/
theorem isQuotientMap_iff_restrictPreimage {ι X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {f : X → Y} {U : ι → Opens Y} (hU : IsOpenCover U) (hf : Continuous f) :
    IsQuotientMap f ↔ ∀ i, IsQuotientMap ((U i).carrier.restrictPreimage f) := by
  simp only [Opens.carrier_eq_coe]
  refine ⟨fun h i ↦ h.restrictPreimage_isOpen (U i).isOpen, fun h ↦
    isQuotientMap_iff_isClosed.2 ⟨?_, fun s ↦ ⟨fun hs ↦ hs.preimage hf, fun hs ↦ ?_⟩⟩⟩
  · exact (Set.surjective_iff_surjective_of_iUnion_eq_univ hU.iSup_set_eq_univ).2 fun i ↦
      (h i).surjective
  · refine hU.isClosed_iff_coe_preimage.2 fun i ↦ (h i).isClosed_preimage.1 ?_
    have hsq : (U i : Set Y).restrictPreimage f ⁻¹' (Subtype.val ⁻¹' s) =
        Subtype.val ⁻¹' (f ⁻¹' s) := by
      ext x
      simp only [Set.mem_preimage, Set.restrictPreimage, Set.MapsTo.val_restrict_apply]
    -- The goal is over `↥(U i)`, which is `↥(U i : Set Y)` by definition. State it over the
    -- latter, so that `hsq` rewrites.
    have hc : IsClosed ((U i : Set Y).restrictPreimage f ⁻¹' (Subtype.val ⁻¹' s)) := by
      rw [hsq]
      exact hs.preimage continuous_subtypeVal
    exact hc

end TopologicalSpace.IsOpenCover
