/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.MetricSpace.Isometry

/-!
# Regular points of maps into metric spaces

For maps into real trees, regularity means that the image locally lies in a single geodesic
(He, Wentworth and Zhang, arXiv:2409.04956v2, Definition 5.3). The local interval coordinate
and the openness of the regular locus require neither a tree structure on the target nor continuity
of the map.
-/

public section

open Set Topology

namespace Metric

variable {M N T U : Type*} [TopologicalSpace M] [TopologicalSpace N]
  [PseudoEMetricSpace T] [PseudoEMetricSpace U]

/-- A map is geodesically regular at a point if it maps some neighbourhood of that point
into the isometric image of a real interval. -/
def IsGeodesicRegularAt (u : M → T) (p : M) : Prop :=
  ∃ V ∈ 𝓝 p, ∃ S : Set ℝ, S.OrdConnected ∧ ∃ ι : S → T, Isometry ι ∧ u '' V ⊆ range ι

/-- The neighbourhood and interval witnesses characterizing a regular point. -/
theorem isGeodesicRegularAt_def (u : M → T) (p : M) :
    IsGeodesicRegularAt u p ↔
      ∃ V ∈ 𝓝 p, ∃ S : Set ℝ, S.OrdConnected ∧ ∃ ι : S → T, Isometry ι ∧ u '' V ⊆ range ι :=
  Iff.rfl

variable {u : M → T} {p : M}

/-- The geodesically regular locus is open. -/
theorem isOpen_setOf_isGeodesicRegularAt (u : M → T) :
    IsOpen {p | IsGeodesicRegularAt u p} := by
  rw [isOpen_iff_mem_nhds]
  rintro p ⟨V, hV, h⟩
  exact Filter.mem_of_superset (eventually_eventually_nhds.mpr hV) fun q hq ↦ ⟨V, hq, h⟩

/-- Near a regular point there is an interval coordinate for the map. On the same open
neighbourhood the coordinate is continuous exactly when the original map is. -/
theorem IsGeodesicRegularAt.exists_eqOn (h : IsGeodesicRegularAt u p) :
    ∃ V : Set M, IsOpen V ∧ p ∈ V ∧ ∃ S : Set ℝ, S.OrdConnected ∧
      ∃ (ι : S → T) (f : M → S), Isometry ι ∧ EqOn (ι ∘ f) u V ∧
        (ContinuousOn f V ↔ ContinuousOn u V) := by
  obtain ⟨W, hW, S, hS, ι, hi, hu⟩ := h
  obtain ⟨V, hVW, hV, hp⟩ := _root_.mem_nhds_iff.mp hW
  obtain ⟨s, -⟩ := hu (mem_image_of_mem u (hVW hp))
  let : Nonempty S := ⟨s⟩
  let f := Function.invFun ι ∘ u
  have he : EqOn (ι ∘ f) u V := fun x hx ↦
    Function.invFun_eq (hu (mem_image_of_mem u (hVW hx)))
  exact ⟨V, hV, hp, S, hS, ι, f, hi, he,
    hi.comp_continuousOn_iff.symm.trans (continuousOn_congr he)⟩

/-- Continuous changes of source preserve regularity at the point of composition. -/
theorem IsGeodesicRegularAt.comp {v : N → M} {q : N}
    (h : IsGeodesicRegularAt u (v q)) (hv : ContinuousAt v q) :
    IsGeodesicRegularAt (u ∘ v) q := by
  obtain ⟨V, hV, S, hS, ι, hi, hu⟩ := h
  refine ⟨v ⁻¹' V, hv hV, S, hS, ι, hi, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  exact hu ⟨v x, hx, rfl⟩

/-- A homeomorphic change of source pulls back the regular locus. -/
@[simp]
theorem _root_.Homeomorph.isGeodesicRegularAt_comp_iff (e : N ≃ₜ M) {q : N} :
    IsGeodesicRegularAt (u ∘ e) q ↔ IsGeodesicRegularAt u (e q) := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.comp e.continuous.continuousAt⟩
  have h' : IsGeodesicRegularAt (u ∘ e) (e.symm (e q)) := by simpa
  simpa [Function.comp_assoc] using h'.comp e.symm.continuous.continuousAt

/-- Postcomposing with an isometry takes the witnessing geodesic to a geodesic. -/
theorem IsGeodesicRegularAt.isometry_comp (h : IsGeodesicRegularAt u p)
    {g : T → U} (hg : Isometry g) : IsGeodesicRegularAt (g ∘ u) p := by
  obtain ⟨V, hV, S, hS, ι, hi, hu⟩ := h
  refine ⟨V, hV, S, hS, g ∘ ι, hg.comp hi, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨s, hs⟩ := hu (mem_image_of_mem u hx)
  exact ⟨s, congrArg g hs⟩

/-- An isometric equivalence of targets preserves and reflects regularity. -/
@[simp]
theorem _root_.IsometryEquiv.comp_isGeodesicRegularAt_iff (e : T ≃ᵢ U) :
    IsGeodesicRegularAt (e ∘ u) p ↔ IsGeodesicRegularAt u p := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.isometry_comp e.isometry⟩
  simpa [Function.comp_def] using h.isometry_comp e.symm.isometry

/-- Every point of a real-valued map is regular. -/
@[simp]
theorem isGeodesicRegularAt_real (f : M → ℝ) (p : M) : IsGeodesicRegularAt f p := by
  refine ⟨univ, Filter.univ_mem, univ, ordConnected_univ, Subtype.val, isometry_subtypeVal, ?_⟩
  exact fun y _ ↦ ⟨⟨y, mem_univ y⟩, rfl⟩

end Metric
