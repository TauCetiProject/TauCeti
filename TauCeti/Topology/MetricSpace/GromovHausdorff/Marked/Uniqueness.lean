/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Topology.MetricSpace.GromovHausdorff.Marked.Basic

/-!
# Uniqueness of marked compact Gromov–Hausdorff limits

Compact metric spaces with correspondences of arbitrarily small distortion containing a
prescribed pair are isometric by an isometry between those two marks. This makes marked
compact GH limits unique up to an isometry preserving the distinguished points.

## References

* J. Morgan and G. Tian, *Ricci Flow and the Poincaré Conjecture*, Section 5.
* [LeanEval submissions](https://github.com/frenzymath/lean-eval-submissions)
* [Poincaré conjecture formalization](https://github.com/frenzymath/PoincareConjecture)
-/

public section

open Filter Set Metric
open scoped ENNReal Topology

namespace TauCeti

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]

variable [CompactSpace X] [CompactSpace Y]

/-- An arbitrarily small distortion bound on a marked correspondence gives a
mark-preserving isometry between the compact spaces. -/
theorem exists_isometryEquiv_of_forall_marked_distortion_lt
    (x : X) (y : Y)
    (h : ∀ ε > (0 : ℝ), ∃ C : Set (X × Y),
      IsCorrespondence C ∧ (x, y) ∈ C ∧ distortion C < ENNReal.ofReal ε) :
    ∃ e : X ≃ᵢ Y, e x = y := by
  obtain ⟨e, he, hxy, hcover⟩ :=
    exists_isometry_of_forall_marked_distortion_lt (a := x) (b := y) (K := univ) (by
      intro ε hε
      obtain ⟨C, hC, hxy, hD⟩ := h ε hε
      obtain ⟨hleft, hright⟩ := isCorrespondence_iff.mp hC
      exact ⟨C, hleft, hxy, hD, fun z _ ↦ hright z⟩)
  exact ⟨⟨Equiv.ofBijective e ⟨he.injective, fun z ↦ hcover (mem_univ z)⟩, he⟩, hxy⟩

/-- Two marked compact limits of a family along the same nontrivial filter are
isometric by an isometry between their marks. -/
theorem MarkedGHConverges.exists_isometryEquiv
    {ι : Type*} {A : ι → Type*} [∀ i, PseudoMetricSpace (A i)]
    {a : ∀ i, A i} {l : Filter ι} [l.NeBot] {x : X} {y : Y}
    (hx : MarkedGHConverges a l x) (hy : MarkedGHConverges a l y) :
    ∃ e : X ≃ᵢ Y, e x = y := by
  apply exists_isometryEquiv_of_forall_marked_distortion_lt
  intro ε hε
  have hhalf : 0 < ε / 2 := by positivity
  have hx' := (markedGHConverges_def a l x).mp hx (ε / 2) hhalf
  have hy' := (markedGHConverges_def a l y).mp hy (ε / 2) hhalf
  obtain ⟨i, ⟨C, hC, hax, hεC⟩, ⟨D, hD, hay, hεD⟩⟩ :=
    (hx'.and hy').exists
  have hxa : (x, a i) ∈ SetRel.inv C := SetRel.mem_inv.mpr hax
  refine ⟨SetRel.comp (SetRel.inv C) D, hC.inv.comp hD, SetRel.prodMk_mem_comp hxa hay, ?_⟩
  calc
    distortion (SetRel.comp (SetRel.inv C) D) ≤ distortion (SetRel.inv C) + distortion D :=
      distortion_comp_le (SetRel.inv C) D
    _ = distortion C + distortion D := by rw [distortion_inv]
    _ < ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) := ENNReal.add_lt_add hεC hεD
    _ = ENNReal.ofReal ε := by rw [← ENNReal.ofReal_add hhalf.le hhalf.le, add_halves]

end TauCeti
