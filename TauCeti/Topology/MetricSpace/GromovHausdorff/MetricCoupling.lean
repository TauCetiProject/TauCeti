/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.EMetricSpace.MetricCoupling.Infimum
public import TauCeti.Topology.MetricSpace.GromovHausdorff.Correspondence
import TauCeti.Topology.EMetricSpace.Basic

/-!
# Correspondences and metric couplings

A relation `C` of distortion at most `2 * η` determines the metric coupling
`x, y ↦ ⨅ (x', y') ∈ C, edist x x' + η + edist y' y`. Its cross distance is exactly `η`
throughout `C`. When `C` is a correspondence, the Hausdorff edistance of the two embedded carriers
is consequently at most `η`. Conversely, for a metric coupling whose Hausdorff term is less than
`r`, the pairs of cross distance less than `r` form a correspondence of distortion at most `2 * r`.

The construction follows Evans–Pitman–Winter, (2.12)–(2.13), and Miermont, proof of
Proposition 6. Its general distance-level form is in
`TauCeti.Topology.EMetricSpace.MetricCoupling.Infimum`.

## Main results

* `TauCeti.isMetricCoupling_biInf_of_distortion_le`: the explicit bounded-infimum coupling for any
  relation of bounded distortion.
* `ENNReal.biInf_edist_add_add_edist_eq_of_mem`: the exact cross distance at a related pair.
* `TauCeti.hausdorffEDist_range_inl_inr_le_of_infEDist_le`: the Hausdorff bound for the same
  coupling when the two projections of the relation are `r`-dense.
* `TauCeti.hausdorffEDist_le_of_isCorrespondence`: the Hausdorff bound for the same explicit
  coupling when the relation is a correspondence.
* `TauCeti.isCorrespondence_and_distortion_le_two_mul_of_hausdorffEDist_lt`: the strict sublevel
  correspondence and its distortion bound.

## References

* S. N. Evans, J. Pitman and A. Winter, *Rayleigh processes, real trees, and root growth with
  re-grafting*, Probab. Theory Related Fields 134 (2006), 81–126, arXiv:math/0402293v2,
  (2.12)–(2.13), p. 12.
* G. Miermont, *Tessellations of random maps of arbitrary genus*, Ann. Sci. Éc. Norm. Supér. 42
  (2009), 725–781, arXiv:0712.3688v2, proof of Proposition 6, pp. 39–40.
-/

public section

noncomputable section

open Set Metric
open scoped ENNReal

universe u v

namespace TauCeti

variable {X : Type u} {Y : Type v} [PseudoMetricSpace X] [PseudoMetricSpace Y]

/-- Any relation of distortion at most `2 * η` gives the explicit bounded-infimum metric coupling.
No totality assumption on the relation is needed. -/
theorem isMetricCoupling_biInf_of_distortion_le {C : Set (X × Y)} {η : ℝ≥0∞}
    (hη : distortion C ≤ 2 * η) :
    IsMetricCoupling
      (fun (x : X) (y : Y) ↦ ⨅ (p : X × Y) (_ : p ∈ C), edist x p.1 + η + edist p.2 y) := by
  apply isMetricCoupling_biInf_of_edist_edist_le
  intro p hp q hq
  rw [← ofReal_abs_dist_sub_dist_eq_edist_edist]
  exact distortion_le_iff.1 hη p hp q hq

/-- For a relation of distortion at most `2 * η` whose two projections are `r`-dense in the
carriers, the Hausdorff edistance between the two carriers embedded by the explicit bounded-infimum
coupling is at most `r + η`. -/
theorem hausdorffEDist_range_inl_inr_le_of_infEDist_le {C : Set (X × Y)} {η r : ℝ≥0∞}
    (hη : distortion C ≤ 2 * η) (hX : ∀ x, infEDist x (Prod.fst '' C) ≤ r)
    (hY : ∀ y, infEDist y (Prod.snd '' C) ≤ r) :
    @hausdorffEDist (X ⊕ Y) (isMetricCoupling_biInf_of_distortion_le hη).pseudoEMetricSpace
      (range Sum.inl) (range Sum.inr) ≤ r + η := by
  rw [(isMetricCoupling_biInf_of_distortion_le hη).hausdorffEDist_range_inl_inr]
  refine max_le (iSup_le fun x ↦ ?_) (iSup_le fun y ↦ ?_)
  · refine le_trans ?_ (add_le_add_left (hX x) η)
    simp only [infEDist, iInf_image, ENNReal.iInf_add]
    refine le_iInf₂ fun p hp ↦ iInf_le_of_le p.2 (iInf₂_le_of_le p hp ?_)
    rw [edist_self, add_zero]
  · refine le_trans ?_ (add_le_add_left (hY y) η)
    simp only [infEDist, iInf_image, ENNReal.iInf_add]
    refine le_iInf₂ fun p hp ↦ iInf_le_of_le p.1 (iInf₂_le_of_le p hp ?_)
    rw [edist_self, zero_add, add_comm, edist_comm]

/-- For a correspondence of distortion at most `2 * η`, the Hausdorff edistance between the two
carriers embedded by the explicit bounded-infimum coupling is at most `η`. -/
theorem hausdorffEDist_le_of_isCorrespondence {C : Set (X × Y)} (hC : IsCorrespondence C)
    {η : ℝ≥0∞} (hη : distortion C ≤ 2 * η) :
    @hausdorffEDist (X ⊕ Y) (isMetricCoupling_biInf_of_distortion_le hη).pseudoEMetricSpace
      (range Sum.inl) (range Sum.inr) ≤ η := by
  obtain ⟨hX, hY⟩ := isCorrespondence_iff.1 hC
  refine (hausdorffEDist_range_inl_inr_le_of_infEDist_le hη (r := 0)
    (fun x ↦ ?_) fun y ↦ ?_).trans_eq (zero_add η)
  · obtain ⟨y, hy⟩ := hX x
    exact (infEDist_zero_of_mem (mem_image_of_mem Prod.fst hy)).le
  · obtain ⟨x, hx⟩ := hY y
    exact (infEDist_zero_of_mem (mem_image_of_mem Prod.snd hx)).le

/-- If the Hausdorff term of a metric coupling is strictly less than `r`, its strict sublevel
relation is a correspondence of distortion at most `2 * r`. -/
theorem isCorrespondence_and_distortion_le_two_mul_of_hausdorffEDist_lt
    {f : X → Y → ℝ≥0∞} (hf : IsMetricCoupling f) {r : ℝ≥0∞}
    (h : @hausdorffEDist (X ⊕ Y) hf.pseudoEMetricSpace (range Sum.inl) (range Sum.inr) < r) :
    IsCorrespondence {p : X × Y | f p.1 p.2 < r} ∧
      distortion {p : X × Y | f p.1 p.2 < r} ≤ 2 * r := by
  have hlt : max (⨆ x, ⨅ y, f x y) (⨆ y, ⨅ x, f x y) < r := by
    rwa [← hf.hausdorffEDist_range_inl_inr]
  refine ⟨isCorrespondence_iff.2 ⟨fun x ↦ ?_, fun y ↦ ?_⟩,
    distortion_le_iff.2 fun p hp q hq ↦ ?_⟩
  · have hx : (⨅ y, f x y) < r := (le_iSup (fun x ↦ ⨅ y, f x y) x).trans_lt
      (max_lt_iff.1 hlt).1
    exact iInf_lt_iff.1 hx
  · have hy : (⨅ x, f x y) < r := (le_iSup (fun y ↦ ⨅ x, f x y) y).trans_lt
      (max_lt_iff.1 hlt).2
    exact iInf_lt_iff.1 hy
  · calc
      ENNReal.ofReal |dist p.1 q.1 - dist p.2 q.2| =
          edist (edist p.1 q.1) (edist p.2 q.2) := by
        rw [ofReal_abs_dist_sub_dist_eq_edist_edist]
      _ ≤ f p.1 p.2 + f q.1 q.2 := hf.edist_edist_le_add p.1 q.1 p.2 q.2
      _ ≤ r + r := add_le_add hp.le hq.le
      _ = 2 * r := (two_mul r).symm

end TauCeti
