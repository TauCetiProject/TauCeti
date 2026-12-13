/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.EMetricSpace.MetricCoupling
public import TauCeti.Topology.MetricSpace.GromovHausdorff.Correspondence
import TauCeti.Topology.EMetricSpace.Basic

/-!
# Correspondences and metric couplings

A correspondence `C` of distortion at most `2 * η` determines the metric coupling
`x, y ↦ ⨅ (x', y') ∈ C, edist x x' + η + edist y' y`. The cross distance is exactly `η`
throughout `C`, and the Hausdorff edistance of the two embedded carriers is at most `η`.
Conversely, for a metric coupling whose Hausdorff term is less than `r`, the pairs of cross
distance less than `r` form a correspondence of distortion at most `2 * r`.

The construction follows Evans–Pitman–Winter, (2.12)–(2.13), and Miermont, proof of
Proposition 6.

## Main results

* `TauCeti.isMetricCoupling_iInf_of_distortion_le`: the explicit infimum coupling for any relation
  of bounded distortion.
* `ENNReal.iInf_edist_add_add_edist_eq_of_mem`: the exact cross distance at a related pair.
* `TauCeti.exists_isMetricCoupling_and_hausdorffEDist_le_of_isCorrespondence`: the explicit infimum
  coupling, its cross bound on the correspondence, and its Hausdorff bound.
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

namespace ENNReal

/-- At a related pair, the raw infimum cross distance is exactly `η`. -/
theorem iInf_edist_add_add_edist_eq_of_mem {A : Type*} {B : Type*}
    [PseudoEMetricSpace A] [PseudoEMetricSpace B] {C : Set (A × B)} {x : A} {y : B}
    (η : ℝ≥0∞) (hp : (x, y) ∈ C) :
    (⨅ (q : A × B) (_ : q ∈ C), edist x q.1 + η + edist q.2 y) = η := by
  refine le_antisymm (iInf_le_of_le (x, y) (iInf_le_of_le hp (by simp))) ?_
  exact le_iInf fun _ ↦ le_iInf fun _ ↦ le_add_right (le_add_left le_rfl)

end ENNReal

namespace TauCeti

variable {X : Type u} {Y : Type v} [PseudoMetricSpace X] [PseudoMetricSpace Y]

/-- The coupling associated with a correspondence, written as an infimum over its subtype. -/
private noncomputable def correspondenceCross (C : Set (X × Y)) (η : ℝ≥0∞) (x : X) (y : Y) :
    ℝ≥0∞ :=
  ⨅ p : C, edist x p.val.1 + η + edist p.val.2 y

private theorem correspondenceCross_def (C : Set (X × Y)) (η : ℝ≥0∞) :
    correspondenceCross C η =
      fun (x : X) (y : Y) ↦ ⨅ (p : X × Y) (_ : p ∈ C), edist x p.1 + η + edist p.2 y := by
  funext x y
  rw [correspondenceCross, iInf_subtype']

/-- Distortion controls the extended distance between the two within-carrier distances. -/
private theorem edist_edist_le_two_mul_of_distortion_le {C : Set (X × Y)} {η : ℝ≥0∞}
    (hη : distortion C ≤ 2 * η) (p q : C) :
    edist (edist p.val.1 q.val.1) (edist p.val.2 q.val.2) ≤ 2 * η := by
  rw [← ofReal_abs_dist_sub_dist_eq_edist_edist]
  exact distortion_le_iff.1 hη p.val p.property q.val q.property

/-- Two cross terms bound a within-carrier distance when the related distances differ by at most
`2 * η`. -/
private theorem edist_le_add_add_of_edist_le_add_two_mul {A B : Type*}
    [PseudoEMetricSpace A] [PseudoEMetricSpace B] {η : ℝ≥0∞}
    (a a' p₁ q₁ : A) (b p₂ q₂ : B) (h : edist p₁ q₁ ≤ edist p₂ q₂ + 2 * η) :
    edist a a' ≤ (edist a p₁ + η + edist p₂ b) + (edist a' q₁ + η + edist q₂ b) := by
  calc
    edist a a' ≤ edist a p₁ + (edist p₁ q₁ + edist q₁ a') :=
      (edist_triangle a p₁ a').trans (by
        gcongr
        exact edist_triangle p₁ q₁ a')
    _ ≤ edist a p₁ + (edist p₂ q₂ + 2 * η + edist q₁ a') := by
      gcongr
    _ ≤ edist a p₁ + (edist p₂ b + edist q₂ b + 2 * η + edist q₁ a') := by
      gcongr
      simpa only [edist_comm b q₂] using edist_triangle p₂ b q₂
    _ = (edist a p₁ + η + edist p₂ b) + (edist a' q₁ + η + edist q₂ b) := by
      rw [two_mul, edist_comm q₁ a']
      ac_rfl

/-- Moving the left point changes the correspondence coupling by at most the distance moved. -/
private theorem correspondenceCross_le_edist_add_left (C : Set (X × Y)) (η : ℝ≥0∞)
    (x x' : X) (y : Y) :
    correspondenceCross C η x y ≤ edist x x' + correspondenceCross C η x' y := by
  simp only [correspondenceCross, ENNReal.add_iInf]
  refine le_iInf fun p ↦ iInf_le_of_le p ?_
  calc
    edist x p.val.1 + η + edist p.val.2 y ≤
        (edist x x' + edist x' p.val.1) + η + edist p.val.2 y := by
      gcongr
      exact edist_triangle x x' p.val.1
    _ = edist x x' + (edist x' p.val.1 + η + edist p.val.2 y) := by ac_rfl

/-- Moving the right point changes the correspondence coupling by at most the distance moved. -/
private theorem correspondenceCross_le_add_edist_right (C : Set (X × Y)) (η : ℝ≥0∞)
    (x : X) (y y' : Y) :
    correspondenceCross C η x y ≤ correspondenceCross C η x y' + edist y' y := by
  simp only [correspondenceCross, ENNReal.iInf_add]
  refine le_iInf fun p ↦ iInf_le_of_le p ?_
  calc
    edist x p.val.1 + η + edist p.val.2 y ≤
        edist x p.val.1 + η + (edist p.val.2 y' + edist y' y) := by
      gcongr
      exact edist_triangle p.val.2 y' y
    _ = (edist x p.val.1 + η + edist p.val.2 y') + edist y' y := by ac_rfl

/-- Related pairs bound a within-`X` distance by two correspondence cross distances. -/
private theorem edist_le_correspondenceCross_add {C : Set (X × Y)} {η : ℝ≥0∞}
    (hη : distortion C ≤ 2 * η) (x x' : X) (y : Y) :
    edist x x' ≤ correspondenceCross C η x y + correspondenceCross C η x' y := by
  simp only [correspondenceCross]
  rw [ENNReal.iInf_add]
  refine le_iInf fun p ↦ ?_
  rw [ENNReal.add_iInf]
  refine le_iInf fun q ↦ ?_
  have hpq := (ENNReal.edist_le_iff_le_add_right _ _ _).1
    (edist_edist_le_two_mul_of_distortion_le hη p q)
  exact edist_le_add_add_of_edist_le_add_two_mul x x' p.val.1 q.val.1 y p.val.2 q.val.2 hpq.1

/-- Related pairs bound a within-`Y` distance by two correspondence cross distances. -/
private theorem edist_le_correspondenceCross_add_right {C : Set (X × Y)} {η : ℝ≥0∞}
    (hη : distortion C ≤ 2 * η) (x : X) (y y' : Y) :
    edist y y' ≤ correspondenceCross C η x y + correspondenceCross C η x y' := by
  simp only [correspondenceCross]
  rw [ENNReal.iInf_add]
  refine le_iInf fun p ↦ ?_
  rw [ENNReal.add_iInf]
  refine le_iInf fun q ↦ ?_
  have hpq := (ENNReal.edist_le_iff_le_add_right _ _ _).1
    (edist_edist_le_two_mul_of_distortion_le hη p q)
  calc
    edist y y' ≤ (edist y p.val.2 + η + edist p.val.1 x) +
        (edist y' q.val.2 + η + edist q.val.1 x) :=
      edist_le_add_add_of_edist_le_add_two_mul y y' p.val.2 q.val.2 x p.val.1 q.val.1 hpq.2
    _ = (edist x p.val.1 + η + edist p.val.2 y) +
        (edist x q.val.1 + η + edist q.val.2 y') := by
      rw [edist_comm y p.val.2, edist_comm y' q.val.2, edist_comm p.val.1 x,
        edist_comm q.val.1 x]
      ac_rfl

/-- The infimum associated with a relation of bounded distortion is a metric coupling. -/
private theorem isMetricCoupling_correspondenceCross {C : Set (X × Y)} {η : ℝ≥0∞}
    (hη : distortion C ≤ 2 * η) : IsMetricCoupling (correspondenceCross C η) where
  le_edist_add_left := correspondenceCross_le_edist_add_left C η
  le_add_edist_right := correspondenceCross_le_add_edist_right C η
  edist_left_le := edist_le_correspondenceCross_add hη
  edist_right_le := edist_le_correspondenceCross_add_right hη

/-- Any relation of distortion at most `2 * η` gives the explicit infimum metric coupling. -/
theorem isMetricCoupling_iInf_of_distortion_le {C : Set (X × Y)} {η : ℝ≥0∞}
    (hη : distortion C ≤ 2 * η) :
    IsMetricCoupling
      (fun (x : X) (y : Y) ↦ ⨅ (p : X × Y) (_ : p ∈ C), edist x p.1 + η + edist p.2 y) := by
  rw [← correspondenceCross_def]
  exact isMetricCoupling_correspondenceCross hη

/-- A correspondence of distortion at most `2 * η` gives the explicit infimum metric coupling.
Its cross distance is at most `η` at every related pair, and the Hausdorff edistance between the
two embedded carriers is at most `η`. -/
theorem exists_isMetricCoupling_and_hausdorffEDist_le_of_isCorrespondence
    {C : Set (X × Y)} (hC : IsCorrespondence C) {η : ℝ≥0∞} (hη : distortion C ≤ 2 * η) :
    ∃ hf : IsMetricCoupling
      (fun (x : X) (y : Y) ↦ ⨅ (p : X × Y) (_ : p ∈ C), edist x p.1 + η + edist p.2 y),
      (∀ p ∈ C, (⨅ (q : X × Y) (_ : q ∈ C), edist p.1 q.1 + η + edist q.2 p.2) ≤ η) ∧
      @hausdorffEDist (X ⊕ Y) hf.pseudoEMetricSpace (range Sum.inl) (range Sum.inr) ≤ η := by
  have hf := isMetricCoupling_iInf_of_distortion_le hη
  have hcross : ∀ p ∈ C,
      (⨅ (q : X × Y) (_ : q ∈ C), edist p.1 q.1 + η + edist q.2 p.2) ≤ η := by
    intro p hp
    exact (η.iInf_edist_add_add_edist_eq_of_mem hp).le
  refine ⟨hf, hcross, ?_⟩
  rw [hf.hausdorffEDist_range_inl_inr]
  refine max_le (iSup_le fun x ↦ ?_) (iSup_le fun y ↦ ?_)
  · obtain ⟨y, hy⟩ := (isCorrespondence_iff.1 hC).1 x
    exact iInf_le_of_le y (hcross (x, y) hy)
  · obtain ⟨x, hx⟩ := (isCorrespondence_iff.1 hC).2 y
    exact iInf_le_of_le x (hcross (x, y) hx)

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
