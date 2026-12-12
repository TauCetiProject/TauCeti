/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import Mathlib.Topology.MetricSpace.CoveringNumbers
public import TauCeti.Topology.MetricSpace.GromovHausdorff.Correspondence
import TauCeti.Topology.MetricSpace.Pseudo.Defs

/-!
# Covering and packing numbers under Gromov–Hausdorff approximation

A correspondence transfers a cover by increasing its radius by the distortion. It transfers a
separated set by decreasing its separation by the same amount. In a compact Gromov–Hausdorff
coupling the distortion is at most twice the Gromov–Hausdorff distance.

## References

* https://github.com/frenzymath/lean-eval-submissions
* https://github.com/frenzymath/PoincareConjecture
-/

public section

open Set Metric
open _root_.GromovHausdorff
open scoped ENNReal NNReal

namespace TauCeti.GromovHausdorff

section Correspondence

variable {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y] {C : Set (X × Y)}

/-- Transferring an internal cover through a correspondence costs at most its radial distortion. -/
theorem _root_.TauCeti.IsCorrespondence.coveringNumber_le (hC : IsCorrespondence C) {ε r : ℝ≥0}
    (hD : ∀ a ∈ C, ∀ b ∈ C, |dist a.1 b.1 - dist a.2 b.2| ≤ ε) :
    coveringNumber (r + ε) (univ : Set Y) ≤ coveringNumber r (univ : Set X) := by
  classical
  by_cases hfin : coveringNumber r (univ : Set X) = ⊤
  · simp [hfin]
  obtain ⟨s, -, _, hs, hcard⟩ := exists_set_encard_eq_coveringNumber hfin
  obtain ⟨hleft, hright⟩ := isCorrespondence_iff.mp hC
  choose f hf using hleft
  refine (IsCover.coveringNumber_le_encard (subset_univ (f '' s)) ?_).trans
    ((encard_image_le f s).trans_eq hcard)
  apply IsCover.of_subset_iUnion_closedBall
  intro y _
  obtain ⟨x, hx⟩ := hright y
  obtain ⟨z, hz, hdist⟩ := mem_iUnion₂.mp (hs.subset_iUnion_closedBall (mem_univ x))
  refine mem_iUnion₂.mpr ⟨f z, mem_image_of_mem _ hz, ?_⟩
  have h := neg_le_of_abs_le (hD (x, y) hx (z, f z) (hf z))
  have hxz := mem_closedBall.mp hdist
  rw [mem_closedBall, NNReal.coe_add]
  linarith

/-- For a correspondence of distortion at most `ε`, the packing number of `X` at scale
`r + ε` is at most the packing number of `Y` at scale `r`. -/
theorem _root_.TauCeti.IsCorrespondence.packingNumber_le (hC : IsCorrespondence C) {ε r : ℝ≥0}
    (hD : ∀ a ∈ C, ∀ b ∈ C, |dist a.1 b.1 - dist a.2 b.2| ≤ ε) :
    packingNumber (r + ε) (univ : Set X) ≤ packingNumber r (univ : Set Y) := by
  classical
  choose f hf using (isCorrespondence_iff.mp hC).1
  rw [packingNumber]
  refine iSup_le fun s ↦ iSup_le fun _ ↦ iSup_le fun hs ↦ ?_
  have hsep {x z : X} (hx : x ∈ s) (hz : z ∈ s) (hne : x ≠ z) :
      (r : ℝ) < dist (f x) (f z) := by
    have hdist := (coe_lt_edist (r + ε) x z).1 (hs hx hz hne)
    rw [NNReal.coe_add] at hdist
    have h := le_of_abs_le (hD (x, f x) (hf x) (z, f z) (hf z))
    linarith
  have hinj : InjOn f s := fun x hx z hz heq ↦ by
    by_contra hne
    have h := hsep hx hz hne
    rw [heq, dist_self] at h
    exact (not_lt_of_ge r.coe_nonneg) h
  have hsep' : IsSeparated (r : ℝ≥0∞) (f '' s) :=
    Set.Pairwise.image (f := f) fun x hx z hz hne ↦
      (coe_lt_edist r (f x) (f z)).2 (hsep hx hz hne)
  rw [← hinj.encard_image]
  exact hsep'.encard_le_packingNumber (subset_univ _)

end Correspondence

section Compact

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]
  [CompactSpace X] [CompactSpace Y] [Nonempty X] [Nonempty Y]

private theorem abs_dist_sub_dist_le_of_distortion_le {C : Set (X × Y)} {ε : ℝ≥0}
    (hD : distortion C ≤ ENNReal.ofReal (2 * ghDist X Y)) (h : 2 * ghDist X Y ≤ ε)
    {a b : X × Y} (ha : a ∈ C) (hb : b ∈ C) :
    |dist a.1 b.1 - dist a.2 b.2| ≤ ε :=
  (ENNReal.ofReal_le_ofReal_iff ε.coe_nonneg).1
    (distortion_le_iff.1 (hD.trans (ENNReal.ofReal_le_ofReal h)) a ha b hb)

/-- If the Gromov–Hausdorff distance is at most half of `ε`, an internal `r`-cover
of the first space gives an internal `(r + ε)`-cover of the second. -/
theorem coveringNumber_le_of_two_mul_ghDist_le {r ε : ℝ≥0}
    (h : 2 * _root_.GromovHausdorff.ghDist X Y ≤ ε) :
    coveringNumber (r + ε) (univ : Set Y) ≤ coveringNumber r (univ : Set X) := by
  obtain ⟨C, hC, hD⟩ := exists_correspondence_distortion_le (X := X) (Y := Y)
  exact hC.coveringNumber_le (fun _ ha _ hb ↦ abs_dist_sub_dist_le_of_distortion_le hD h ha hb)

/-- The packing number at separation `r + ε` is bounded by that of a compact
comparison space at separation `r` when twice the Gromov–Hausdorff distance is at most `ε`. -/
theorem packingNumber_le_of_two_mul_ghDist_le {r ε : ℝ≥0}
    (h : 2 * _root_.GromovHausdorff.ghDist X Y ≤ ε) :
    packingNumber (r + ε) (univ : Set X) ≤ packingNumber r (univ : Set Y) := by
  obtain ⟨C, hC, hD⟩ := exists_correspondence_distortion_le (X := X) (Y := Y)
  exact hC.packingNumber_le (fun _ ha _ hb ↦ abs_dist_sub_dist_le_of_distortion_le hD h ha hb)

end Compact

end TauCeti.GromovHausdorff
