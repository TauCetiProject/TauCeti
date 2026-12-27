/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.UnitInterval
public import TauCeti.Topology.MetricSpace.GromovHausdorff.Correspondence
import TauCeti.Topology.UnitInterval.Distance

/-!
# Diameter and the Gromov–Hausdorff distance

A correspondence with a singleton has distortion equal to the full extended diameter of the other
space. Consequently the distance from a nonempty compact metric space to a point is half its
diameter. In particular, diameter is `2`-Lipschitz for the Gromov–Hausdorff distance
(`TauCeti.abs_diam_sub_diam_le_two_mul_ghDist`).

Since isometric spaces have the same diameter, the diameter is a function
`GromovHausdorff.GHSpace.diam` on Mathlib's Gromov–Hausdorff space. This function is `2`-Lipschitz
(`GromovHausdorff.GHSpace.lipschitzWith_diam`), so the diameters of convergent classes converge.
-/

public section

open Set Metric GromovHausdorff
open scoped ENNReal

namespace TauCeti

/-- A correspondence with a subsingleton has distortion equal to the extended diameter of its
source. Boundedness and compactness are unnecessary at the level of correspondences. -/
theorem IsCorrespondence.distortion_eq_ediam_of_subsingleton {X Y : Type*}
    [PseudoMetricSpace X] [PseudoMetricSpace Y] [Subsingleton Y] {C : Set (X × Y)}
    (hC : IsCorrespondence C) : distortion C = ediam (univ : Set X) := by
  apply le_antisymm
  · rw [distortion_le_iff]
    intro u _ v _
    simpa [Subsingleton.elim u.2 v.2, edist_dist] using
      (edist_le_ediam_of_mem (mem_univ u.1) (mem_univ v.1))
  · apply ediam_le
    intro x _ x' _
    obtain ⟨y, hy⟩ := (isCorrespondence_iff.mp hC).1 x
    obtain ⟨y', hy'⟩ := (isCorrespondence_iff.mp hC).1 x'
    simpa [Subsingleton.elim y y', edist_dist] using
      ofReal_abs_dist_sub_dist_le_distortion hy hy'

/-- The Gromov–Hausdorff distance from a nonempty compact metric space to a one-point space
is half the diameter of the source. -/
theorem ghDist_eq_diam_div_two_of_subsingleton (X Y : Type*) [MetricSpace X] [CompactSpace X]
    [Nonempty X] [MetricSpace Y] [CompactSpace Y] [Nonempty Y] [Subsingleton Y] :
    ghDist X Y = diam (univ : Set X) / 2 := by
  have hd : (⨅ (C : Set (X × Y)) (_ : IsCorrespondence C), distortion C) = ediam (univ : Set X) :=
    (biInf_congr fun _ hC ↦ hC.distortion_eq_ediam_of_subsingleton).trans
      (biInf_const (s := {C : Set (X × Y) | IsCorrespondence C}) ⟨univ, isCorrespondence_univ⟩)
  have he := ghDist_eq_iInf_distortion X Y
  rw [hd] at he
  calc
    ghDist X Y = (ENNReal.ofReal (ghDist X Y)).toReal := (ENNReal.toReal_ofReal dist_nonneg).symm
    _ = (ediam (univ : Set X)).toReal / 2 := by rw [he, ENNReal.toReal_div]; norm_num
    _ = diam (univ : Set X) / 2 := rfl

/-- The diameters of two nonempty compact metric spaces differ by at most twice their
Gromov–Hausdorff distance. -/
theorem abs_diam_sub_diam_le_two_mul_ghDist (X Y : Type*) [MetricSpace X] [CompactSpace X]
    [Nonempty X] [MetricSpace Y] [CompactSpace Y] [Nonempty Y] :
    |diam (univ : Set X) - diam (univ : Set Y)| ≤ 2 * ghDist X Y := by
  have h : |ghDist X Unit - ghDist Y Unit| ≤ ghDist X Y :=
    abs_dist_sub_le (toGHSpace X) (toGHSpace Y) (toGHSpace Unit)
  rw [ghDist_eq_diam_div_two_of_subsingleton, ghDist_eq_diam_div_two_of_subsingleton,
    ← sub_div, abs_div, abs_of_pos (zero_lt_two : (0 : ℝ) < 2)] at h
  exact (div_le_iff₀' zero_lt_two).mp h

/-- The diameter of a Gromov–Hausdorff class. It is computed on any compact metric space in the
class by `GromovHausdorff.GHSpace.diam_toGHSpace`. -/
noncomputable def _root_.GromovHausdorff.GHSpace.diam (p : GHSpace) : ℝ :=
  Metric.diam (univ : Set p.Rep)

/-- The diameter of a class is the diameter of its chosen space. -/
theorem _root_.GromovHausdorff.GHSpace.diam_def (p : GHSpace) :
    p.diam = Metric.diam (univ : Set p.Rep) :=
  (rfl)

/-- The diameter of a class is nonnegative. -/
theorem _root_.GromovHausdorff.GHSpace.diam_nonneg (p : GHSpace) : 0 ≤ p.diam := by
  rw [GHSpace.diam_def]
  exact Metric.diam_nonneg

/-- The diameter of the class of `X` is the diameter of `X`. -/
@[simp]
theorem _root_.GromovHausdorff.GHSpace.diam_toGHSpace (X : Type*) [MetricSpace X] [CompactSpace X]
    [Nonempty X] : (toGHSpace X).diam = Metric.diam (univ : Set X) := by
  obtain ⟨e⟩ := toGHSpace_eq_toGHSpace_iff_isometryEquiv.1 (toGHSpace X).toGHSpace_rep
  rw [GHSpace.diam_def, e.diam_univ]

/-- The diameter is a `2`-Lipschitz function of the Gromov–Hausdorff class. -/
theorem _root_.GromovHausdorff.GHSpace.lipschitzWith_diam : LipschitzWith 2 GHSpace.diam :=
  .of_dist_le_mul fun p q ↦ by
    simpa only [Real.dist_eq, dist_ghDist, GHSpace.diam_def, NNReal.coe_ofNat] using
      abs_diam_sub_diam_le_two_mul_ghDist p.Rep q.Rep

/-- The diameter is a continuous function of the Gromov–Hausdorff class. -/
@[continuity, fun_prop]
theorem _root_.GromovHausdorff.GHSpace.continuous_diam : Continuous GHSpace.diam :=
  GHSpace.lipschitzWith_diam.continuous

/-- The closed unit interval, considered with its full metric carrier, is at Gromov–Hausdorff
distance one half from a singleton. -/
@[simp] theorem ghDist_unitInterval_unit : ghDist unitInterval Unit = 1 / 2 := by
  rw [ghDist_eq_diam_div_two_of_subsingleton, unitInterval.diam_univ]

end TauCeti
