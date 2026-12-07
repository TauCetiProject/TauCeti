/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Euclidean.Volume.Sphere
public import Mathlib.Topology.MetricSpace.HausdorffDimension

/-!
# A common pole for closed sets of smaller Hausdorff dimension

A closed set of Hausdorff dimension less than `d` cannot cover the unit sphere
of a real inner product space of dimension greater than `d`. One sphere point therefore
has positive distance from the complete set.

This is a producer of the missing-point input used by stereographic charts.
It does not assert PLness of stereographic projection or classify isotopies.
For `d = 0` the strict dimension hypothesis is impossible, including for the
empty set. The nonvacuous applications have `d ≥ 1`.
-/

public section

open Set Metric Module MeasureTheory Measure
open scoped ENNReal NNReal MeasureTheory

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A closed set of Hausdorff dimension smaller than the unit sphere admits
one pole with a positive uniform clearance. The ambient rank bound also excludes
the empty unit sphere of a zero-dimensional space. -/
theorem exists_sphere_pole_clearance_of_isClosed_dimH_lt {d : ℕ}
    (s : Set E) (hs : IsClosed s)
    (hdim : dimH s < ((d : ℝ≥0) : ℝ≥0∞))
    (hE : d < finrank ℝ E) :
    ∃ p ∈ sphere (0 : E) 1, ∃ ε > 0, ∀ y ∈ s, ε ≤ dist p y := by
  let : FiniteDimensional ℝ E :=
    Module.finite_of_finrank_pos ((Nat.zero_le d).trans_lt hE)
  borelize E
  let n := finrank ℝ E - 1
  have hRank : finrank ℝ E = n + 1 :=
    (Nat.sub_add_cancel (Nat.succ_le_of_lt ((Nat.zero_le d).trans_lt hE))).symm
  have hdn : d ≤ n := Nat.lt_succ_iff.mp (hE.trans_eq hRank)
  have hdimn : dimH s < ((n : ℝ≥0) : ℝ≥0∞) :=
    hdim.trans_le (ENNReal.coe_le_coe.mpr (Nat.cast_le.mpr hdn))
  have hzero : μH[n] s = 0 := hausdorffMeasure_of_dimH_lt (s := s) (d := (n : ℝ≥0)) hdimn
  have hnotsub : ¬ sphere (0 : E) 1 ⊆ s := by
    intro hsub
    have hnull : μH[n] (sphere (0 : E) 1) = 0 :=
      le_antisymm ((measure_mono hsub).trans_eq hzero) bot_le
    have hbad : ENNReal.ofReal (roundSphereVolume n) = 0 := by
      rw [← euclideanHausdorffMeasure_sphere_eq_ofReal_roundSphereVolume
          (E := E) (n := n) hRank,
        euclideanHausdorffMeasure_def]
      simp only [smul_apply, hnull, smul_zero]
    exact (ENNReal.ofReal_pos.mpr (roundSphereVolume_pos n)).ne' hbad
  obtain ⟨p, hp, hpimage⟩ := not_subset.mp hnotsub
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hs.isOpen_compl p hpimage
  refine ⟨p, hp, ε, hε, fun y hy => ?_⟩
  exact not_lt.mp fun h => hball
    (Metric.mem_ball.mpr (by simpa only [dist_comm] using h)) hy

end TauCeti
