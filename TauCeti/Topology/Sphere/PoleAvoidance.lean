/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Euclidean.Volume.Sphere
public import Mathlib.Topology.MetricSpace.HausdorffDimension
import TauCeti.Geometry.Euclidean.Volume.Measure

/-!
# Sphere points avoiding a set of zero Hausdorff measure

A set of zero `n`-dimensional Hausdorff measure cannot contain the unit sphere
in a real inner product space of dimension `n + 1`. If the set is closed, one sphere
point has positive distance from every point of the set. Sets of smaller Hausdorff
dimension satisfy the measure-zero hypothesis.

The missing point supplies the pole used by the stereographic charts in
`TauCeti/Topology/Sphere/Stereographic.lean`.
-/

public section

open Set Metric Module MeasureTheory Measure
open scoped ENNReal NNReal MeasureTheory

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

section MeasureZero

variable [MeasurableSpace E] [BorelSpace E]

/-- A set of zero Hausdorff measure misses a point of the unit sphere of the
corresponding dimension. The set need not be closed. -/
theorem exists_mem_sphere_notMem_of_hausdorffMeasure_eq_zero {n : ℕ}
    (s : Set E) (hE : finrank ℝ E = n + 1) (hs0 : μH[n] s = 0) :
    ∃ p ∈ sphere (0 : E) 1, p ∉ s := by
  let : FiniteDimensional ℝ E := Module.finite_of_finrank_pos (by omega)
  apply not_subset.mp
  intro hsub
  have hnull : μH[n] (sphere (0 : E) 1) = 0 := measure_mono_null hsub hs0
  have hbad : ENNReal.ofReal (roundSphereVolume n) = 0 := by
    rw [← euclideanHausdorffMeasure_sphere_eq_ofReal_roundSphereVolume
        (E := E) (n := n) hE]
    exact euclideanHausdorffMeasure_eq_zero_iff.mpr hnull
  exact (ENNReal.ofReal_pos.mpr (roundSphereVolume_pos n)).ne' hbad

/-- A closed set of zero Hausdorff measure admits a unit sphere point at a
uniformly positive distance from every point of the set. -/
theorem exists_mem_sphere_exists_pos_forall_le_dist_of_isClosed_of_hausdorffMeasure_eq_zero
    {n : ℕ} (s : Set E) (hs : IsClosed s) (hE : finrank ℝ E = n + 1)
    (hs0 : μH[n] s = 0) :
    ∃ p ∈ sphere (0 : E) 1, ∃ ε > 0, ∀ y ∈ s, ε ≤ dist p y := by
  obtain ⟨p, hp, hps⟩ := exists_mem_sphere_notMem_of_hausdorffMeasure_eq_zero s hE hs0
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hs.isOpen_compl p hps
  refine ⟨p, hp, ε, hε, fun y hy => ?_⟩
  exact not_lt.mp fun h => hball
    (Metric.mem_ball.mpr (by simpa only [dist_comm] using h)) hy

omit [InnerProductSpace ℝ E] in
private theorem hausdorffMeasure_eq_zero_of_dimH_lt {n : ℕ}
    (s : Set E) (hdim : dimH s < n) : μH[n] s = 0 := by
  have h := hausdorffMeasure_of_dimH_lt (s := s) (d := (n : ℝ≥0))
    (by simpa using hdim)
  rw [NNReal.coe_natCast] at h
  exact h

end MeasureZero

/-- A set of Hausdorff dimension less than `n`, in a space of dimension `n + 1`,
misses a point of the unit sphere. -/
theorem exists_mem_sphere_notMem_of_dimH_lt {n : ℕ}
    (s : Set E) (hE : finrank ℝ E = n + 1)
    (hdim : dimH s < n) :
    ∃ p ∈ sphere (0 : E) 1, p ∉ s := by
  borelize E
  exact exists_mem_sphere_notMem_of_hausdorffMeasure_eq_zero s hE
    (hausdorffMeasure_eq_zero_of_dimH_lt s hdim)

/-- A closed set of Hausdorff dimension less than `n`, in a space of dimension `n + 1`,
admits a unit sphere point at a uniformly positive distance from every point of the set. -/
theorem exists_mem_sphere_exists_pos_forall_le_dist_of_isClosed_of_dimH_lt {n : ℕ}
    (s : Set E) (hs : IsClosed s) (hE : finrank ℝ E = n + 1)
    (hdim : dimH s < n) :
    ∃ p ∈ sphere (0 : E) 1, ∃ ε > 0, ∀ y ∈ s, ε ≤ dist p y := by
  borelize E
  exact exists_mem_sphere_exists_pos_forall_le_dist_of_isClosed_of_hausdorffMeasure_eq_zero s hs hE
    (hausdorffMeasure_eq_zero_of_dimH_lt s hdim)

end TauCeti
