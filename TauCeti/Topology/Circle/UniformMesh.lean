/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Topology.ContinuousMap.Compact
import TauCeti.Topology.Circle.Metric
import TauCeti.Topology.ContinuousMap.Ascoli

/-!
# Uniform sampling of circle maps

The chord from the start of a uniform mesh arc to any point of that arc is at most
the mesh step. For a compact set of continuous maps from the circle into a metric
space, the images of all such chords are uniformly small on sufficiently fine meshes.
-/

public section

open Metric Real Set

/-- The chord from the start of a uniform mesh arc to any point of the arc is at most
one angular step. -/
theorem Circle.dist_exp_mesh_le {n : ℕ} (k : ℤ) {t : ℝ} (ht : t ∈ Icc (k : ℝ) (k + 1)) :
    dist (Circle.exp (t * (2 * π / n))) (Circle.exp (k * (2 * π / n))) ≤ 2 * π / n := by
  apply (TauCeti.lipschitzWith_one_circleExp.dist_le_mul _ _).trans
  have hstep : 0 ≤ 2 * π / (n : ℝ) := by positivity
  have hdist : dist t (k : ℝ) ≤ 1 := by
    simpa only [add_sub_cancel_left] using
      Real.dist_le_of_mem_Icc ht (left_mem_Icc.mpr (by linarith))
  rw [NNReal.coe_one, one_mul, Real.dist_eq, ← sub_mul, abs_mul, abs_of_nonneg hstep,
    ← Real.dist_eq]
  exact mul_le_of_le_one_left hstep hdist

/-- In a compact set of continuous circle maps, a sufficiently fine uniform mesh makes
each value on a mesh arc uniformly close to the value at its starting vertex. -/
theorem IsCompact.exists_fine_circle_mesh {M : Type*} [MetricSpace M]
    {K : Set C(Circle, M)} (hK : IsCompact K) {η : ℝ} (hη : 0 < η) :
    ∃ N : ℕ, 0 < N ∧ ∀ n ≥ N, ∀ f ∈ K, ∀ (k : ℤ) {t : ℝ}, t ∈ Icc (k : ℝ) (k + 1) →
      dist (f (Circle.exp (t * (2 * π / n)))) (f (Circle.exp (k * (2 * π / n)))) < η := by
  have hu : UniformEquicontinuous (fun f : K ↦ (f.val : Circle → M)) :=
    CompactSpace.uniformEquicontinuous_of_equicontinuous hK.equicontinuous
  obtain ⟨δ, hδ, hclose⟩ := Metric.uniformEquicontinuous_iff.1 hu η hη
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * π / δ)
  have hNpos : 0 < N := by exact_mod_cast (by positivity : 0 ≤ 2 * π / δ).trans_lt hN
  refine ⟨N, hNpos, fun n hn f hf k t ht ↦ ?_⟩
  have hnpos := hNpos.trans_le hn
  have hn' : (N : ℝ) ≤ n := by exact_mod_cast hn
  have hmesh : 2 * π / n < δ := by
    apply (div_lt_iff₀ (by positivity : (0 : ℝ) < n)).2
    exact ((div_lt_iff₀ hδ).1 (hN.trans_le hn')).trans_eq (mul_comm _ _)
  exact hclose _ _ ((Circle.dist_exp_mesh_le k ht).trans_lt hmesh) ⟨f, hf⟩
