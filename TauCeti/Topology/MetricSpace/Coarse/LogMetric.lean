/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.MetricSpace.Coarse.QuasiIsometry
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import TauCeti.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith

/-!
# Logarithmic compression of distances

Replacing a distance `d` by `log (1 + d)` preserves coarse geometry. The identity between
these two metrics is a quasi-isometric embedding exactly when the original space is bounded.
-/

public section

noncomputable section

namespace Metric

/-- A copy of a space with distances compressed logarithmically. -/
@[ext] structure LogMetric (X : Type*) where
  /-- The original point. -/
  val : X

namespace LogMetric

variable {X : Type*}

instance [PseudoMetricSpace X] : PseudoMetricSpace (LogMetric X) where
  dist x y := Real.log (1 + dist x.val y.val)
  dist_self x := by simp
  dist_comm x y := by rw [dist_comm]
  dist_triangle x y z := by
    rw [← Real.log_mul (by positivity) (by positivity)]
    apply Real.log_le_log (by positivity)
    nlinarith [dist_triangle x.val y.val z.val,
      mul_nonneg (dist_nonneg (x := x.val) (y := y.val)) (dist_nonneg (x := y.val) (y := z.val))]

/-- Distance between arbitrary points in the compressed space. -/
theorem dist_def [PseudoMetricSpace X] (x y : LogMetric X) :
    dist x y = Real.log (1 + dist x.val y.val) := (rfl)

/-- Recover the original distance from the compressed distance. -/
@[simp] theorem dist_val [PseudoMetricSpace X] (x y : LogMetric X) :
    dist x.val y.val = Real.exp (dist x y) - 1 := by
  rw [dist_def, Real.exp_log (by positivity), add_comm, add_sub_cancel_right]

instance [MetricSpace X] : MetricSpace (LogMetric X) where
  eq_of_dist_eq_zero {x y} h := by
    apply LogMetric.ext
    rw [← dist_eq_zero, dist_val, h, Real.exp_zero, sub_self]

variable [PseudoMetricSpace X]

/-- The distance after logarithmic compression. -/
@[simp] theorem dist_mk (x y : X) : dist (mk x) (mk y) = Real.log (1 + dist x y) := (rfl)

private theorem coarseEquivalences :
    IsCoarseEquivalence (mk : X → LogMetric X) ∧ IsCoarseEquivalence (val : LogMetric X → X) := by
  have hm : Bornologous (mk : X → LogMetric X) := by
    rw [bornologous_iff]
    intro R
    refine ⟨Real.log (1 + R), fun x y h ↦ ?_⟩
    rw [dist_mk]
    exact Real.log_le_log (by positivity) (by gcongr)
  have hv : Bornologous (val : LogMetric X → X) := by
    rw [bornologous_iff]
    intro S
    refine ⟨Real.exp S - 1, fun x y h ↦ ?_⟩
    rw [dist_val]
    gcongr
  have hvm : (val ∘ mk : X → X) = id := rfl
  have hmv : (mk ∘ val : LogMetric X → LogMetric X) = id := rfl
  have cvm : CoarselyClose (val ∘ mk : X → X) id := by
    rw [hvm]
    exact coarselyClose_equivalence.refl id
  have cmv : CoarselyClose (mk ∘ val : LogMetric X → LogMetric X) id := by
    rw [hmv]
    exact coarselyClose_equivalence.refl id
  exact ⟨isCoarseEquivalence_def.mpr ⟨hm, val, hv, cvm, cmv⟩,
    isCoarseEquivalence_def.mpr ⟨hv, mk, hm, cmv, cvm⟩⟩

/-- Logarithmic compression is a coarse equivalence. -/
theorem isCoarseEquivalence_mk : IsCoarseEquivalence (mk : X → LogMetric X) :=
  coarseEquivalences.1

/-- Projection to the original metric is a coarse equivalence. -/
theorem isCoarseEquivalence_val : IsCoarseEquivalence (val : LogMetric X → X) :=
  coarseEquivalences.2

/-- An affine lower bound survives logarithmic compression precisely on bounded spaces. -/
theorem exists_quasiIsometricEmbeddingWith_mk_iff :
    (∃ L C, QuasiIsometricEmbeddingWith L C (mk : X → LogMetric X)) ↔ BoundedSpace X := by
  rw [boundedSpace_iff]
  constructor
  · rintro ⟨L, C, h⟩
    have hL : 0 < L := zero_lt_one.trans_le h.one_le
    refine ⟨1 + 2 * L * (C + Real.log (2 * L)), fun x y ↦ ?_⟩
    have hd := h.dist_le_mul x y
    rw [dist_mk] at hd
    have hl := Real.log_sub_log_le_sub_div (by positivity : 0 < 2 * L)
      (by positivity : 0 < 1 + dist x y)
    rw [le_div_iff₀ (by positivity)] at hl
    linarith
  · rintro ⟨B, hB⟩
    refine ⟨1, max B 0, ⟨⟨le_rfl, le_max_right _ _, fun x y ↦ ?_⟩, fun x y ↦ ?_⟩⟩
    · rw [dist_mk, one_mul]
      exact (Real.log_one_add_le_self (by linarith [dist_nonneg (x := x) (y := y)])).trans
        (le_add_of_nonneg_right (le_max_right _ _))
    · rw [inv_one, one_mul]
      exact (sub_nonpos.mpr ((hB x y).trans (le_max_left _ _))).trans dist_nonneg

/-- On the integer line, no quasi-isometry constants work for logarithmic compression. -/
theorem not_quasiIsometricEmbeddingWith_mk_int (L C : ℝ) :
    ¬ QuasiIsometricEmbeddingWith L C (mk : ℤ → LogMetric ℤ) := by
  intro h
  obtain ⟨B, hB⟩ := boundedSpace_iff.mp (exists_quasiIsometricEmbeddingWith_mk_iff.mp ⟨L, C, h⟩)
  obtain ⟨n, hn⟩ := exists_int_gt B
  specialize hB n 0
  rw [Int.dist_eq, Int.cast_zero, sub_zero] at hB
  exact hn.not_ge ((le_abs_self _).trans hB)

end LogMetric

end Metric
