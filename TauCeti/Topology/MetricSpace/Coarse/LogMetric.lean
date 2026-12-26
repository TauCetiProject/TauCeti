/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.MetricSpace.Coarse.QuasiIsometry
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith

/-!
# Logarithmic compression of distances

Replacing a distance `d` by `log (1 + d)` preserves coarse geometry. The identity between
these two metrics is a quasi-isometric embedding exactly when the original space is bounded.
-/

@[expose] public section

noncomputable section

namespace Metric

/-- A copy of a space with distances compressed logarithmically. -/
structure LogMetric (X : Type*) where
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

instance [MetricSpace X] : MetricSpace (LogMetric X) where
  eq_of_dist_eq_zero {x y} h := by
    have e := Real.eq_one_of_pos_of_log_eq_zero (by positivity : 0 < 1 + dist x.val y.val) h
    exact congrArg mk (dist_eq_zero.mp (by linarith : dist x.val y.val = 0))

variable [PseudoMetricSpace X]

/-- The distance after logarithmic compression. -/
@[simp] theorem dist_mk (x y : X) : dist (mk x) (mk y) = Real.log (1 + dist x y) := rfl

/-- Logarithmic compression is a coarse equivalence with inverse the original projection. -/
theorem isCoarseEquivalence_mk : IsCoarseEquivalence (mk : X → LogMetric X) := by
  simp only [isCoarseEquivalence_def, bornologous_iff]
  refine ⟨fun R ↦ ⟨Real.log (1 + R), fun x y h ↦
    Real.log_le_log (by positivity) (by gcongr)⟩, val, ?_, coarselyClose_equivalence.refl id,
    coarselyClose_equivalence.refl id⟩
  intro S
  refine ⟨Real.exp S - 1, fun x y h ↦ ?_⟩
  have := (Real.log_le_iff_le_exp (by positivity : 0 < 1 + dist x.val y.val)).mp h
  linarith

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
    have hl := Real.log_le_sub_one_of_pos (by positivity : 0 < (1 + dist x y) / (2 * L))
    rw [Real.log_div (by positivity) (by positivity), le_sub_iff_add_le,
      le_div_iff₀ (by positivity)] at hl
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
