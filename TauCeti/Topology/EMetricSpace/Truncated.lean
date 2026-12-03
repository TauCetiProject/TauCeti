/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.MetricSpace.Pseudo.Defs

/-!
# The extended distance truncated at `1`

An extended pseudometric `edist` may take the value `∞`, for instance the Riemannian distance
between points of different components of a manifold. Truncating it at `1`, the function
`(x, y) ↦ (min (edist x y) 1).toReal` is a real-valued pseudometric inducing the same topology
(`TauCeti.PseudoEMetricSpace.truncatedPseudoMetricSpace`). Below `1` it agrees with `edist`, so
statements about small distances transfer between the two
(`TauCeti.PseudoEMetricSpace.edist_lt_ofReal_of_truncatedPseudoMetricSpace_dist_lt`).

This lets results stated for pseudometric spaces be applied to extended pseudometric spaces whose
distance is infinite between some points. It is not an instance: its extended distance is the
truncated one, not the original `edist`.
-/

public section

open Metric
open scoped ENNReal

namespace TauCeti.PseudoEMetricSpace

variable (α : Type*) [PseudoEMetricSpace α]

/-- The extended distance of `α` truncated at `1`, `(min (edist x y) 1).toReal`, as a pseudometric
space structure. It induces the topology of `α`, and below `1` it agrees with `edist`. -/
abbrev truncatedPseudoMetricSpace : PseudoMetricSpace α :=
  .ofDistTopology (fun x y ↦ (min (edist x y) 1).toReal)
    (fun x ↦ by simp) (fun x y ↦ by rw [edist_comm])
    (fun x y z ↦ by
      refine ENNReal.toReal_le_add ?_ (by simp) (by simp)
      rcases le_total 1 (edist x y) with hxy | hxy
      · exact (min_le_right _ _).trans (by simp [min_eq_right hxy])
      rcases le_total 1 (edist y z) with hyz | hyz
      · exact (min_le_right _ _).trans (by simp [min_eq_right hyz])
      rw [min_eq_left hxy, min_eq_left hyz]
      exact (min_le_left _ _).trans (edist_triangle _ _ _))
    (fun s ↦ by
      refine (EMetric.isOpen_iff (s := s)).trans (forall₂_congr fun x _ ↦ ?_)
      constructor
      · rintro ⟨ε, hε, hball⟩
        refine ⟨(min ε 1).toReal, ENNReal.toReal_pos (by simp [hε.ne']) (by simp),
          fun y hy ↦ hball (Metric.mem_eball'.2 ?_)⟩
        rw [ENNReal.toReal_lt_toReal (by simp) (by simp)] at hy
        by_contra! hεy
        exact (min_le_min_right 1 hεy).not_gt hy
      · rintro ⟨ε, hε, h⟩
        refine ⟨ENNReal.ofReal (min ε 1), by simp [hε], fun y hy ↦ h y ?_⟩
        rw [Metric.mem_eball'] at hy
        rw [min_eq_left (hy.trans_le (ENNReal.ofReal_le_one.2 (min_le_right _ _))).le]
        exact (ENNReal.toReal_lt_of_lt_ofReal hy).trans_le (min_le_left _ _))

variable {α}

/-- The distance of `truncatedPseudoMetricSpace α` is the extended distance truncated at `1`. -/
theorem truncatedPseudoMetricSpace_dist (x y : α) :
    @dist α (truncatedPseudoMetricSpace α).toDist x y = (min (edist x y) 1).toReal :=
  rfl

/-- Points within distance `ε ≤ 1` for `truncatedPseudoMetricSpace α` are within extended distance
`ε`. -/
theorem edist_lt_ofReal_of_truncatedPseudoMetricSpace_dist_lt {x y : α} {ε : ℝ} (hε : ε ≤ 1)
    (h : @dist α (truncatedPseudoMetricSpace α).toDist x y < ε) :
    edist x y < ENNReal.ofReal ε := by
  rw [truncatedPseudoMetricSpace_dist] at h
  have h1 : edist x y < 1 := by
    by_contra! h1
    rw [min_eq_right h1, ENNReal.toReal_one] at h
    exact h.not_ge hε
  rw [min_eq_left h1.le] at h
  exact (ENNReal.lt_ofReal_iff_toReal_lt (h1.trans ENNReal.one_lt_top).ne).2 h

end TauCeti.PseudoEMetricSpace
