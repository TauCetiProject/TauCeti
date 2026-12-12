/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.EMetricSpace.Lipschitz
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
# The truncated distance from a point is `1`-Lipschitz

In an extended pseudometric space the distance from a point `a` may be infinite. Truncating it at
a finite height `r` gives a real function `x ↦ (min (edist a x) r).toReal` which is `1`-Lipschitz
(`TauCeti.lipschitzWith_toReal_min_edist`) and, unlike `x ↦ (edist a x).toReal`
(`TauCeti.lipschitzWith_toReal_edist`), monotone in the distance: it takes the value `r` at the
points at infinite distance from `a`. A `1`-Lipschitz real function `f` bounds distances below by
`f y - f x`, so these functions recover `edist a y` as the supremum over `r` of `f y - f a`.
-/

public section

open scoped ENNReal NNReal

namespace TauCeti

/-- Distance from a fixed point, truncated at a finite height `r` and converted to a real number,
is `1`-Lipschitz. -/
theorem lipschitzWith_toReal_min_edist {X : Type*} [PseudoEMetricSpace X] (a : X) (r : ℝ≥0) :
    LipschitzWith 1 (fun x ↦ (min (edist a x) (r : ℝ≥0∞)).toReal) := by
  have hle (x y : X) : ENNReal.ofReal ((min (edist a x) (r : ℝ≥0∞)).toReal -
      (min (edist a y) (r : ℝ≥0∞)).toReal) ≤ edist x y := by
    rw [ENNReal.ofReal_sub _ ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal (min_lt_of_right_lt ENNReal.coe_lt_top).ne,
      ENNReal.ofReal_toReal (min_lt_of_right_lt ENNReal.coe_lt_top).ne, tsub_le_iff_right]
    rcases le_total (edist a y) r with h | h
    · rw [min_eq_left h]
      exact (min_le_left _ _).trans
        ((edist_triangle a y x).trans_eq (by rw [edist_comm y x, add_comm]))
    · rw [min_eq_right h]
      exact (min_le_right _ _).trans le_add_self
  refine LipschitzWith.of_edist_le fun x y ↦ ?_
  rw [edist_dist, Real.dist_eq, abs_eq_max_neg, ENNReal.ofReal_max, neg_sub]
  exact max_le (hle x y) ((hle y x).trans_eq (edist_comm y x))

end TauCeti
