/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.MetricSpace.Hyperbolic.Boundary.Real
public import TauCeti.Topology.MetricSpace.VisualBoundary.GromovBoundary

/-!
# The visual boundary of the real line

The geodesic rays `t ↦ t` and `t ↦ -t` of the real line are not asymptotic, and every geodesic ray
is asymptotic to one of them: the visual boundary of the real line has exactly two points. These two
rays also show that asymptoty must be defined with the extended Hausdorff distance, since the
real-valued Hausdorff distance of their images is `0`.
-/

public section

open Set
open scoped NNReal

namespace Metric

/-- The two opposite rays `t ↦ t` and `t ↦ -t` of the real line are not asymptotic. -/
theorem not_asymptoticRays_coe_neg_coe :
    ¬ AsymptoticRays (fun t : ℝ≥0 ↦ (t : ℝ)) fun t ↦ -(t : ℝ) := fun h ↦ by
  obtain ⟨C, hC⟩ := coarselyClose_iff.1 ((asymptoticRays_iff_coarselyClose NNReal.isometry_coe
    ((isometry_neg (G := ℝ)).comp NNReal.isometry_coe)).1 h)
  have h₁ := closeWith_iff.1 hC (C.toNNReal + 1)
  rw [Real.dist_eq, Function.comp_apply, sub_neg_eq_add] at h₁
  push_cast at h₁
  linarith [(le_abs_self _).trans h₁, Real.le_coe_toNNReal C, C.toNNReal.coe_nonneg]

/-- The images of the opposite rays `t ↦ t` and `t ↦ -t` of the real line have real-valued Hausdorff
distance `0`, although the rays are not asymptotic. -/
theorem hausdorffDist_range_coe_range_neg_coe :
    hausdorffDist (range fun t : ℝ≥0 ↦ (t : ℝ)) (range fun t : ℝ≥0 ↦ -(t : ℝ)) = 0 := by
  rw [hausdorffDist, not_not.1 (mt asymptoticRays_def.2 not_asymptoticRays_coe_neg_coe),
    ENNReal.toReal_top]

/-- The visual boundary of the real line has exactly two points. -/
theorem natCard_visualBoundary_real : Nat.card (VisualBoundary ℝ) = 2 := by
  have hfin : Finite (GromovBoundary ℝ) :=
    Nat.finite_of_card_ne_zero (natCard_gromovBoundary_real ▸ two_ne_zero)
  have hinj := VisualBoundary.toGromovBoundary_injective isHyperbolicWith_real.isGromovHyperbolic
  have hfin' : Finite (VisualBoundary ℝ) := .of_injective _ hinj
  have : Nontrivial (VisualBoundary ℝ) :=
    ⟨.mk _ NNReal.isometry_coe, .mk _ ((isometry_neg (G := ℝ)).comp NNReal.isometry_coe),
      fun h ↦ not_asymptoticRays_coe_neg_coe (VisualBoundary.mk_eq_mk_iff.1 h)⟩
  exact le_antisymm (natCard_gromovBoundary_real ▸ Nat.card_le_card_of_injective _ hinj)
    Finite.one_lt_card

end Metric
