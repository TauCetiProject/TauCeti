/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import Mathlib.Topology.MetricSpace.Isometry
public import Mathlib.Topology.MetricSpace.ProperSpace
public import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.EMetricSpace.Lipschitz

/-!
# Compactness of based minimizing rays

Unit-speed rays form a closed subset of a product of compact metric
balls. This pointwise compactness supplies compactness of the unit link.

Reference: Kleiner--Lott, Theorem 41.2, Case 2, p. 2677, and Appendix G,
p. 2852 (corrected 2013).

* [LeanEval submissions](https://github.com/frenzymath/lean-eval-submissions)
* [Poincare conjecture formalization](https://github.com/frenzymath/PoincareConjecture)
-/

public section

noncomputable section

open Set Filter
open scoped Topology NNReal

namespace TauCeti

variable {X : Type*} [MetricSpace X]

/-- Unit-speed minimizing rays based at a prescribed point, parametrized by
nonnegative real distance. -/
def basedMinimizingRays (p : X) : Set (ℝ≥0 → X) :=
  {γ | γ 0 = p ∧ Isometry γ}

/-- A based ray starts at the base point and is an isometry. -/
@[simp] theorem mem_basedMinimizingRays {p : X} {γ : ℝ≥0 → X} :
    γ ∈ basedMinimizingRays p ↔ γ 0 = p ∧ Isometry γ :=
  Iff.rfl

/-- The based isometric-ray conditions are closed in the pointwise function topology. -/
theorem isClosed_basedMinimizingRays (p : X) :
    IsClosed (basedMinimizingRays p) := by
  have h0 : IsClosed {γ : ℝ≥0 → X | γ 0 = p} :=
    isClosed_eq (continuous_apply 0) continuous_const
  have hdist : IsClosed {γ : ℝ≥0 → X | ∀ s t, dist (γ s) (γ t) = dist s t} := by
    simp only [ofPred_forall]
    exact isClosed_iInter fun s => isClosed_iInter fun t =>
      isClosed_eq ((continuous_apply s).dist (continuous_apply t)) continuous_const
  simpa only [basedMinimizingRays, isometry_iff_dist_eq, ofPred_and] using h0.inter hdist

/-- Properness gives compactness of all based minimizing rays in the
pointwise topology, including compactness across all nonnegative times. -/
theorem isCompact_basedMinimizingRays [ProperSpace X] (p : X) :
    IsCompact (basedMinimizingRays p) := by
  have hballs : IsCompact (Set.pi univ (fun t : ℝ≥0 => Metric.closedBall p (t : ℝ))) :=
    isCompact_univ_pi fun t : ℝ≥0 => isCompact_closedBall p (t : ℝ)
  apply hballs.of_isClosed_subset (isClosed_basedMinimizingRays p)
  intro γ hγ t _
  rw [Metric.mem_closedBall, ← hγ.1, hγ.2.dist_eq]
  simp

instance basedMinimizingRays_compactSpace [ProperSpace X] (p : X) :
    CompactSpace (basedMinimizingRays p) :=
  isCompact_iff_compactSpace.mp (isCompact_basedMinimizingRays p)

/-- Evaluation is jointly continuous in the time and in the ray with the pointwise topology. -/
theorem continuous_basedMinimizingRay_evaluation {p : X} :
    Continuous (fun a : ℝ≥0 × basedMinimizingRays p ↦ a.2.val a.1) := by
  exact continuous_prod_of_continuous_lipschitzWith _ 1
    (fun t ↦ (continuous_apply t).comp continuous_subtypeVal)
    (fun γ ↦ (mem_basedMinimizingRays.mp γ.property).2.lipschitzWith)

end TauCeti
