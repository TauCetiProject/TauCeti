/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import Mathlib.Topology.MetricSpace.Isometry
public import Mathlib.Topology.MetricSpace.ProperSpace
public import Mathlib.Topology.Compactness.Compact
public import TauCeti.Topology.MetricSpace.Length.Ray
import Mathlib.Topology.EMetricSpace.Lipschitz
import Mathlib.Topology.Instances.NNReal.Lemmas

/-!
# Compactness of based minimizing rays

Unit-speed rays form a closed subset of a product of compact metric
balls. This pointwise compactness supplies compactness of the unit link.
The real-time extension truncates negative parameters at zero. The source ray range
consists of points reached by these extensions at rescaled nonnegative radii.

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

/-- The based isometric-ray conditions are closed in the pointwise function topology. -/
theorem isClosed_basedMinimizingRays (p : X) :
    IsClosed (basedMinimizingRays p) := by
  have h0 : IsClosed {γ : ℝ≥0 → X | γ 0 = p} :=
    isClosed_eq (continuous_apply 0) continuous_const
  have hdist : IsClosed {γ : ℝ≥0 → X | ∀ s t, dist (γ s) (γ t) = dist s t} := by
    simp only [ofPred_forall]
    exact isClosed_iInter fun s => isClosed_iInter fun t =>
      isClosed_eq ((continuous_apply s).dist (continuous_apply t)) continuous_const
  have heq : basedMinimizingRays p = {γ | γ 0 = p} ∩
      {γ | ∀ s t, dist (γ s) (γ t) = dist s t} := by
    ext γ
    simp only [mem_basedMinimizingRays, isometry_iff_dist_eq, mem_inter_iff, mem_ofPred_eq]
  exact heq ▸ h0.inter hdist

/-- Properness gives compactness of all based minimizing rays in the
pointwise topology, including compactness across all nonnegative times. -/
theorem isCompact_basedMinimizingRays [ProperSpace X] (p : X) :
    IsCompact (basedMinimizingRays p) := by
  have hballs : IsCompact (Set.pi univ (fun t : ℝ≥0 => Metric.closedBall p (t : ℝ))) :=
    isCompact_univ_pi fun t : ℝ≥0 => isCompact_closedBall p (t : ℝ)
  apply hballs.of_isClosed_subset (isClosed_basedMinimizingRays p)
  intro γ hγ t _
  exact Metric.mem_closedBall.2 (dist_apply_of_mem_basedMinimizingRays hγ t).le

instance basedMinimizingRays_compactSpace [ProperSpace X] (p : X) :
    CompactSpace (basedMinimizingRays p) :=
  isCompact_iff_compactSpace.mp (isCompact_basedMinimizingRays p)

/-- Evaluation is jointly continuous in the time and in the ray with the pointwise topology. -/
theorem continuous_basedMinimizingRay_evaluation {p : X} :
    Continuous (fun a : ℝ≥0 × basedMinimizingRays p ↦ a.2.val a.1) := by
  exact continuous_prod_of_continuous_lipschitzWith _ 1
    (fun t ↦ (continuous_apply t).comp continuous_subtypeVal)
    (fun γ ↦ (mem_basedMinimizingRays.mp γ.property).2.lipschitzWith)

variable {p : X}

/-- Extend a nonnegative-time ray to real times by truncating the parameter at zero. -/
def rayExtension (γ : basedMinimizingRays p) (t : ℝ) : X := γ.val t.toNNReal

/-- Evaluate the extended ray at the nonnegative part of its parameter. -/
theorem rayExtension_def (γ : basedMinimizingRays p) (t : ℝ) :
    rayExtension γ t = γ.val t.toNNReal :=
  (rfl)

/-- Rescaled evaluation is jointly continuous in the radius and in the ray. -/
theorem continuous_rescaled_ray_evaluation (L : ℝ) :
    Continuous (fun a : ℝ≥0 × basedMinimizingRays p ↦ rayExtension a.2 (a.1 * L)) := by
  have ht : Continuous (fun a : ℝ≥0 × basedMinimizingRays p ↦
      (((a.1 : ℝ) * L).toNNReal, a.2)) := by fun_prop
  simp only [rayExtension_def]
  exact continuous_basedMinimizingRay_evaluation.comp ht

/-- The real-time extension retains the prescribed base point. -/
@[simp] theorem rayExtension_zero (γ : basedMinimizingRays p) : rayExtension γ 0 = p := by
  simpa only [rayExtension_def, Real.toNNReal_zero] using
    (mem_basedMinimizingRays.mp γ.property).1

/-- On nonnegative times the extended ray retains its unit-speed distance identity. -/
theorem dist_rayExtension (γ : basedMinimizingRays p) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    dist (rayExtension γ s) (rayExtension γ t) = |s - t| := by
  rw [rayExtension_def, rayExtension_def, (mem_basedMinimizingRays.mp γ.property).2.dist_eq,
    NNReal.dist_eq, Real.coe_toNNReal s hs, Real.coe_toNNReal t ht]

/-- At a nonnegative time along a ray, the distance from its basepoint equals the time. -/
theorem dist_rayExtension_base (γ : basedMinimizingRays p) {t : ℝ} (ht : 0 ≤ t) :
    dist p (rayExtension γ t) = t := by
  rw [dist_comm, rayExtension_def, dist_apply_of_mem_basedMinimizingRays γ.property,
    Real.coe_toNNReal t ht]

/-- At radius `r` on a ray rescaled by `L`, the distance from the basepoint divided by `L`
equals `r`. -/
theorem dist_rayExtension_base_mul_div (γ : basedMinimizingRays p)
    (r : ℝ≥0) {L : ℝ} (hL : 0 < L) :
    dist p (rayExtension γ (r * L)) / L = r := by
  rw [dist_rayExtension_base γ (mul_nonneg r.coe_nonneg hL.le), mul_div_cancel_right₀ _ hL.ne']

/-- The normalized distance from the basepoint to a point on a rescaled ray is its radius. -/
theorem dist_rayExtension_zero_mul_div (γ η : basedMinimizingRays p)
    (s : ℝ≥0) {L : ℝ} (hL : 0 < L) :
    dist (rayExtension γ ((0 : ℝ≥0) * L)) (rayExtension η (s * L)) / L = s := by
  rw [NNReal.coe_zero, zero_mul, rayExtension_zero, dist_rayExtension_base_mul_div η s hL]

/-- The normalized distance from a point on a rescaled ray to the basepoint is its radius. -/
theorem dist_rayExtension_mul_zero_div (γ η : basedMinimizingRays p)
    (r : ℝ≥0) {L : ℝ} (hL : 0 < L) :
    dist (rayExtension γ (r * L)) (rayExtension η ((0 : ℝ≥0) * L)) / L = r := by
  rw [dist_comm]
  exact dist_rayExtension_zero_mul_div η γ r hL

/-- Source points reached at nonnegative radii on based rays at scale `L`. -/
def asymptoticConeSourceRayRange (p : X) (L : ℝ) : Set X :=
  range (fun a : ℝ≥0 × basedMinimizingRays p ↦ rayExtension a.2 (a.1 * L))

/-- A source point lies in the ray range exactly when a radius and a based ray represent it. -/
@[simp]
theorem mem_asymptoticConeSourceRayRange_iff {p : X} {L : ℝ} {x : X} :
    x ∈ asymptoticConeSourceRayRange p L ↔
      ∃ a : ℝ≥0 × basedMinimizingRays p, rayExtension a.2 (a.1 * L) = x :=
  Iff.rfl

/-- Evaluating a based ray at a rescaled nonnegative radius gives a source ray point. -/
theorem rayExtension_mem_asymptoticConeSourceRayRange {p : X} (γ : basedMinimizingRays p)
    (L : ℝ) (s : ℝ≥0) :
    rayExtension γ (s * L) ∈ asymptoticConeSourceRayRange p L :=
  mem_asymptoticConeSourceRayRange_iff.mpr ⟨(s, γ), rfl⟩

end TauCeti
