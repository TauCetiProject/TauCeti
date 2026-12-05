/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Topology.MetricSpace.AsymptoticCone.Rays
public import TauCeti.Topology.MetricSpace.AsymptoticCone.Comparison

/-!
# The asymptotic distance between minimizing rays

The rescaled ray distances converge under corresponding-side
comparison. Their limit is a pseudometric, bounded by distance at unit time.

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

variable {X : Type*} [MetricSpace X] {p : X}

/-- Extend a nonnegative-time ray to real times by truncating the parameter at zero. -/
def rayExtension (γ : basedMinimizingRays p) (t : ℝ) : X := γ.val t.toNNReal

/-- Evaluate the extended ray at the nonnegative part of its parameter. -/
theorem rayExtension_def (γ : basedMinimizingRays p) (t : ℝ) :
    rayExtension γ t = γ.val t.toNNReal :=
  (rfl)

/-- Rescaled evaluation is jointly continuous in the radius and in the ray. -/
theorem continuous_rescaled_ray_evaluation (L : ℝ) :
    Continuous (fun a : ℝ≥0 × basedMinimizingRays p => rayExtension a.2 (a.1 * L)) := by
  have ht : Continuous (fun a : ℝ≥0 × basedMinimizingRays p =>
      (((a.1 : ℝ) * L).toNNReal, a.2)) := by fun_prop
  simp only [rayExtension_def]
  exact continuous_basedMinimizingRay_evaluation.comp ht

/-- The real-time extension retains the prescribed base point. -/
@[simp] theorem rayExtension_zero (γ : basedMinimizingRays p) : rayExtension γ 0 = p := by
  simpa only [rayExtension, Real.toNNReal_zero] using
    (mem_basedMinimizingRays.mp γ.property).1

/-- On nonnegative times the extended ray retains its unit-speed distance identity. -/
theorem rayExtension_dist (γ : basedMinimizingRays p)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    dist (rayExtension γ s) (rayExtension γ t) = |s - t| := by
  rw [rayExtension, rayExtension, (mem_basedMinimizingRays.mp γ.property).2.dist_eq,
    NNReal.dist_eq, Real.coe_toNNReal s hs, Real.coe_toNNReal t ht]

/-- The distance between points at radii `s ≤ a` and `t ≤ b` on two based rays
is at least the corresponding distance in the Euclidean triangle with endpoint
radii `a, b`. This is the corresponding-side Toponogov inequality for
nonnegative curvature restricted to based rays. -/
def RayComparison (p : X) : Prop :=
  ∀ γ η : basedMinimizingRays p, ∀ a b : ℝ, 0 < a → 0 < b →
    ∀ s ∈ Icc (0 : ℝ) a, ∀ t ∈ Icc (0 : ℝ) b,
      s ^ 2 + t ^ 2 - 2 * s * t *
        segmentComparisonCosine (rayExtension γ) (rayExtension η) a b ≤
          dist (rayExtension γ s) (rayExtension η t) ^ 2

/-- A ray comparison is the corresponding-side squared-distance inequality on based rays. -/
theorem rayComparison_iff :
    RayComparison p ↔
      ∀ γ η : basedMinimizingRays p, ∀ a b : ℝ, 0 < a → 0 < b →
        ∀ s ∈ Icc (0 : ℝ) a, ∀ t ∈ Icc (0 : ℝ) b,
          s ^ 2 + t ^ 2 - 2 * s * t *
            segmentComparisonCosine (rayExtension γ) (rayExtension η) a b ≤
              dist (rayExtension γ s) (rayExtension η t) ^ 2 :=
  Iff.rfl

/-- At a nonnegative time along a ray, the distance from its basepoint equals the time. -/
theorem dist_rayExtension_base (γ : basedMinimizingRays p) {t : ℝ} (ht : 0 ≤ t) :
    dist p (rayExtension γ t) = t := by
  simpa only [rayExtension_zero, zero_sub, abs_neg, abs_of_nonneg ht] using
    rayExtension_dist γ (le_refl 0) ht

/-- Two based minimizing rays under comparison have one limiting cosine at all positive radii. -/
theorem exists_homogeneous_basedRay_distance_limit (hcomparison : RayComparison p)
    (γ η : basedMinimizingRays p) :
    ∃ q ∈ Icc (-1 : ℝ) 1, ∀ r s : ℝ, 0 < r → 0 < s →
      Tendsto (fun L : ℝ ↦ segmentComparisonCosine (rayExtension γ) (rayExtension η)
        (r * L) (s * L)) atTop (𝓝 q) ∧
      Tendsto (fun L : ℝ ↦ dist (rayExtension γ (r * L)) (rayExtension η (s * L)) / L)
        atTop (𝓝 (Real.sqrt (r ^ 2 + s ^ 2 - 2 * r * s * q))) :=
  exists_homogeneous_ray_distance_limit (rayExtension γ) (rayExtension η)
    ((rayExtension_zero γ).trans (rayExtension_zero η).symm)
    (fun s hs ↦ by rw [rayExtension_zero, dist_comm, dist_rayExtension_base γ hs])
    (fun s hs ↦ by rw [rayExtension_zero, dist_comm, dist_rayExtension_base η hs])
    ((rayComparison_iff.mp hcomparison) γ η)

/-- The normalized distance from the basepoint to a point on a rescaled ray is its radius. -/
theorem dist_rayExtension_zero_mul_div (γ η : basedMinimizingRays p)
    (s : ℝ≥0) {L : ℝ} (hL : 0 < L) :
    dist (rayExtension γ ((0 : ℝ≥0) * L)) (rayExtension η (s * L)) / L = s := by
  rw [NNReal.coe_zero, zero_mul, rayExtension_zero,
    dist_rayExtension_base η (mul_nonneg s.coe_nonneg hL.le), mul_div_cancel_right₀ _ hL.ne']

/-- The normalized distance from a point on a rescaled ray to the basepoint is its radius. -/
theorem dist_rayExtension_mul_zero_div (γ η : basedMinimizingRays p)
    (r : ℝ≥0) {L : ℝ} (hL : 0 < L) :
    dist (rayExtension γ (r * L)) (rayExtension η ((0 : ℝ≥0) * L)) / L = r := by
  rw [dist_comm]
  exact dist_rayExtension_zero_mul_div η γ r hL

/-- The `limUnder` of normalized unit-radius ray distances. Under `RayComparison`,
`tendsto_asymptoticRayDistance` shows that the rescaled distances converge to it. -/
def asymptoticRayDistance (γ η : basedMinimizingRays p) : ℝ :=
  limUnder atTop (fun L : ℝ => dist (rayExtension γ L) (rayExtension η L) / L)

/-- Corresponding-side comparison gives convergence to the defined asymptotic ray distance. -/
theorem tendsto_asymptoticRayDistance (hcomparison : RayComparison p)
    (γ η : basedMinimizingRays p) :
    Tendsto (fun L : ℝ => dist (rayExtension γ L) (rayExtension η L) / L)
      atTop (𝓝 (asymptoticRayDistance γ η)) := by
  obtain ⟨q, _, hq⟩ := exists_homogeneous_basedRay_distance_limit hcomparison γ η
  have h := (hq 1 1 zero_lt_one zero_lt_one).2
  simp only [one_mul] at h
  exact tendsto_nhds_limUnder ⟨_, h⟩

/-- A ray has zero asymptotic distance from itself. -/
@[simp] theorem asymptoticRayDistance_self (hcomparison : RayComparison p)
    (γ : basedMinimizingRays p) : asymptoticRayDistance γ γ = 0 := by
  apply tendsto_nhds_unique (tendsto_asymptoticRayDistance hcomparison γ γ)
  simpa only [dist_self, zero_div] using
    (tendsto_const_nhds : Tendsto (fun _ : ℝ => (0 : ℝ)) atTop (𝓝 0))

/-- The asymptotic distance is symmetric in its two ray representatives. -/
theorem asymptoticRayDistance_comm (γ η : basedMinimizingRays p) :
    asymptoticRayDistance γ η = asymptoticRayDistance η γ := by
  unfold asymptoticRayDistance
  congr 1
  funext L
  rw [dist_comm]

/-- Source triangle inequalities pass to asymptotic ray distances. -/
theorem asymptoticRayDistance_triangle (hcomparison : RayComparison p)
    (γ η ζ : basedMinimizingRays p) :
    asymptoticRayDistance γ ζ ≤ asymptoticRayDistance γ η + asymptoticRayDistance η ζ := by
  apply le_of_tendsto_of_tendsto
    (tendsto_asymptoticRayDistance hcomparison γ ζ)
    ((tendsto_asymptoticRayDistance hcomparison γ η).add
      (tendsto_asymptoticRayDistance hcomparison η ζ))
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
  rw [← add_div]
  exact div_le_div_of_nonneg_right (dist_triangle _ _ _) hL.le

/-- The normalized distance between two ray evaluations at scaled radii is
antitone in the positive scale. -/
theorem antitoneOn_rescaled_ray_distance (hcomparison : RayComparison p)
    (γ η : basedMinimizingRays p) (r s : ℝ≥0) :
    AntitoneOn (fun L : ℝ => dist (rayExtension γ (r * L)) (rayExtension η (s * L)) / L)
      (Ioi 0) := by
  intro a ha b hb hab
  dsimp only
  rw [mem_Ioi] at ha hb
  by_cases hr : r = 0
  · subst r
    simp only [dist_rayExtension_zero_mul_div γ η s ha,
      dist_rayExtension_zero_mul_div γ η s hb, le_refl]
  by_cases hs : s = 0
  · subst s
    simp only [dist_rayExtension_mul_zero_div γ η r ha,
      dist_rayExtension_mul_zero_div γ η r hb, le_refl]
  have hrpos : 0 < (r : ℝ) := by exact_mod_cast (pos_iff_ne_zero.mpr hr)
  have hspos : 0 < (s : ℝ) := by exact_mod_cast (pos_iff_ne_zero.mpr hs)
  have h := rayComparison_iff.mp hcomparison γ η (r * b) (s * b)
    (mul_pos hrpos hb) (mul_pos hspos hb)
    (r * a) ⟨mul_nonneg r.coe_nonneg ha.le, mul_le_mul_of_nonneg_left hab r.coe_nonneg⟩
    (s * a) ⟨mul_nonneg s.coe_nonneg ha.le, mul_le_mul_of_nonneg_left hab s.coe_nonneg⟩
  have heq : ((r : ℝ) * a) ^ 2 + ((s : ℝ) * a) ^ 2 - 2 * (r * a) * (s * a) *
      segmentComparisonCosine (rayExtension γ) (rayExtension η) (r * b) (s * b) =
      (a * (dist (rayExtension γ (r * b)) (rayExtension η (s * b)) / b)) ^ 2 := by
    have hscale (x : ℝ) : (a / b) * (x * b) = x * a := by
      field_simp
    simpa only [hscale, div_mul_eq_mul_div, mul_div_assoc] using
      sq_add_sq_sub_segmentComparisonCosine_mul (rayExtension γ) (rayExtension η)
        (mul_pos hrpos hb).ne' (mul_pos hspos hb).ne' (a / b)
  rw [heq] at h
  apply (le_div_iff₀ ha).mpr
  have hnonneg := mul_nonneg ha.le
    (div_nonneg (dist_nonneg (x := rayExtension γ (r * b))
      (y := rayExtension η (s * b))) hb.le)
  nlinarith [hnonneg,
    dist_nonneg (x := rayExtension γ (r * a)) (y := rayExtension η (s * a))]

/-- Comparison bounds asymptotic ray distance by source distance at unit time. -/
theorem asymptoticRayDistance_le_dist_one (hcomparison : RayComparison p)
    (γ η : basedMinimizingRays p) :
    asymptoticRayDistance γ η ≤ dist (γ.val 1) (η.val 1) := by
  apply le_of_tendsto (tendsto_asymptoticRayDistance hcomparison γ η)
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with L hL
  simpa only [NNReal.coe_one, one_mul, div_one, rayExtension_def, Real.toNNReal_one] using
    antitoneOn_rescaled_ray_distance hcomparison γ η 1 1 zero_lt_one
      (zero_lt_one.trans_le hL) hL

/-- The limit of the rescaled source distances is a pseudometric on rays. -/
@[expose, instance_reducible] def asymptoticRayPseudoMetric (hcomparison : RayComparison p) :
    PseudoMetricSpace (basedMinimizingRays p) where
  dist := asymptoticRayDistance
  dist_self := asymptoticRayDistance_self hcomparison
  dist_comm := asymptoticRayDistance_comm
  dist_triangle := asymptoticRayDistance_triangle hcomparison

end TauCeti
