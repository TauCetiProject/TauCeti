/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Topology.MetricSpace.AsymptoticCone.Basic
public import Mathlib.Topology.UniformSpace.Dini

/-!
# Uniform source-distance convergence on bounded cone regions

Unit-speed rays have jointly continuous evaluation in their pointwise
topology. Corresponding-side comparison decreases the normalized distance
at every fixed pair of radial parameters. Dini's theorem on the compact
product of bounded radial intervals and based rays then gives one real
scale threshold for all radial parameters and all ray pairs.

Reference: Kleiner--Lott, Theorem 41.2, Case 2, p. 2677, and Appendix G,
p. 2852 (corrected 2013), the metric blowdown construction.

* [LeanEval submissions](https://github.com/frenzymath/lean-eval-submissions)
* [Poincaré conjecture formalization](https://github.com/frenzymath/PoincareConjecture)
-/

public section

noncomputable section

open Set Filter
open scoped Topology NNReal

namespace TauCeti

variable {X : Type*} [MetricSpace X] {p : X}

/-- Radial representatives in the metric cone. -/
def asymptoticConeRayProjection (hcomparison : RayComparison p)
    (a : ℝ≥0 × basedMinimizingRays p) : AsymptoticCone p hcomparison :=
  asymptoticConeProjection hcomparison (a.1, asymptoticLinkProjection hcomparison a.2)

/-- A ray projects to the cone point with its given radius and projected link direction. -/
theorem asymptoticConeRayProjection_def (hcomparison : RayComparison p)
    (a : ℝ≥0 × basedMinimizingRays p) :
    asymptoticConeRayProjection hcomparison a =
      asymptoticConeProjection hcomparison (a.1, asymptoticLinkProjection hcomparison a.2) :=
  (rfl)

/-- Projection of a radius and a ray into the cone is continuous. -/
theorem continuous_asymptoticConeRayProjection (hcomparison : RayComparison p) :
    Continuous (asymptoticConeRayProjection hcomparison) := by
  exact (continuous_asymptoticConeProjection hcomparison).comp
    (continuous_fst.prodMk ((continuous_asymptoticLinkProjection hcomparison).comp continuous_snd))

/-- The projection of a ray at a given radius retains that radius. -/
@[simp] theorem asymptoticConeRadius_rayProjection (hcomparison : RayComparison p)
    (a : ℝ≥0 × basedMinimizingRays p) :
    asymptoticConeRadius hcomparison (asymptoticConeRayProjection hcomparison a) = a.1 :=
  asymptoticConeRadius_projection hcomparison _

/-- The cone distance lies below every positive-scale source distance. -/
theorem dist_asymptoticConeRayProjection_le (hcomparison : RayComparison p)
    (γ η : basedMinimizingRays p) (r s : ℝ≥0) {L : ℝ} (hL : 0 < L) :
    dist (asymptoticConeRayProjection hcomparison (r, γ))
      (asymptoticConeRayProjection hcomparison (s, η)) ≤
        dist (rayExtension γ (r * L)) (rayExtension η (s * L)) / L := by
  apply le_of_tendsto (tendsto_dist_asymptoticConeProjection hcomparison γ η r s)
  filter_upwards [eventually_ge_atTop L] with a ha
  exact antitoneOn_rescaled_ray_distance hcomparison γ η r s hL (hL.trans_le ha) ha

/-- Uniform convergence over all based rays and both radial parameters in
a prescribed bounded interval as the real rescaling factor tends to infinity. -/
theorem tendstoUniformlyOn_dist_asymptoticConeRayProjection [CompactSpace (basedMinimizingRays p)]
    (hcomparison : RayComparison p) (R : ℝ≥0) :
    TendstoUniformlyOn
      (fun L : ℝ => fun q : (ℝ≥0 × basedMinimizingRays p) × (ℝ≥0 × basedMinimizingRays p) =>
        dist (rayExtension q.1.2 (q.1.1 * L)) (rayExtension q.2.2 (q.2.1 * L)) / L)
      (fun q => dist (asymptoticConeRayProjection hcomparison q.1)
        (asymptoticConeRayProjection hcomparison q.2)) atTop
      ((Icc (0 : ℝ≥0) R ×ˢ (univ : Set (basedMinimizingRays p))) ×ˢ
        (Icc (0 : ℝ≥0) R ×ˢ (univ : Set (basedMinimizingRays p)))) := by
  let F := fun L : ℝ => fun q :
      (ℝ≥0 × basedMinimizingRays p) × (ℝ≥0 × basedMinimizingRays p) =>
    dist (rayExtension q.1.2 (q.1.1 * max L 1))
      (rayExtension q.2.2 (q.2.1 * max L 1)) / max L 1
  have hcompact : IsCompact
      ((Icc (0 : ℝ≥0) R ×ˢ (univ : Set (basedMinimizingRays p))) ×ˢ
        (Icc (0 : ℝ≥0) R ×ˢ (univ : Set (basedMinimizingRays p)))) :=
    (isCompact_Icc.prod isCompact_univ).prod (isCompact_Icc.prod isCompact_univ)
  have hcont (L : ℝ) : Continuous (F L) :=
    (((continuous_rescaled_ray_evaluation (max L 1)).comp continuous_fst).dist
      ((continuous_rescaled_ray_evaluation (max L 1)).comp continuous_snd)).div_const _
  have hlimit : Continuous (fun q :
      (ℝ≥0 × basedMinimizingRays p) × (ℝ≥0 × basedMinimizingRays p) =>
      dist (asymptoticConeRayProjection hcomparison q.1)
        (asymptoticConeRayProjection hcomparison q.2)) :=
    ((continuous_asymptoticConeRayProjection hcomparison).comp continuous_fst).dist
      ((continuous_asymptoticConeRayProjection hcomparison).comp continuous_snd)
  have hanti (q : (ℝ≥0 × basedMinimizingRays p) × (ℝ≥0 × basedMinimizingRays p)) :
      Antitone (fun L => F L q) := by
    intro a b hab
    exact antitoneOn_rescaled_ray_distance hcomparison q.1.2 q.2.2 q.1.1 q.2.1
      (zero_lt_one.trans_le (le_max_right a 1)) (zero_lt_one.trans_le (le_max_right b 1))
      (max_le_max_right 1 hab)
  have hpoint (q : (ℝ≥0 × basedMinimizingRays p) × (ℝ≥0 × basedMinimizingRays p)) :
      Tendsto (fun L => F L q) atTop
        (𝓝 (dist (asymptoticConeRayProjection hcomparison q.1)
          (asymptoticConeRayProjection hcomparison q.2))) := by
    apply (tendsto_dist_asymptoticConeProjection hcomparison q.1.2 q.2.2 q.1.1 q.2.1).congr'
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with L hL
    simp only [F, max_eq_left hL]
  have huni := Antitone.tendstoUniformlyOn_of_forall_tendsto hcompact
    (fun L => (hcont L).continuousOn) (fun q _ => hanti q) hlimit.continuousOn
    (fun q _ => hpoint q)
  rw [Metric.tendstoUniformlyOn_iff] at huni ⊢
  intro ε hε
  filter_upwards [huni ε hε, eventually_ge_atTop (1 : ℝ)] with L hL hLone q hq
  simpa only [F, max_eq_left hLone] using hL q hq

/-- One real threshold controls the nonnegative source-distance error over
all bounded radial parameters and all based ray pairs. -/
theorem exists_uniform_dist_asymptoticConeRayProjection_bound [CompactSpace (basedMinimizingRays p)]
    (hcomparison : RayComparison p) (R : ℝ≥0) {ε : ℝ} (hε : 0 < ε) :
    ∃ L₀ : ℝ, 0 < L₀ ∧ ∀ L : ℝ, L₀ ≤ L →
      ∀ r s : ℝ≥0, r ≤ R → s ≤ R → ∀ γ η : basedMinimizingRays p,
      0 ≤ dist (rayExtension γ (r * L)) (rayExtension η (s * L)) / L -
        dist (asymptoticConeRayProjection hcomparison (r, γ))
          (asymptoticConeRayProjection hcomparison (s, η)) ∧
      dist (rayExtension γ (r * L)) (rayExtension η (s * L)) / L -
        dist (asymptoticConeRayProjection hcomparison (r, γ))
          (asymptoticConeRayProjection hcomparison (s, η)) < ε := by
  have hlim := tendstoUniformlyOn_dist_asymptoticConeRayProjection hcomparison R
  obtain ⟨L₀, hL₀⟩ := eventually_atTop.mp (Metric.tendstoUniformlyOn_iff.mp hlim ε hε)
  refine ⟨max L₀ 1, lt_max_of_lt_right zero_lt_one, ?_⟩
  intro L hL r s hr hs γ η
  have hLpos : 0 < L := (lt_max_of_lt_right zero_lt_one).trans_le hL
  refine ⟨sub_nonneg.mpr (dist_asymptoticConeRayProjection_le hcomparison γ η r s hLpos), ?_⟩
  have h := hL₀ L ((le_max_left L₀ 1).trans hL) ((r, γ), (s, η))
    ⟨⟨⟨zero_le, hr⟩, mem_univ _⟩, ⟨⟨zero_le, hs⟩, mem_univ _⟩⟩
  rw [Real.dist_eq, abs_sub_comm] at h
  exact (le_abs_self _).trans_lt h

end TauCeti
