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
scale threshold for all radial parameters and all ray pairs. At positive scale,
the projection maps source ray points in each rescaled ball onto the corresponding
radial cone ball.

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

/-- The cone distance lies below every positive-scale source distance. -/
theorem dist_asymptoticConeRayProjection_le (hcomparison : RayComparison p)
    (γ η : basedMinimizingRays p) (r s : ℝ≥0) {L : ℝ} (hL : 0 < L) :
    dist (asymptoticConeRayProjection hcomparison (r, γ))
      (asymptoticConeRayProjection hcomparison (s, η)) ≤
        dist (rayExtension γ (r * L)) (rayExtension η (s * L)) / L := by
  simp only [asymptoticConeRayProjection_def]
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
    simp only [asymptoticConeRayProjection_def]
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

/-- Project a source ray point with radius given by its normalized distance to the base point.
At positive scale the finite-scale distance comparison makes the choice of ray immaterial. -/
noncomputable def asymptoticConeSourceRayProjection (hcomparison : RayComparison p)
    (L : ℝ) (x : asymptoticConeSourceRayRange p L) : AsymptoticCone p hcomparison :=
  asymptoticConeRayProjection hcomparison ((dist p x.val / L).toNNReal,
    (Set.rangeSplitting (fun a : ℝ≥0 × basedMinimizingRays p ↦ rayExtension a.2 (a.1 * L))
      ⟨x.val, mem_asymptoticConeSourceRayRange_iff.mp x.property⟩).2)

/-- The projected radius is the nonnegative part of the normalized distance to the base point.
In particular it vanishes at nonpositive scales. -/
@[simp]
theorem asymptoticConeRadius_sourceRayProjection (hcomparison : RayComparison p)
    (L : ℝ) (x : asymptoticConeSourceRayRange p L) :
    asymptoticConeRadius hcomparison (asymptoticConeSourceRayProjection hcomparison L x) =
      (dist p x.val / L).toNNReal := by
  simp only [asymptoticConeSourceRayProjection, asymptoticConeRadius_rayProjection]

/-- The source projection agrees with the native projection of every ray representative. -/
@[simp]
theorem asymptoticConeSourceRayProjection_apply (hcomparison : RayComparison p)
    {L : ℝ} (hL : 0 < L) (s : ℝ≥0) (γ : basedMinimizingRays p) :
    asymptoticConeSourceRayProjection hcomparison L
        ⟨rayExtension γ (s * L), rayExtension_mem_asymptoticConeSourceRayRange γ L s⟩ =
      asymptoticConeRayProjection hcomparison (s, γ) := by
  unfold asymptoticConeSourceRayProjection
  let f (a : ℝ≥0 × basedMinimizingRays p) := rayExtension a.2 (a.1 * L)
  let x : Set.range f := ⟨rayExtension γ (s * L), ⟨(s, γ), rfl⟩⟩
  let b := Set.rangeSplitting f x
  have hb : rayExtension b.2 (b.1 * L) = rayExtension γ (s * L) :=
    Set.apply_rangeSplitting f x
  -- Fold the chosen representative to use the same direction in the distance comparison.
  change asymptoticConeRayProjection hcomparison
      ((dist p (rayExtension γ (s * L)) / L).toNNReal, b.2) = _
  rw [← hb, dist_rayExtension_base_mul_div b.2 b.1 hL, Real.toNNReal_coe]
  apply dist_eq_zero.mp
  apply le_antisymm _ dist_nonneg
  have hdist := dist_asymptoticConeRayProjection_le hcomparison b.2 γ b.1 s hL
  rw [hb, dist_self, zero_div] at hdist
  exact hdist

/-- At a positive scale the source projection is `1 / L`-Lipschitz. At nonpositive scales
its domain is empty or a singleton, so the Lipschitz constant is zero. -/
theorem lipschitzWith_asymptoticConeSourceRayProjection (hcomparison : RayComparison p)
    (L : ℝ) :
    LipschitzWith L.toNNReal⁻¹ (asymptoticConeSourceRayProjection hcomparison L) := by
  apply LipschitzWith.of_dist_le_mul
  rintro ⟨x, hx⟩ ⟨y, hy⟩
  obtain ⟨⟨r, γ⟩, rfl⟩ := mem_asymptoticConeSourceRayRange_iff.mp hx
  obtain ⟨⟨s, η⟩, rfl⟩ := mem_asymptoticConeSourceRayRange_iff.mp hy
  by_cases hL : 0 < L
  · rw [asymptoticConeSourceRayProjection_apply hcomparison hL,
      asymptoticConeSourceRayProjection_apply hcomparison hL,
      NNReal.coe_inv, Real.coe_toNNReal _ hL.le]
    simpa only [Subtype.dist_eq, inv_mul_eq_div] using
      dist_asymptoticConeRayProjection_le hcomparison γ η r s hL
  · have hbase (t : ℝ≥0) (δ : basedMinimizingRays p) : rayExtension δ (t * L) = p := by
      rw [rayExtension_def, Real.toNNReal_of_nonpos
        (mul_nonpos_of_nonneg_of_nonpos t.coe_nonneg (le_of_not_gt hL))]
      exact (mem_basedMinimizingRays.mp δ.property).1
    have heq : (⟨rayExtension γ (r * L), hx⟩ : asymptoticConeSourceRayRange p L) =
        ⟨rayExtension η (s * L), hy⟩ :=
      Subtype.ext ((hbase r γ).trans (hbase s η).symm)
    rw [heq, dist_self, dist_self, mul_zero]

/-- Source ray points in a ball project onto the corresponding radial cone ball. -/
theorem image_asymptoticConeSourceRayProjection_ball (hcomparison : RayComparison p)
    {L : ℝ} (hL : 0 < L) (r : ℝ) :
    asymptoticConeSourceRayProjection hcomparison L ''
        (Subtype.val ⁻¹' Metric.ball p (r * L)) =
      {z | (asymptoticConeRadius hcomparison z : ℝ) < r} := by
  have hdist (s : ℝ≥0) (γ : basedMinimizingRays p) :
      dist (rayExtension γ (s * L)) p = s * L := by
    rw [dist_comm, dist_rayExtension_base γ (mul_nonneg s.coe_nonneg hL.le)]
  ext z
  constructor
  · rintro ⟨⟨x, hmem⟩, hx, rfl⟩
    obtain ⟨⟨s, γ⟩, rfl⟩ := mem_asymptoticConeSourceRayRange_iff.mp hmem
    rw [mem_ofPred_eq, asymptoticConeSourceRayProjection_apply hcomparison hL,
      asymptoticConeRadius_rayProjection]
    have hx' : (s : ℝ) * L < r * L := by
      simpa only [mem_preimage, Metric.mem_ball, hdist] using hx
    exact lt_of_mul_lt_mul_right hx' hL.le
  · intro hz
    obtain ⟨⟨s, γ⟩, rfl⟩ := surjective_asymptoticConeRayProjection hcomparison z
    refine ⟨⟨rayExtension γ (s * L),
      rayExtension_mem_asymptoticConeSourceRayRange γ L s⟩, ?_,
      asymptoticConeSourceRayProjection_apply hcomparison hL s γ⟩
    rw [mem_preimage, Metric.mem_ball, hdist]
    rw [mem_ofPred_eq, asymptoticConeRadius_rayProjection] at hz
    exact mul_lt_mul_of_pos_right hz hL

end TauCeti
