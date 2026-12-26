/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Topology.UniformSpace.LocallyUniformConvergence
import Mathlib.Topology.Connected.Basic
import TauCeti.Topology.MetricSpace.ImageCoverage

/-!
# Ball coverage for limits of charts

A lower distance bound forces a continuous open chart to cover a controlled ball.
Locally uniform convergence of distances then transfers compact chart images to the
limit, giving open charts from the metric realization of pairwise chart distances.

## References

* J. Morgan and G. Tian, *Ricci Flow and the Poincaré Conjecture*, Chapter 5.
* [Lean evaluation submissions](https://github.com/frenzymath/lean-eval-submissions).
* [Poincaré Conjecture in Lean](https://github.com/frenzymath/PoincareConjecture).
-/

public section

open Filter Metric Set
open scoped Topology

namespace TauCeti

/-- A point represented frequently in a fixed compact source chart piece has a representative
in the corresponding limit chart piece, provided distances to that piece converge uniformly. -/
theorem mem_image_of_frequently_mem_sourceChart_image
    {X Z κ : Type*} [TopologicalSpace X] [PseudoMetricSpace Z] [T2Space Z]
    {Y : κ → Type*} [∀ n, PseudoMetricSpace (Y n)] {l : Filter κ}
    {e : ∀ n, X → Y n} {q : ∀ n, Y n} {c : X → Z} {z : Z} {K : Set X}
    (hK : IsCompact K) (hc : ContinuousOn c K)
    (hdist : TendstoUniformlyOn (fun n x ↦ dist (q n) (e n x)) (fun x ↦ dist z (c x)) l K)
    (hfreq : ∃ᶠ n in l, q n ∈ e n '' K) : z ∈ c '' K := by
  apply (hK.image_of_continuousOn hc).isClosed.closure_subset
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  have he := Metric.tendstoUniformlyOn_iff.mp hdist ε hε
  obtain ⟨n, ⟨x, hx, heq⟩, hn⟩ := (hfreq.and_eventually he).exists
  have hsmall := hn x hx
  rw [heq, dist_self, Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg] at hsmall
  exact ⟨c x, mem_image_of_mem c hx, hsmall⟩

section Limit

variable {ι κ Z : Type*} {X : ι → Type*} [∀ i, MetricSpace (X i)]
  {Y : κ → Type*} [∀ n, MetricSpace (Y n)] [MetricSpace Z] {l : Filter κ}
  {e : ∀ n i, X i → Y n} {c : ∀ i, X i → Z} {a : ℝ}

/-- Suppose the chart ranges cover the limit and distances to chart `i` converge locally
uniformly from every chart. The image of a compact closed ball of radius `r` in chart `i`
contains the limit ball of radius `a * r` if the limit chart is continuous there and its
source approximations eventually have lower bound `a`, are continuous on the closed ball
with open ball image, and have preconnected target balls of radius `a * r`. -/
theorem ball_subset_image_of_tendstoLocallyUniformly_distances [l.NeBot] {i : ι}
    (hdist : ∀ j, TendstoLocallyUniformly
      (fun n (p : X j × X i) ↦ dist (e n j p.1) (e n i p.2))
      (fun p ↦ dist (c j p.1) (c i p.2)) l)
    (hcover : (⋃ i, range (c i)) = univ) {x : X i} {r : ℝ}
    (hr : 0 < r) (ha : 0 < a) (hK : IsCompact (closedBall x r))
    (hc : ContinuousOn (c i) (closedBall x r))
    (hsource : ∀ᶠ n in l, ContinuousOn (e n i) (closedBall x r) ∧
      IsOpen (e n i '' ball x r) ∧ IsPreconnected (ball (e n i x) (a * r)) ∧
      ∀ y ∈ closedBall x r, a * dist y x ≤ dist (e n i y) (e n i x)) :
    ball (c i x) (a * r) ⊆ c i '' closedBall x r := by
  intro z hz
  have hzcover : z ∈ ⋃ j, range (c j) := hcover.symm ▸ mem_univ z
  obtain ⟨j, y, rfl⟩ := mem_iUnion.mp hzcover
  have hlim := (hdist j).tendstoLocallyUniformlyOn.tendsto_at
    (mem_univ (y, x))
  have hevent : ∀ᶠ n in l, e n j y ∈ e n i '' closedBall x r := by
    filter_upwards [hsource, hlim.eventually (gt_mem_nhds (mem_ball.mp hz))]
      with n ⟨he, hopen, hconn, hlower⟩ hn
    exact image_mono ball_subset_closedBall
      (ball_subset_image_of_mul_dist_le hr ha hK he hopen hlower hconn hn)
  apply mem_image_of_frequently_mem_sourceChart_image hK hc _ hevent.frequently
  exact TendstoLocallyUniformly.tendstoUniformlyOn
    ((hdist j).comp (fun w ↦ (y, w)) (continuous_const.prodMk continuous_id)) hK

/-- A continuous chart `i` with weakly locally compact domain is open if the chart ranges cover
the limit and distances from every chart to chart `i` converge locally uniformly.
The source approximations of chart `i` must eventually be open embeddings with a positive lower
distance bound and eventually preconnected balls. -/
theorem isOpenMap_of_tendstoLocallyUniformly_distances [l.NeBot] {i : ι}
    [WeaklyLocallyCompactSpace (X i)]
    (hdist : ∀ j, TendstoLocallyUniformly
      (fun n (p : X j × X i) ↦ dist (e n j p.1) (e n i p.2))
      (fun p ↦ dist (c j p.1) (c i p.2)) l)
    (hcover : (⋃ i, range (c i)) = univ) (hc : Continuous (c i))
    (ha : 0 < a) (he : ∀ᶠ n in l, Topology.IsOpenEmbedding (e n i) ∧
      ∀ x y, a * dist x y ≤ dist (e n i x) (e n i y))
    (hconn : ∀ (x : X i) r, ∀ᶠ n in l, IsPreconnected (ball (e n i x) r)) :
    IsOpenMap (c i) := by
  intro U hU
  apply Metric.isOpen_iff.mpr
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨r, hr, hK⟩ := exists_isCompact_closedBall x
  obtain ⟨s, hs, hsU⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hx)
  let t := min r (s / 2)
  have ht : 0 < t := lt_min hr (half_pos hs)
  have htK : IsCompact (closedBall x t) := hK.of_isClosed_subset isClosed_closedBall
    (closedBall_subset_closedBall (min_le_left _ _))
  have htU : closedBall x t ⊆ U := (closedBall_subset_ball
    ((min_le_right _ _).trans_lt (half_lt_self hs))).trans hsU
  refine ⟨a * t, mul_pos ha ht, (ball_subset_image_of_tendstoLocallyUniformly_distances
    hdist hcover ht ha htK hc.continuousOn ?_).trans (image_mono htU)⟩
  filter_upwards [he, hconn x (a * t)] with n ⟨hen, hlow⟩ hcon
  exact ⟨hen.continuous.continuousOn, hen.isOpenMap _ isOpen_ball, hcon, fun y _ ↦ hlow y x⟩

/-- Under the fixed-chart hypotheses of `isOpenMap_of_tendstoLocallyUniformly_distances`,
the limit chart is also injective and hence an open embedding. -/
theorem isOpenEmbedding_of_tendstoLocallyUniformly_distances [l.NeBot] {i : ι}
    [WeaklyLocallyCompactSpace (X i)]
    (hdist : ∀ j, TendstoLocallyUniformly
      (fun n (p : X j × X i) ↦ dist (e n j p.1) (e n i p.2))
      (fun p ↦ dist (c j p.1) (c i p.2)) l)
    (hcover : (⋃ i, range (c i)) = univ) (hc : Continuous (c i))
    (ha : 0 < a) (he : ∀ᶠ n in l, Topology.IsOpenEmbedding (e n i) ∧
      ∀ x y, a * dist x y ≤ dist (e n i x) (e n i y))
    (hconn : ∀ (x : X i) r, ∀ᶠ n in l, IsPreconnected (ball (e n i x) r)) :
    Topology.IsOpenEmbedding (c i) := by
  refine Topology.isOpenEmbedding_iff_continuous_injective_isOpenMap.mpr
    ⟨hc, ?_, isOpenMap_of_tendstoLocallyUniformly_distances hdist hcover hc ha he hconn⟩
  intro x y hxy
  have h := ge_of_tendsto ((hdist i).tendstoLocallyUniformlyOn.tendsto_at (mem_univ (x, y)))
    (he.mono fun _ hn ↦ hn.2 x y)
  -- Read the limiting pairwise distance at the two points whose images agree.
  change a * dist x y ≤ dist (c i x) (c i y) at h
  rw [hxy, dist_self] at h
  exact dist_eq_zero.mp (le_antisymm (nonpos_of_mul_nonpos_right h ha) dist_nonneg)

end Limit

end TauCeti
