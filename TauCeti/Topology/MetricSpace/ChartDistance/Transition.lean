/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Topology.OpenPartialHomeomorph.Basic
public import Mathlib.Topology.Sets.Opens
public import Mathlib.Topology.UniformSpace.LocallyUniformConvergence
import Mathlib.Topology.Compactness.LocallyCompact
import TauCeti.Topology.MetricSpace.ImageCoverage

/-!
# Transition convergence for realized chart distances

On a limit overlap, the actual source transitions are eventually defined on a common
neighborhood. Locally uniform convergence of the chart-pair distances and a lower
bound on source chart distances then imply locally uniform convergence of the transitions.

## References

* J. Morgan and G. Tian, *Ricci Flow and the Poincaré Conjecture*, Chapter 5.
* [Lean evaluation submissions](https://github.com/frenzymath/lean-eval-submissions).
* [Poincaré Conjecture in Lean](https://github.com/frenzymath/PoincareConjecture).
-/

public section

open Filter Metric Set
open scoped Topology

namespace TauCeti

variable {κ Z X₁ X₂ : Type*} [TopologicalSpace X₁] [MetricSpace X₂]
  {Y : κ → Type*} [∀ n, MetricSpace (Y n)] [MetricSpace Z] {l : Filter κ}
  {e₁ : ∀ n, X₁ → Y n} {e₂ : ∀ n, X₂ → Y n} {c₁ : X₁ → Z} {c₂ : X₂ → Z} {a : ℝ}

/-- Near a limit overlap point, the source charts eventually represent the overlap in a fixed
compact target coordinate set. This uses continuity of the first limit chart and locally uniform
convergence of cross-chart distances. The target source charts must eventually be open embeddings
with a positive lower distance bound and preconnected balls about the image of `y`. -/
theorem exists_nhds_eventually_mem_sourceChart_image {x : X₁} {y : X₂}
    [WeaklyLocallyCompactSpace (X₂)] (hxy : c₁ x = c₂ y) (ha : 0 < a)
    (hc : Continuous c₁)
    (hdist : TendstoLocallyUniformly
      (fun n (p : X₁ × X₂) ↦ dist (e₁ n p.1) (e₂ n p.2))
      (fun p ↦ dist (c₁ p.1) (c₂ p.2)) l)
    (he : ∀ᶠ n in l, Topology.IsOpenEmbedding (e₂ n) ∧
      ∀ u v, a * dist u v ≤ dist (e₂ n u) (e₂ n v))
    (hconn : ∀ r, ∀ᶠ n in l, IsPreconnected (ball (e₂ n y) r)) :
    ∃ U ∈ 𝓝 x, ∃ K : Set (X₂), IsCompact K ∧ ∀ᶠ n in l, ∀ x' ∈ U,
      e₁ n x' ∈ e₂ n '' K := by
  obtain ⟨r, hr, hK⟩ := exists_isCompact_closedBall y
  have hr' : 0 < a * r := mul_pos ha hr
  have hslice := hdist.comp (fun u ↦ (u, y)) (continuous_id.prodMk continuous_const)
  obtain ⟨V, hV, hnear⟩ := Metric.tendstoLocallyUniformly_iff.mp hslice _ (half_pos hr') x
  have hW : c₁ ⁻¹' ball (c₂ y) (a * r / 2) ∈ 𝓝 x :=
    hc.continuousAt.preimage_mem_nhds (hxy ▸ ball_mem_nhds (c₂ y) (half_pos hr'))
  refine ⟨V ∩ _, inter_mem hV hW, closedBall y r, hK, ?_⟩
  filter_upwards [hnear, he, hconn (a * r)] with n hn ⟨hen, hlow⟩ hcon u hu
  have h := hn u hu.1
  -- Expand the convergence bound on the pair of chart points for the scalar estimate.
  change dist (dist (c₁ u) (c₂ y)) (dist (e₁ n u) (e₂ n y)) < a * r / 2 at h
  have hu' : dist (c₁ u) (c₂ y) < a * r / 2 := hu.2
  rw [Real.dist_eq] at h
  have hsmall : dist (e₁ n u) (e₂ n y) < a * r := by linarith [(abs_lt.mp h).1]
  exact image_mono ball_subset_closedBall (ball_subset_image_of_mul_dist_le hr ha hK
    hen.continuous.continuousOn (hen.isOpenMap _ isOpen_ball) (fun w _ ↦ hlow w y) hcon hsmall)

/-- Convergence of cross-chart distances, an eventual lower distance bound and eventual
preconnectedness of source balls imply locally uniform convergence of source transition
representatives on the limit overlap. The target source chart need only be an open embedding
eventually. See `exists_nhds_eventually_mem_sourceChart_image` for the eventual overlap domain. -/
theorem tendstoLocallyUniformlyOn_chartTransition [Nonempty X₂] [WeaklyLocallyCompactSpace X₂]
    (hci : Continuous c₁) (hcj : Topology.IsOpenEmbedding c₂)
    (hej : ∀ᶠ n in l, Topology.IsOpenEmbedding (e₂ n)) (ha : 0 < a)
    (hdist : TendstoLocallyUniformly
      (fun n (p : X₁ × X₂) ↦ dist (e₁ n p.1) (e₂ n p.2))
      (fun p ↦ dist (c₁ p.1) (c₂ p.2)) l)
    (hlow : ∀ᶠ n in l, ∀ u v, a * dist u v ≤ dist (e₂ n u) (e₂ n v))
    (hconn : ∀ (y : X₂) r, ∀ᶠ n in l, IsPreconnected (ball (e₂ n y) r))
    (S : κ → X₁ → X₂)
    (hS : ∀ᶠ n in l, ∀ x y, e₁ n x = e₂ n y → S n x = y) :
    TendstoLocallyUniformlyOn S ((hcj.toOpenPartialHomeomorph c₂).symm ∘ c₁)
      l (c₁ ⁻¹' range c₂) := by
  let T := (hcj.toOpenPartialHomeomorph c₂).symm ∘ c₁
  have hT : ContinuousOn T (c₁ ⁻¹' range c₂) :=
    (hcj.toOpenPartialHomeomorph c₂).symm.continuousOn.comp hci.continuousOn <| by
      intro x hx
      simpa only [OpenPartialHomeomorph.symm_source, hcj.toOpenPartialHomeomorph_target,
        mem_preimage] using hx
  have hgraph := hdist.tendstoLocallyUniformlyOn.comp (fun x ↦ (x, T x))
    (mapsTo_univ _ _) (continuousOn_id.prodMk hT)
  apply Metric.tendstoLocallyUniformlyOn_iff.mpr
  intro ε hε x hx
  obtain ⟨U, hU, K, _, hrep⟩ :=
    exists_nhds_eventually_mem_sourceChart_image (hcj.toOpenPartialHomeomorph_right_inv c₂ hx).symm
      ha hci hdist (hej.and hlow) (hconn (T x))
  obtain ⟨V, hV, hconv⟩ := Metric.tendstoLocallyUniformlyOn_iff.mp hgraph
    (a * ε) (mul_pos ha hε) x hx
  refine ⟨V ∩ U ∩ c₁ ⁻¹' range c₂, inter_mem (inter_mem hV (mem_nhdsWithin_of_mem_nhds hU))
    self_mem_nhdsWithin, ?_⟩
  filter_upwards [hconv, hrep, hlow, hS] with n hn hKn hln hSn u hu
  obtain ⟨v, _, hv⟩ := hKn u hu.1.2
  have hbound := hln (T u) v
  rw [hv] at hbound
  have hsmall := hn u hu.1.1
  -- Expand the bound at matching limit chart points before rewriting their distance.
  change dist (dist (c₁ u) (c₂ (T u))) (dist (e₁ n u) (e₂ n (T u))) < a * ε at hsmall
  have hTu : c₂ (T u) = c₁ u := hcj.toOpenPartialHomeomorph_right_inv c₂ hu.2
  rw [hTu, dist_self, Real.dist_eq, zero_sub, abs_neg,
    abs_of_nonneg dist_nonneg,
    dist_comm (e₁ n u)] at hsmall
  rw [hSn u v hv.symm]
  exact (mul_lt_mul_iff_right₀ ha).mp (hbound.trans_lt hsmall)

/-- At a limit overlap point, representatives agreeing eventually with the actual inverse
source chart converge to the overlap coordinate when the chart distances converge. -/
theorem tendsto_transition_of_chartDistances {E : Type*} [MetricSpace E]
    [LocallyCompactSpace E] {V : TopologicalSpace.Opens E} {c₂ : V → Z} {e₂ : ∀ n, V → Y n}
    (hc₁ : Continuous c₁) (hc₂ : Topology.IsOpenEmbedding c₂)
    (he : ∀ᶠ n in l, Topology.IsOpenEmbedding (e₂ n)) (ha : 0 < a)
    (hconn : ∀ (y : V) r, ∀ᶠ n in l, IsPreconnected (ball (e₂ n y) r))
    (hlow : ∀ᶠ n in l, ∀ x y, a * dist x y ≤ dist (e₂ n x) (e₂ n y))
    (hdist : TendstoLocallyUniformly
      (fun n (p : X₁ × V) ↦ dist (e₁ n p.1) (e₂ n p.2))
      (fun p ↦ dist (c₁ p.1) (c₂ p.2)) l)
    (f : κ → X₁ → E)
    (hrep : ∀ᶠ n in l, ∀ (x : X₁) (y : V),
      e₁ n x = e₂ n y → f n x = (y : E))
    (x : X₁) (y : V) (hxy : c₁ x = c₂ y) :
    Tendsto (fun k ↦ f k x) l (𝓝 (y : E)) := by
  let : LocallyCompactSpace (V) := (V).isOpen.locallyCompactSpace
  have : Nonempty V := ⟨y⟩
  let S (n : κ) (w : X₁) := Function.invFun (e₂ n) (e₁ n w)
  have hS : ∀ᶠ n in l, ∀ (w : X₁) (v : V), e₁ n w = e₂ n v → S n w = v :=
    he.mono fun n hn w v hwv ↦ by
      simpa only [S, hwv] using Function.leftInverse_invFun hn.injective v
  have hx : x ∈ c₁ ⁻¹' range c₂ := ⟨y, hxy.symm⟩
  have hTy : (hc₂.toOpenPartialHomeomorph c₂).symm (c₁ x) = y :=
    hc₂.injective ((hc₂.toOpenPartialHomeomorph_right_inv c₂ hx).trans hxy)
  have h := tendstoLocallyUniformlyOn_chartTransition hc₁ hc₂ he ha hdist hlow hconn S hS
  have hpoint := continuous_subtypeVal.continuousAt.tendsto.comp (h.tendsto_at hx)
  obtain ⟨V, hV, K, _, hK⟩ := exists_nhds_eventually_mem_sourceChart_image
    hxy ha hc₁ hdist (he.and hlow) (hconn y)
  simp only [Function.comp_def] at hpoint
  rw [hTy] at hpoint
  apply hpoint.congr'
  filter_upwards [hK, hrep] with n hn hnrep
  obtain ⟨w, _, hw⟩ := hn x (mem_of_mem_nhds hV)
  have hval : e₂ n (S n x) = e₁ n x := Function.invFun_eq ⟨w, hw⟩
  exact (hnrep x (S n x) hval.symm).symm

end TauCeti
