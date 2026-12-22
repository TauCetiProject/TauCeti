/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.MetricSpace.UltralimitAtlas

/-!
# Lipschitz families and compact images in an ultralimit atlas

Let `A` be an ultralimit atlas over metric spaces `M i` along an ultrafilter `𝒰`. This file
compares points and compact sets of the limit `A.Limit` with families of points and of chart
images in the spaces `M i`. The continuity criterion constructs maps into the limit from
pointwise eventual distance bounds. The image lemmas transfer membership and disjointness of
chart images, such as local sheets of a limit immersion, back to almost every approximating space.

## Main results

* `TauCeti.UltralimitAtlas.tendsto_proj_comp`: convergence of projected admissible families
  follows from eventual closeness of their representatives.
* `TauCeti.UltralimitAtlas.continuousOn_proj_comp_of_eventually_dist_le`: a map into admissible
  families satisfying, for each pair of parameters, a Lipschitz bound with a common constant for
  almost every index, is continuous into the limit.
* `TauCeti.UltralimitAtlas.eventually_mem_image_param_of_proj_eq_limitParam`: a family whose
  class is the point of a limit chart with parameter `y` eventually lies in the images under the
  charts of any neighbourhood of `y`.
* `TauCeti.UltralimitAtlas.eventually_disjoint_image_param_of_disjoint_image_limitParam`:
  compact parameter sets with disjoint images under limit charts have eventually disjoint images
  under the charts of the spaces `M i`.
-/

public section

open Filter Function Metric Set
open scoped Topology

namespace TauCeti

namespace UltralimitAtlas

variable {ι X V : Type*} [PseudoMetricSpace X] [NormedAddCommGroup V]
  {𝒰 : Ultrafilter ι} {M : ι → Type*} [∀ i, PseudoMetricSpace (M i)]
  (A : UltralimitAtlas 𝒰 M V)

variable [ProperSpace V] in
/-- A family of admissible representatives converges in the limit when it is eventually
arbitrarily close to a given representative along the ultrafilter. -/
theorem tendsto_proj_comp {α : Type*} {l : Filter α} {p : α → A.carrier} {z : A.carrier}
    (h : ∀ ε > 0, ∀ᶠ a in l, ∀ᶠ i in 𝒰, dist ((p a).val i) (z.val i) < ε) :
    Tendsto (A.proj ∘ p) l (𝓝 (A.proj z)) := by
  refine tendsto_def.2 fun U hU ↦ ?_
  have hchart : ContinuousAt (A.limitParam z) (0 : V) :=
    (A.continuousOn_limitParam z).continuousAt (ball_mem_nhds 0 (A.radius_pos z))
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp
    (hchart.preimage_mem_nhds (by simpa only [limitParam_zero, Function.comp_apply] using hU))
  obtain ⟨δ, hδ, hmul⟩ := exists_pos_mul_lt (lt_min (A.radius_pos z) hε) (A.const z)
  have hfit : ‖(0 : V)‖ + A.const z * δ ≤ A.radius z := by
    simpa only [norm_zero, zero_add] using hmul.le.trans (min_le_left _ _)
  filter_upwards [h (δ / 2) (half_pos hδ)] with a ha
  have hclose : ∀ᶠ i in 𝒰, dist ((p a).val i) (A.param z i 0) < δ / 2 := by
    filter_upwards [ha, A.eventually_param_zero z] with i hi hzero
    rwa [hzero]
  obtain ⟨w, hw, hrepr⟩ := A.exists_proj_eq_limitParam z hfit (half_lt_self hδ) (p a) hclose
  rw [mem_preimage, comp_apply, hrepr]
  refine hball (mem_ball.mpr ((mem_closedBall.mp hw).trans_lt ?_))
  exact ((mul_le_mul_of_nonneg_left (half_lt_self hδ).le (A.const_pos z).le).trans_lt hmul).trans_le
    (min_le_right _ _)

variable [ProperSpace V] in
/-- Projecting admissible families with a common eventual Lipschitz bound gives a continuous
map into the ultralimit. The bound can hold on a different eventual set for each pair of
parameters. -/
theorem continuousOn_proj_comp_of_eventually_dist_le (p : X → A.carrier) {s : Set X}
    {C : ℝ} (h : ∀ x ∈ s, ∀ y ∈ s,
      ∀ᶠ i in 𝒰, dist ((p y).val i) ((p x).val i) ≤ C * dist y x) :
    ContinuousOn (A.proj ∘ p) s := by
  intro x hx
  refine A.tendsto_proj_comp fun ε hε ↦ ?_
  obtain ⟨δ, hδ, hmul⟩ := exists_pos_mul_lt hε (max C 0)
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x hδ)]
    with y hy hnear
  filter_upwards [h x hx y hy] with i hi
  exact hi.trans_lt (((mul_le_mul_of_nonneg_right (le_max_left C 0) dist_nonneg).trans
    (mul_le_mul_of_nonneg_left (mem_ball.1 hnear).le (le_max_right C 0))).trans_lt hmul)

/-- A family asymptotic to the chart points with a parameter `y` of the chart ball eventually
belongs to the chart images of any neighbourhood of `y`. -/
theorem eventually_mem_image_param_of_tendstoDistZero {x : A.carrier} {z : ∀ i, M i}
    {y : V} {s : Set V} (hy : y ∈ ball (0 : V) (A.radius x)) (hys : s ∈ 𝓝 y)
    (h : TendstoDistZero 𝒰 z (fun i ↦ A.param x i y)) :
    ∀ᶠ i in 𝒰, z i ∈ A.param x i '' s := by
  have hyR := mem_ball_zero_iff.1 hy
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hys
  have hC := A.const_pos x
  obtain ⟨δ, hδ, hmul⟩ := exists_pos_mul_lt (lt_min (sub_pos.2 hyR) hε) (A.const x)
  have hfit : ‖y‖ + A.const x * δ ≤ A.radius x := by
    linarith [hmul.le.trans (min_le_left _ _)]
  filter_upwards [tendstoDistZero_iff.1 h δ hδ, A.eventually_isBiLipschitzChartOnBall x]
    with i hi hchart
  obtain ⟨w, hw, hwi⟩ := hchart.ball_subset hfit hi
  refine ⟨w, hball (mem_ball.2 ?_), hwi⟩
  rw [dist_eq_norm]
  have hnorm := hchart.norm_sub_le hw hy
  rw [hwi] at hnorm
  exact hnorm.trans_lt ((mul_lt_mul_of_pos_left hi hC).trans_le (hmul.le.trans (min_le_right _ _)))

/-- If the class of an admissible family is the point of a limit chart with a parameter `y` of
the chart ball, then the family eventually belongs to the chart images of any neighbourhood
of `y`. -/
theorem eventually_mem_image_param_of_proj_eq_limitParam {x z : A.carrier} {y : V} {s : Set V}
    (hy : y ∈ ball (0 : V) (A.radius x)) (hys : s ∈ 𝓝 y) (h : A.proj z = A.limitParam x y) :
    ∀ᶠ i in 𝒰, z.val i ∈ A.param x i '' s := by
  have hasym := A.proj_eq_proj.1 (h.trans (A.limitParam_eq_proj x y))
  exact A.eventually_mem_image_param_of_tendstoDistZero hy hys <|
    by simpa only [tendstoDistZero_iff, A.point_apply hy] using hasym

/-- If compact parameter sets `s` and `t` lie in the open parameter balls about `x` and `z`
and have disjoint images under the limit parametrizations, then for almost every `i` their
images under `A.param x i` and `A.param z i` are disjoint. -/
theorem eventually_disjoint_image_param_of_disjoint_image_limitParam {x z : A.carrier}
    {s t : Set V} (hs : IsCompact s) (ht : IsCompact t) (hsx : s ⊆ ball 0 (A.radius x))
    (htz : t ⊆ ball 0 (A.radius z)) (h : Disjoint (A.limitParam x '' s) (A.limitParam z '' t)) :
    ∀ᶠ i in 𝒰, Disjoint (A.param x i '' s) (A.param z i '' t) := by
  by_contra hn
  rw [← Ultrafilter.eventually_not] at hn
  have hchoice : ∀ᶠ i in 𝒰, ∃ p, p ∈ A.param x i '' s ∧ p ∈ A.param z i '' t :=
    hn.mono fun _ hi ↦ Set.not_disjoint_iff.1 hi
  have : ∀ i, Nonempty (M i) := fun i ↦ ⟨x.val i⟩
  obtain ⟨w, hw⟩ := Filter.skolem.mp hchoice
  have hparam {a : A.carrier} {u : Set V} (hua : u ⊆ ball 0 (A.radius a)) :
      ∀ᶠ i in 𝒰, ∀ b ∈ u, ∀ c ∈ u, dist (A.param a i b) (A.param a i c) ≤ A.const a * dist b c :=
    (A.eventually_isBiLipschitzChartOnBall a).mono fun _ hi b hb c hc ↦ by
      rw [dist_eq_norm b c]
      exact hi.dist_le (hua hb) (hua hc)
  obtain ⟨y, hy, hxy⟩ :=
    hs.exists_tendstoDistZero_of_eventually_mem_image (hparam hsx) (hw.mono fun _ hi ↦ hi.1)
  obtain ⟨u, hu, hzu⟩ :=
    ht.exists_tendstoDistZero_of_eventually_mem_image (hparam htz) (hw.mono fun _ hi ↦ hi.2)
  have hxy' : TendstoDistZero 𝒰 w (A.point x y).val := by
    simpa only [tendstoDistZero_iff, A.point_apply (hsx hy)] using hxy
  have hzu' : TendstoDistZero 𝒰 w (A.point z u).val := by
    simpa only [tendstoDistZero_iff, A.point_apply (htz hu)] using hzu
  have heq : A.limitParam x y = A.limitParam z u := by
    rw [A.limitParam_eq_proj, A.limitParam_eq_proj]
    exact A.proj_eq_proj.2 (hxy'.symm.trans hzu')
  exact h.ne_of_mem (mem_image_of_mem _ hy) (mem_image_of_mem _ hu) heq

end UltralimitAtlas

end TauCeti
