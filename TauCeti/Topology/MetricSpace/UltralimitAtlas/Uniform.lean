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
images in the spaces `M i`.

## Main results

* `TauCeti.exists_tendstoDistZero_of_eventually_mem_image`: a family of points lying eventually
  in the images of one compact parameter set under uniformly Lipschitz maps is asymptotic to the
  images of a single parameter.
* `TauCeti.UltralimitAtlas.continuousOn_proj_comp_of_eventually_dist_le`: a map into admissible
  families satisfying, for each pair of parameters, a Lipschitz bound with a common constant for
  almost every index, is continuous into the limit.
* `TauCeti.UltralimitAtlas.eventually_mem_param_image_of_proj_eq_limitParam`: a family whose
  class is the point of a limit chart with parameter `y` eventually lies in the images under the
  charts of any neighbourhood of `y`.
* `TauCeti.UltralimitAtlas.eventually_disjoint_param_image_of_disjoint_limitParam_image`:
  disjoint images of compact parameter sets under limit charts have eventually disjoint images
  under the charts of the spaces `M i`.
-/

public section

open Filter Function Metric Set
open scoped Topology

namespace TauCeti

/-- If a family of points lies eventually in images of one compact parameter set under
uniformly Lipschitz maps, it is asymptotic to the family obtained from a single parameter. -/
theorem exists_tendstoDistZero_of_eventually_mem_image {ι X : Type*} [PseudoMetricSpace X]
    {𝒰 : Ultrafilter ι} {M : ι → Type*} [∀ i, PseudoMetricSpace (M i)]
    {s : Set X} (hs : IsCompact s) {P : (i : ι) → X → M i} {C : ℝ}
    (hP : ∀ᶠ i in 𝒰, ∀ x ∈ s, ∀ y ∈ s, dist (P i x) (P i y) ≤ C * dist x y)
    {z : (i : ι) → M i} (hz : ∀ᶠ i in 𝒰, z i ∈ P i '' s) :
    ∃ x ∈ s, TendstoDistZero 𝒰 z (fun i ↦ P i x) := by
  classical
  obtain ⟨i₀, x₀, -, -⟩ := hz.exists
  let w (i : ι) : X := if h : z i ∈ P i '' s then h.choose else x₀
  have hw : ∀ᶠ i in 𝒰, w i ∈ s ∧ P i (w i) = z i :=
    hz.mono fun i hi ↦ by
      rw [show w i = hi.choose from by simp only [w, hi, ↓reduceDIte]]
      exact hi.choose_spec
  obtain ⟨x, hx, ht⟩ := hs.ultrafilter_le_nhds' (𝒰.map w) (hw.mono fun _ hi ↦ hi.1)
  have hlim : Tendsto w 𝒰 (𝓝 x) := ht
  have hconst : Tendsto (fun _ : ι ↦ x) 𝒰 (𝓝 x) := tendsto_const_nhds
  have hdist : Tendsto (fun i ↦ C * dist (w i) x) 𝒰 (𝓝 0) := by
    simpa only [dist_self, mul_zero] using (hlim.dist hconst).const_mul C
  refine ⟨x, hx, tendstoDistZero_iff.2 fun ε hε ↦ ?_⟩
  have hsmall : ∀ᶠ i in 𝒰, C * dist (w i) x < ε :=
    hdist.eventually (gt_mem_nhds hε)
  filter_upwards [hP, hw, hsmall] with i hi hwi hsmalli
  rw [← hwi.2]
  exact (hi _ hwi.1 _ hx).trans_lt hsmalli

namespace UltralimitAtlas

variable {ι X V : Type*} [PseudoMetricSpace X] [NormedAddCommGroup V]
  {𝒰 : Ultrafilter ι} {M : ι → Type*} [∀ i, PseudoMetricSpace (M i)]
  (A : UltralimitAtlas 𝒰 M V)

variable [ProperSpace V] in
/-- Projecting admissible families with a common eventual Lipschitz bound gives a continuous
map into the ultralimit. The bound can hold on a different eventual set for each pair of
parameters. -/
theorem continuousOn_proj_comp_of_eventually_dist_le (p : X → A.carrier) {s : Set X}
    {C : ℝ} (h : ∀ x ∈ s, ∀ y ∈ s,
      ∀ᶠ i in 𝒰, dist ((p y).val i) ((p x).val i) ≤ C * dist y x) :
    ContinuousOn (A.proj ∘ p) s := by
  obtain ⟨C, hC, h⟩ : ∃ C' : ℝ, 0 ≤ C' ∧ ∀ x ∈ s, ∀ y ∈ s,
      ∀ᶠ i in 𝒰, dist ((p y).val i) ((p x).val i) ≤ C' * dist y x :=
    ⟨max C 0, le_max_right _ _, fun x hx y hy ↦ (h x hx y hy).mono fun _ hi ↦
      hi.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) dist_nonneg)⟩
  intro x hx
  refine tendsto_def.2 fun U hU ↦ ?_
  have hchart : ContinuousAt (A.limitParam (p x)) (0 : V) :=
    (A.continuousOn_limitParam (p x)).continuousAt
      (ball_mem_nhds 0 (A.radius_pos (p x)))
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp
    (hchart.preimage_mem_nhds (by simpa only [limitParam_zero, Function.comp_apply] using hU))
  have hcx : 0 < A.const (p x) := A.const_pos (p x)
  let δ := min (A.radius (p x)) ε / (2 * A.const (p x))
  have hδ : 0 < δ := div_pos (lt_min (A.radius_pos (p x)) hε) (by positivity)
  have hprod : A.const (p x) * δ = min (A.radius (p x)) ε / 2 := by
    dsimp only [δ]
    field_simp
  have hfit : ‖(0 : V)‖ + A.const (p x) * δ ≤ A.radius (p x) := by
    rw [norm_zero, zero_add, hprod]
    linarith [min_le_left (A.radius (p x)) ε, A.radius_pos (p x)]
  have hsmall : A.const (p x) * (δ / 2) < ε := by
    rw [← mul_div_assoc, hprod]
    linarith [min_le_right (A.radius (p x)) ε]
  have hballx : ball x (δ / (2 * (C + 1))) ∈ 𝓝[s] x :=
    mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x (div_pos hδ (by positivity)))
  filter_upwards [self_mem_nhdsWithin, hballx] with y hy hnear
  have hdist : C * dist y x < δ / 2 := by
    have hnear' := (lt_div_iff₀ (by positivity : 0 < 2 * (C + 1))).mp (mem_ball.1 hnear)
    nlinarith [dist_nonneg (x := y) (y := x)]
  have hclose : ∀ᶠ i in 𝒰, dist ((p y).val i) (A.param (p x) i 0) < δ / 2 := by
    filter_upwards [h x hx y hy, A.eventually_param_zero (p x)] with i hi hzero
    rw [hzero]
    exact hi.trans_lt hdist
  obtain ⟨w, hw, hrepr⟩ := A.exists_proj_eq_limitParam (p x) hfit (half_lt_self hδ) (p y) hclose
  change A.proj (p y) ∈ U
  rw [hrepr]
  exact hball (mem_ball.mpr ((mem_closedBall.mp hw).trans_lt hsmall))

/-- A family asymptotic to the chart points with a parameter `y` of the chart ball eventually
belongs to the chart images of any neighbourhood of `y`. -/
theorem eventually_mem_param_image_of_tendstoDistZero {x : A.carrier} {z : ∀ i, M i}
    {y : V} {s : Set V} (hy : y ∈ ball (0 : V) (A.radius x)) (hys : s ∈ 𝓝 y)
    (h : TendstoDistZero 𝒰 z (fun i ↦ A.param x i y)) :
    ∀ᶠ i in 𝒰, z i ∈ A.param x i '' s := by
  have hyR := mem_ball_zero_iff.1 hy
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hys
  have hC := A.const_pos x
  let δ := min (A.radius x - ‖y‖) ε / A.const x
  have hδ : 0 < δ := div_pos (lt_min (sub_pos.2 hyR) hε) hC
  have hprod : A.const x * δ = min (A.radius x - ‖y‖) ε := by
    dsimp only [δ]
    field_simp
  have hfit : ‖y‖ + A.const x * δ ≤ A.radius x := by
    rw [hprod]
    linarith [min_le_left (A.radius x - ‖y‖) ε]
  filter_upwards [tendstoDistZero_iff.1 h δ hδ, A.eventually_isBiLipschitzChartOnBall x]
    with i hi hchart
  obtain ⟨w, hw, hwi⟩ := hchart.ball_subset hfit hi
  refine ⟨w, hball (mem_ball.2 ?_), hwi⟩
  rw [dist_eq_norm]
  have hnorm := hchart.norm_sub_le hw hy
  rw [hwi] at hnorm
  exact hnorm.trans_lt ((mul_lt_mul_of_pos_left hi hC).trans_le (hprod.le.trans (min_le_right _ _)))

/-- If the class of an admissible family is the point of a limit chart with a parameter `y` of
the chart ball, then the family eventually belongs to the chart images of any neighbourhood
of `y`. -/
theorem eventually_mem_param_image_of_proj_eq_limitParam {x z : A.carrier} {y : V} {s : Set V}
    (hy : y ∈ ball (0 : V) (A.radius x)) (hys : s ∈ 𝓝 y) (h : A.proj z = A.limitParam x y) :
    ∀ᶠ i in 𝒰, z.val i ∈ A.param x i '' s := by
  have hasym := A.proj_eq_proj.1 (h.trans (A.limitParam_eq_proj x y))
  exact A.eventually_mem_param_image_of_tendstoDistZero hy hys <|
    by simpa only [tendstoDistZero_iff, A.point_apply hy] using hasym

/-- Disjoint compact chart images in the limit have disjoint source chart images eventually
along the ultrafilter. Each parameter set is contained in the open ball of its chart. -/
theorem eventually_disjoint_param_image_of_disjoint_limitParam_image {x z : A.carrier}
    {s t : Set V} (hs : IsCompact s) (ht : IsCompact t) (hsx : s ⊆ ball 0 (A.radius x))
    (htz : t ⊆ ball 0 (A.radius z)) (h : Disjoint (A.limitParam x '' s) (A.limitParam z '' t)) :
    ∀ᶠ i in 𝒰, Disjoint (A.param x i '' s) (A.param z i '' t) := by
  classical
  by_contra hn
  rw [← Ultrafilter.eventually_not] at hn
  have hchoice : ∀ᶠ i in 𝒰, ∃ p, p ∈ A.param x i '' s ∧ p ∈ A.param z i '' t :=
    hn.mono fun _ hi ↦ Set.not_disjoint_iff.1 hi
  let w (i : ι) : M i :=
    if hi : ∃ p, p ∈ A.param x i '' s ∧ p ∈ A.param z i '' t then hi.choose else x.val i
  have hw : ∀ᶠ i in 𝒰, w i ∈ A.param x i '' s ∧ w i ∈ A.param z i '' t :=
    hchoice.mono fun i hi ↦ by
      rw [show w i = hi.choose from by simp only [w, hi, ↓reduceDIte]]
      exact hi.choose_spec
  have hparam {a : A.carrier} {u : Set V} (hua : u ⊆ ball 0 (A.radius a)) :
      ∀ᶠ i in 𝒰, ∀ b ∈ u, ∀ c ∈ u, dist (A.param a i b) (A.param a i c) ≤ A.const a * dist b c :=
    (A.eventually_isBiLipschitzChartOnBall a).mono fun _ hi b hb c hc ↦ by
      rw [dist_eq_norm b c]
      exact hi.dist_le (hua hb) (hua hc)
  obtain ⟨y, hy, hxy⟩ :=
    exists_tendstoDistZero_of_eventually_mem_image hs (hparam hsx) (hw.mono fun _ hi ↦ hi.1)
  obtain ⟨u, hu, hzu⟩ :=
    exists_tendstoDistZero_of_eventually_mem_image ht (hparam htz) (hw.mono fun _ hi ↦ hi.2)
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
