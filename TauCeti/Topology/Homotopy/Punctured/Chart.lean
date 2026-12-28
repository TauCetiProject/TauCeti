/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.MetricSpace.ProperSpace
public import Mathlib.Topology.Homotopy.Basic
public import Mathlib.Topology.OpenPartialHomeomorph.Continuity
public import TauCeti.Analysis.Normed.Module.Ball.Radial.PuncturedBall

/-!
# Pushing a space off a point through a chart ball

Let `e : X → V` be an open partial homeomorphism from a Hausdorff space to a proper real normed
space, such as a finite-dimensional one, with `e b = 0` at a point `b` of its source, and let the
closed ball of radius `r` about `0` lie in its target. Then the complement of `b` deforms,
relative to the points outside the chart ball of radius `r`, into those points
(`OpenPartialHomeomorph.exists_homotopyRel_compl_singleton`). The time-one map
(`OpenPartialHomeomorph.puncturedChartPushEndpoint`) has a pointwise chart equation
(`OpenPartialHomeomorph.puncturedChartPushEndpoint_apply_chart`). Inside the chart, read through `e`,
a point `y ≠ 0` with `‖y‖ < r` moves along its ray by the push `TauCeti.puncturedBallPush r` until
it reaches the sphere of radius `r`; every other point stays fixed.

Here a point `x` lies outside the chart ball of radius `r` when either it is not in the source of
`e` or `r ≤ ‖e x‖`. This is the shape of a sublevel set just below a nondegenerate strict maximum
of a function on a manifold, read through a Morse chart, and of the lower skeleton of a CW complex
with a single top cell, read through its characteristic map
(`TauCeti.skeletonDiffCenterHomotopyRel`).

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Section 4.1, proof of Theorem 4.8, the deformation retraction of `Dᵏ ∖ {p}` onto `∂Dᵏ`.
-/

public section

open Set Metric Topology unitInterval

namespace OpenPartialHomeomorph

variable {X V : Type*} [TopologicalSpace X] [NormedAddCommGroup V] [NormedSpace ℝ V]
  (e : OpenPartialHomeomorph X V) {b : X} {r : ℝ}

/-- The radial push read through `e` on its source, and the identity elsewhere. -/
private noncomputable def chartPush (r : ℝ) (q : I × X) : X :=
  open Classical in
  if q.2 ∈ e.source then e.symm (TauCeti.puncturedBallPush r q.1 (e q.2)) else q.2

private lemma chartPush_of_mem {t : I} {x : X} (hx : x ∈ e.source) :
    chartPush e r (t, x) = e.symm (TauCeti.puncturedBallPush r t (e x)) := by
  simp [chartPush, hx]

private lemma chartPush_of_notMem {t : I} {x : X} (hx : x ∉ e.source) :
    chartPush e r (t, x) = x := by
  simp [chartPush, hx]

/-- Outside the chart ball of radius `r`, the push is the identity. -/
private lemma chartPush_of_le_norm (t : I) {x : X} (hx : x ∈ e.source → r ≤ ‖e x‖) :
    chartPush e r (t, x) = x := by
  by_cases hxs : x ∈ e.source
  · rw [chartPush_of_mem e hxs, TauCeti.puncturedBallPush_of_le_norm t (hx hxs), e.left_inv hxs]
  · exact chartPush_of_notMem e hxs

variable {e}

/-- The push of a point of the chart stays in the target of the chart. -/
private lemma puncturedBallPush_mem_target (hr : closedBall 0 r ⊆ e.target) (t : I) {x : X}
    (hx : x ∈ e.source) : TauCeti.puncturedBallPush r t (e x) ∈ e.target := by
  rcases le_or_gt r ‖e x‖ with h | h
  · rw [TauCeti.puncturedBallPush_of_le_norm t h]
    exact e.map_source hx
  · exact hr (mem_closedBall_zero_iff.2 ((TauCeti.norm_puncturedBallPush_le r t _).trans
      (max_le h.le le_rfl)))

/-- Away from the closed chart ball of radius `r`, the push is the identity. -/
private lemma chartPush_of_notMem_image (t : I) {x : X}
    (hx : x ∉ e.symm '' closedBall 0 r) : chartPush e r (t, x) = x := by
  refine chartPush_of_le_norm e t fun hxs ↦ not_lt.1 fun h ↦ hx ⟨e x, ?_, e.left_inv hxs⟩
  exact mem_closedBall_zero_iff.2 h.le

variable (hb : b ∈ e.source) (heb : e b = 0)
include hb heb

omit [NormedSpace ℝ V] in
/-- A point of the chart other than `b` has nonzero coordinate. -/
private lemma apply_ne_zero {x : X} (hxs : x ∈ e.source) (hx : x ≠ b) : e x ≠ 0 :=
  fun h ↦ hx (e.injOn hxs hb (h.trans heb.symm))

/-- The push keeps points off `b`. -/
private lemma chartPush_ne (hr : closedBall 0 r ⊆ e.target) (t : I) {x : X} (hx : x ≠ b) :
    chartPush e r (t, x) ≠ b := by
  by_cases hxs : x ∈ e.source
  · rw [chartPush_of_mem e hxs]
    intro h
    refine TauCeti.puncturedBallPush_ne_zero r t (apply_ne_zero hb heb hxs hx) ?_
    rw [← heb, ← h, e.right_inv (puncturedBallPush_mem_target hr t hxs)]
  · rwa [chartPush_of_notMem e hxs]

/-- At time one, the push takes every point other than `b` outside the chart ball of radius
`r`. -/
private lemma le_norm_chartPush_one (hr : closedBall 0 r ⊆ e.target) {x : X} (hx : x ≠ b)
    (hxs : chartPush e r (1, x) ∈ e.source) : r ≤ ‖e (chartPush e r (1, x))‖ := by
  by_cases hxs' : x ∈ e.source
  · rw [chartPush_of_mem e hxs', e.right_inv (puncturedBallPush_mem_target hr 1 hxs')]
    exact TauCeti.le_norm_puncturedBallPush_one r (apply_ne_zero hb heb hxs' hx)
  · rw [chartPush_of_notMem e hxs'] at hxs
    exact absurd hxs hxs'

variable [T2Space X] [ProperSpace V]

/-- The push is continuous on the complement of `b`. -/
private lemma continuous_chartPush (hr : closedBall 0 r ⊆ e.target) :
    Continuous fun q : I × ({b}ᶜ : Set X) ↦ chartPush e r (q.1, q.2) := by
  refine continuous_iff_continuousAt.2 fun ⟨t, x⟩ ↦ ?_
  -- The source of the chart is open in the complement of `b`.
  have hU : IsOpen (Subtype.val ⁻¹' e.source : Set ({b}ᶜ : Set X)) :=
    e.open_source.preimage continuous_subtypeVal
  by_cases hxs : (x : X) ∈ e.source
  · -- On the chart, the push is the radial push read through the chart.
    have he : ContinuousAt (fun q : I × ({b}ᶜ : Set X) ↦ e q.2) (t, x) :=
      (e.continuousAt hxs).comp (f := fun q : I × ({b}ᶜ : Set X) ↦ (q.2 : X))
        (continuous_subtypeVal.comp continuous_snd).continuousAt
    have hpush : ContinuousAt (fun q : I × ({b}ᶜ : Set X) ↦
        TauCeti.puncturedBallPush r q.1 (e q.2)) (t, x) :=
      ContinuousAt.comp (f := fun q : I × ({b}ᶜ : Set X) ↦ (q.1, e q.2))
        (TauCeti.continuousAt_puncturedBallPush r
          (apply_ne_zero hb heb hxs (mem_compl_singleton_iff.1 x.property)))
        (continuous_fst.continuousAt.prodMk he)
    refine (ContinuousAt.comp (x := (t, x))
      (f := fun q : I × ({b}ᶜ : Set X) ↦ TauCeti.puncturedBallPush r q.1 (e q.2))
      (e.continuousAt_symm (puncturedBallPush_mem_target hr t hxs)) hpush).congr ?_
    filter_upwards [prod_mem_nhds Filter.univ_mem (hU.mem_nhds hxs)] with q hq
    exact (chartPush_of_mem e hq.2).symm
  · -- Off the closed chart ball, which is compact, the push is the identity.
    have hK : IsClosed (e.symm '' closedBall (0 : V) r) :=
      ((isCompact_closedBall 0 r).image_of_continuousOn (e.continuousOn_symm.mono hr)).isClosed
    have hxK : (x : X) ∉ e.symm '' closedBall 0 r := fun ⟨y, hy, hyx⟩ ↦
      hxs (hyx ▸ e.map_target (hr hy))
    refine (continuous_subtypeVal.comp continuous_snd).continuousAt.congr ?_
    filter_upwards [prod_mem_nhds Filter.univ_mem
      ((hK.isOpen_compl.preimage continuous_subtypeVal).mem_nhds hxK)] with q hq
    exact (chartPush_of_notMem_image q.1 hq.2).symm

private noncomputable def puncturedChartPush (hr : closedBall 0 r ⊆ e.target) :
    C(I × ({b}ᶜ : Set X), ({b}ᶜ : Set X)) :=
  ⟨fun q ↦ ⟨chartPush e r (q.1, q.2),
    chartPush_ne hb heb hr q.1 (mem_compl_singleton_iff.1 q.2.property)⟩,
    (continuous_chartPush hb heb hr).subtype_mk _⟩

/-- The time-one map of the radial chart push on the punctured space. -/
noncomputable def puncturedChartPushEndpoint (hr : closedBall 0 r ⊆ e.target) :
    C(({b}ᶜ : Set X), ({b}ᶜ : Set X)) :=
  (puncturedChartPush hb heb hr).curry 1

/-- In chart coordinates, the endpoint is the time-one radial push. -/
theorem puncturedChartPushEndpoint_apply_chart (hr : closedBall 0 r ⊆ e.target)
    (x : ({b}ᶜ : Set X)) (hx : (x : X) ∈ e.source) :
    e (puncturedChartPushEndpoint hb heb hr x : X) = TauCeti.puncturedBallPush r 1 (e x) := by
  -- The endpoint is evaluation of the bundled push at time one.
  change e (chartPush e r (1, x)) = _
  rw [chartPush_of_mem e hx, e.right_inv (puncturedBallPush_mem_target hr 1 hx)]

/-- The chart-push endpoint fixes every point outside the open chart ball. -/
theorem coe_puncturedChartPushEndpoint_of_le_norm (hr : closedBall 0 r ⊆ e.target)
    (x : ({b}ᶜ : Set X)) (hx : (x : X) ∈ e.source → r ≤ ‖e x‖) :
    (puncturedChartPushEndpoint hb heb hr x : X) = x :=
  chartPush_of_le_norm e 1 hx

/-- The chart-push endpoint takes its values outside the open chart ball. -/
theorem le_norm_puncturedChartPushEndpoint (hr : closedBall 0 r ⊆ e.target)
    (x : ({b}ᶜ : Set X)) (hx : (puncturedChartPushEndpoint hb heb hr x : X) ∈ e.source) :
    r ≤ ‖e (puncturedChartPushEndpoint hb heb hr x)‖ :=
  le_norm_chartPush_one hb heb hr (mem_compl_singleton_iff.1 x.property) hx

/-- **The complement of a point deforms through a chart ball off the point.** Let `e : X → V` be an
open partial homeomorphism from a Hausdorff space to a proper real normed space, such as a
finite-dimensional one, with `e b = 0` at a point `b` of its source, and let the closed ball of
radius `r` about `0` lie in the target of `e`. Then the identity of `X ∖ {b}` is homotopic,
relative to the points outside the chart ball of radius `r` (those `x` with `r ≤ ‖e x‖` whenever
`x` lies in the source of `e`), to a map with values outside that chart ball. Inside the chart,
read through `e`, a point `y ≠ 0` with `‖y‖ < r` moves along its ray by
`TauCeti.puncturedBallPush r`. -/
theorem exists_homotopyRel_compl_singleton (hr : closedBall 0 r ⊆ e.target) :
    ∃ (g : C(({b}ᶜ : Set X), ({b}ᶜ : Set X)))
      (_ : (ContinuousMap.id _).HomotopyRel g
        (Subtype.val ⁻¹' {x | x ∈ e.source → r ≤ ‖e x‖})),
      ∀ x, (g x : X) ∈ e.source → r ≤ ‖e (g x)‖ := by
  let H := puncturedChartPush hb heb hr
  refine ⟨puncturedChartPushEndpoint hb heb hr,
    ⟨⟨H, fun x ↦ Subtype.ext ?_, fun _ ↦ rfl⟩, fun t x hx ↦ Subtype.ext ?_⟩,
    le_norm_puncturedChartPushEndpoint hb heb hr⟩
  · by_cases hxs : (x : X) ∈ e.source
    · exact (chartPush_of_mem e hxs).trans
        (by rw [TauCeti.puncturedBallPush_zero, e.left_inv hxs, ContinuousMap.id_apply])
    · exact chartPush_of_notMem e hxs
  · exact chartPush_of_le_norm e t hx

end OpenPartialHomeomorph
