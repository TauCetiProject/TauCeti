/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Ring.Real
public import Mathlib.Topology.Order.ProjIcc
public import Mathlib.Topology.UniformSpace.LocallyUniformConvergence
import Mathlib.Topology.UniformSpace.UniformApproximation
import Mathlib.Topology.UnitInterval

/-!
# Continuous extension from a closed interval

A closed interval `[a, b]` with `a ≤ b` is a retract of the whole space: clamp each point to it
with `Set.projIcc`. On the real line, `TauCeti.clipUnit` is the continuous, `1`-Lipschitz
projection onto `[-1, 1]`.

A function continuous on a closed interval `[a, b]` of a linear order, with a topology in which
the order relation is closed, agrees on `[a, b]` with a continuous function on the whole space:
compose it with such a retraction (when `a > b`, any continuous function agrees with it on the
empty set, and a constant one is taken). Extension by the endpoint values with `Set.IccExtend` also
preserves right continuity within the interval, without requiring continuity beyond the right
endpoint. Likewise a function on a product continuous on `univ ×ˢ [a, b]` agrees there with a
continuous function: compose the second coordinate with the retraction onto `[a, b]`.

The interval may vary: projections to intervals `[a i, b i]` with convergent ends converge, and if
the constant extensions of functions `x i` on `[a i, b i]` converge locally uniformly to a function
`f`, then `x i (u i) → f s` for all points `u i ∈ [a i, b i]` with `u i → s`.

## Main results

* `TauCeti.continuous_projIcc'`: the projection `Set.projIcc` is continuous as soon as the order is
  closed, without assuming the order topology.
* `TauCeti.exists_continuous_retraction_Icc`, `TauCeti.exists_continuous_retraction_uIcc`: there is
  a continuous retraction of the whole space onto `[a, b]`, if `a ≤ b`, and onto `[[a, b]]`.
* `ContinuousOn.exists_continuous_eqOn_Icc`: a function continuous on `[a, b]`
  agrees on `[a, b]` with a continuous function.
* `ContinuousOn.exists_continuous_eqOn_univ_prod_Icc`: a function continuous on
  `univ ×ˢ [a, b]` agrees there with a continuous function.
* `ContinuousOn.comp_projIcc`: that extension, written as `f ∘ projIcc a b`, is continuous.
* `TauCeti.continuousWithinAt_IccExtend_Ici`: constant extension preserves right continuity
  within the interval and is right-continuous outside `[a, b)` without further assumptions.
* `Filter.Tendsto.comp_min_atBot`, `TauCeti.tendsto_comp_min_atTop`,
  `TauCeti.tendsto_comp_max_atBot` and `Filter.Tendsto.comp_max_atTop`: the limits at `±∞` of
  the clamped functions `s ↦ f (min s t)` and `s ↦ f (max s t)`.
* `Filter.Tendsto.projIcc`: the projections of convergent points to intervals with
  convergent ends converge to the limit point, if it lies in the limit interval.
* `TendstoLocallyUniformly.tendsto_apply_of_projIcc`: evaluation of functions on varying intervals
  at convergent points.
-/

public section

open Set Filter
open scoped Topology

namespace TauCeti

variable {X : Type*} [LinearOrder X] [TopologicalSpace X] [OrderClosedTopology X]

/-- The projection onto a closed interval of a linear order with a closed order is continuous.
Mathlib's `continuous_projIcc` assumes the order topology. -/
@[continuity, fun_prop]
theorem continuous_projIcc' {a b : X} {h : a ≤ b} : Continuous (projIcc a b h) :=
  Continuous.subtype_mk (by fun_prop) _

/-- If `a ≤ b`, there is a continuous retraction of the whole space onto the closed interval
`[a, b]`. -/
theorem exists_continuous_retraction_Icc {a b : X} (hab : a ≤ b) :
    ∃ r : X → X, Continuous r ∧ (∀ x, r x ∈ Icc a b) ∧ ∀ ⦃x⦄, x ∈ Icc a b → r x = x :=
  ⟨fun x ↦ projIcc a b hab x, continuous_projIcc'.subtypeVal,
    fun x ↦ (projIcc a b hab x).property, fun _ hx ↦ by simp only [projIcc_of_mem hab hx]⟩

/-- There is a continuous retraction of the whole space onto the closed interval between `a` and
`b`, in either order. -/
theorem exists_continuous_retraction_uIcc (a b : X) :
    ∃ r : X → X, Continuous r ∧ (∀ x, r x ∈ uIcc a b) ∧ ∀ ⦃x⦄, x ∈ uIcc a b → r x = x := by
  rw [← Icc_min_max]
  exact exists_continuous_retraction_Icc min_le_max

/-- **Projections to moving intervals.** If the ends of the intervals `[a i, b i]` converge to `α`
and `β`, and `u i → s ∈ [α, β]`, then the projections of the points `u i` to `[a i, b i]` converge
to `s`. -/
protected theorem _root_.Filter.Tendsto.projIcc {ι : Type*} {l : Filter ι} {a b u : ι → X}
    {α β s : X} (ha : Tendsto a l (𝓝 α)) (hb : Tendsto b l (𝓝 β)) (hab : ∀ i, a i ≤ b i)
    (hs : s ∈ Icc α β) (hu : Tendsto u l (𝓝 s)) :
    Tendsto (fun i ↦ (projIcc (a i) (b i) (hab i) (u i) : X)) l (𝓝 s) := by
  have h := ha.max (hb.min hu)
  rw [min_eq_right hs.2, max_eq_right hs.1] at h
  simpa only [coe_projIcc] using h

omit [OrderClosedTopology X] in
/-- **Evaluation on moving intervals.** If the constant extensions of functions `x i` on the
intervals `[a i, b i]` converge locally uniformly to `f`, continuous at `s`, then `x i (u i) → f s`
for all points `u i ∈ [a i, b i]` with `u i → s`. -/
theorem _root_.TendstoLocallyUniformly.tendsto_apply_of_projIcc {ι Y : Type*} [UniformSpace Y]
    {l : Filter ι} {a b : ι → X} {hab : ∀ i, a i ≤ b i} {x : ι → X → Y} {f : X → Y} {s : X}
    (h : TendstoLocallyUniformly (fun i t ↦ x i (projIcc (a i) (b i) (hab i) t)) f l)
    (hf : ContinuousAt f s) {u : ι → X}
    (hu : ∀ᶠ i in l, u i ∈ Icc (a i) (b i)) (hus : Tendsto u l (𝓝 s)) :
    Tendsto (fun i ↦ x i (u i)) l (𝓝 (f s)) := by
  refine (h.tendsto_comp hf hus).congr' (hu.mono fun i hi ↦ ?_)
  simp only [projIcc_of_mem (hab i) hi]

/-! ### Clipping to `[-1, 1]` -/

/-- **Clipping** to `[-1, 1]`: `clipUnit t = max (-1) (min 1 t)`. -/
noncomputable def clipUnit (t : ℝ) : ℝ := max (-1) (min 1 t)

/-- The defining formula of `clipUnit`. -/
theorem clipUnit_def (t : ℝ) : clipUnit t = max (-1) (min 1 t) := (rfl)

/-- Clipping is the projection `Set.projIcc` to `[-1, 1]`, followed by the inclusion. -/
theorem clipUnit_eq_projIcc (t : ℝ) : clipUnit t = projIcc (-1 : ℝ) 1 (by norm_num) t := by
  rw [clipUnit_def, coe_projIcc]

/-- Clipping takes values in `[-1, 1]`. -/
theorem clipUnit_mem_Icc (t : ℝ) : clipUnit t ∈ Icc (-1 : ℝ) 1 := by
  rw [clipUnit_eq_projIcc]
  exact Subtype.coe_prop _

/-- Clipping fixes the points of `[-1, 1]`. -/
@[simp]
theorem clipUnit_of_mem {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) : clipUnit t = t := by
  rw [clipUnit_eq_projIcc, projIcc_of_mem _ ht]

/-- The squared difference of two values clipped to `[-1, 1]` is at most four. -/
theorem sq_clipUnit_sub_clipUnit_le_four (x y : ℝ) : (clipUnit x - clipUnit y) ^ 2 ≤ 4 := by
  have h : |clipUnit x - clipUnit y| ≤ 2 :=
    (abs_sub _ _).trans
      (by linarith [abs_le.2 (clipUnit_mem_Icc x), abs_le.2 (clipUnit_mem_Icc y)])
  rw [← sq_abs]
  nlinarith [abs_nonneg (clipUnit x - clipUnit y)]

/-- Clipping is continuous. -/
@[fun_prop]
theorem continuous_clipUnit : Continuous clipUnit := by
  simp only [funext clipUnit_eq_projIcc]
  fun_prop

/-- Clipping is `1`-Lipschitz: `|clipUnit s - clipUnit t| ≤ |s - t|`. -/
theorem abs_clipUnit_sub_clipUnit_le (s t : ℝ) : |clipUnit s - clipUnit t| ≤ |s - t| := by
  simpa only [clipUnit_eq_projIcc] using abs_projIcc_sub_projIcc (by norm_num : (-1 : ℝ) ≤ 1)

/-- The defining formula of `clipUnit`, with the arguments of `min` swapped. -/
theorem clipUnit_eq_max_min (t : ℝ) : clipUnit t = max (-1) (min t 1) := by
  rw [clipUnit_def, min_comm]

/-- Clipping does not increase the absolute value: `|clipUnit t| ≤ |t|`. -/
theorem abs_clipUnit_le_abs (t : ℝ) : |clipUnit t| ≤ |t| := by
  simpa [clipUnit_of_mem (show (0 : ℝ) ∈ Icc (-1 : ℝ) 1 by norm_num)] using
    abs_clipUnit_sub_clipUnit_le t 0

end TauCeti

variable {α β : Type*} [LinearOrder α] [TopologicalSpace α] [OrderClosedTopology α]
  [TopologicalSpace β] {a b : α} {f : α → β}

/-- In a linear order with a topology in which the order relation is closed, a function continuous
on a closed interval `[a, b]` agrees there with a function continuous on the whole space. The
interval may be empty. -/
theorem ContinuousOn.exists_continuous_eqOn_Icc (hf : ContinuousOn f (Icc a b)) :
    ∃ g : α → β, Continuous g ∧ EqOn g f (Icc a b) := by
  by_cases hab : a ≤ b
  · obtain ⟨r, hr, hmem, hfix⟩ := TauCeti.exists_continuous_retraction_Icc hab
    exact ⟨fun x ↦ f (r x), hf.comp_continuous hr hmem, fun _ hx ↦ by simp only [hfix hx]⟩
  · exact ⟨fun _ ↦ f a, continuous_const, by simp [Icc_eq_empty hab]⟩

/-- A function on a product continuous on `univ ×ˢ [a, b]`, where `[a, b]` is an interval in a
linear order with a topology in which the order relation is closed, agrees there with a function
continuous on the whole product. The interval may be empty. -/
theorem ContinuousOn.exists_continuous_eqOn_univ_prod_Icc {γ : Type*} [TopologicalSpace γ]
    {f : γ × α → β} (hf : ContinuousOn f (univ ×ˢ Icc a b)) :
    ∃ g : γ × α → β, Continuous g ∧ EqOn g f (univ ×ˢ Icc a b) := by
  by_cases hab : a ≤ b
  · obtain ⟨r, hr, hmem, hfix⟩ := TauCeti.exists_continuous_retraction_Icc hab
    exact ⟨fun p ↦ f (p.1, r p.2),
      hf.comp_continuous (by fun_prop) fun _ ↦ ⟨mem_univ _, hmem _⟩,
      fun _ hp ↦ by simp only [hfix hp.2, Prod.mk.eta]⟩
  · rcases isEmpty_or_nonempty (γ × α) with _ | ⟨⟨p⟩⟩
    · exact ⟨f, continuous_of_const fun q ↦ isEmptyElim q, eqOn_refl _ _⟩
    · exact ⟨fun _ ↦ f p, continuous_const, by simp [Icc_eq_empty hab]⟩

/-- In a linear order with a topology in which the order relation is closed, a function continuous
on a closed interval `[a, b]` with `a ≤ b`, composed with the projection `projIcc a b` onto it, is
continuous on the whole space. -/
theorem ContinuousOn.comp_projIcc (hf : ContinuousOn f (Icc a b)) (hab : a ≤ b) :
    Continuous fun x => f (projIcc a b hab x) :=
  hf.comp_continuous (by simp only [coe_projIcc]; fun_prop) fun x => (projIcc a b hab x).property

/-- For `a ≤ b` in a linear order with a topology in which the order relation is closed, constant
extension from `[a,b]` is right-continuous wherever the original function is right-continuous
within the interval. Outside `[a,b)` no continuity assumption is needed. -/
theorem TauCeti.continuousWithinAt_IccExtend_Ici (hab : a ≤ b) {x : α}
    (hfr : x ∈ Ico a b → ContinuousWithinAt f (Icc x b) x) :
    ContinuousWithinAt (IccExtend hab (f ∘ Subtype.val)) (Ici x) x := by
  by_cases hxb : b ≤ x
  · have heq : EqOn (IccExtend hab (f ∘ Subtype.val)) (fun _ ↦ f b) (Ici x) := by
      intro y hy
      simp [IccExtend_of_right_le hab _ (hxb.trans hy)]
    exact continuousWithinAt_const.congr_of_mem heq (self_mem_Ici)
  · have hxb : x < b := lt_of_not_ge hxb
    by_cases hxa : x < a
    · have heq : IccExtend hab (f ∘ Subtype.val) =ᶠ[𝓝 x] fun _ ↦ f a := by
        filter_upwards [Iio_mem_nhds hxa] with y hy
        simp [IccExtend_of_le_left hab _ hy.le]
      exact (continuousAt_const.congr_of_eventuallyEq heq).continuousWithinAt
    · have hax : a ≤ x := le_of_not_gt hxa
      have hproj : (projIcc a b hab x : α) = x := by
        simp [projIcc_of_mem hab ⟨hax, hxb.le⟩]
      have hc : Continuous (fun y : α ↦ (projIcc a b hab y : α)) := by
        simp only [coe_projIcc]; fun_prop
      exact (hfr ⟨hax, hxb⟩).comp_of_eq hc.continuousAt.continuousWithinAt
        (fun y hy ↦ ⟨by simpa only [coe_projIcc] using
          (le_max_of_le_right (le_min hxb.le hy) : x ≤ max a (min b y)),
          (projIcc a b hab y).property.2⟩) hproj

/-- A function stopped at time `t`, `s ↦ g (min s t)`, has the same limit at `-∞` as `g`. -/
theorem Filter.Tendsto.comp_min_atBot {ι X : Type*} [LinearOrder ι] {g : ι → X} {l : Filter X}
    (h : Tendsto g atBot l) (t : ι) : Tendsto (fun s ↦ g (min s t)) atBot l :=
  h.congr' ((eventually_le_atBot t).mono fun s hs ↦ by simp only [min_eq_left hs])

/-- A function started at time `t`, `s ↦ g (max s t)`, has the same limit at `∞` as `g`. -/
theorem Filter.Tendsto.comp_max_atTop {ι X : Type*} [LinearOrder ι] {g : ι → X} {l : Filter X}
    (h : Tendsto g atTop l) (t : ι) : Tendsto (fun s ↦ g (max s t)) atTop l :=
  h.congr' ((eventually_ge_atTop t).mono fun s hs ↦ by simp only [max_eq_left hs])

/-- A function stopped at time `t`, `s ↦ g (min s t)`, is eventually `g t` at `∞`. -/
theorem TauCeti.tendsto_comp_min_atTop {ι X : Type*} [LinearOrder ι] [TopologicalSpace X]
    {g : ι → X} (t : ι) : Tendsto (fun s ↦ g (min s t)) atTop (𝓝 (g t)) :=
  tendsto_const_nhds.congr' ((eventually_ge_atTop t).mono fun s hs ↦ by simp only [min_eq_right hs])

/-- A function started at time `t`, `s ↦ g (max s t)`, is `g t` near `-∞`. -/
theorem TauCeti.tendsto_comp_max_atBot {ι X : Type*} [LinearOrder ι] [TopologicalSpace X]
    {g : ι → X} (t : ι) : Tendsto (fun s ↦ g (max s t)) atBot (𝓝 (g t)) :=
  tendsto_const_nhds.congr' ((eventually_le_atBot t).mono fun s hs ↦ by simp only [max_eq_right hs])
