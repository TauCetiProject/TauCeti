/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.SuccPred.Nat
public import Mathlib.Topology.Algebra.ConstMulAction
public import Mathlib.Topology.Algebra.Group.Defs
public import Mathlib.Topology.Order.LeftRightLim
public import Mathlib.Topology.UniformSpace.UniformConvergence
import Mathlib.Topology.Order.AtTopBotIxx
import TauCeti.Topology.Order.LeftRightLim

/-!
# The left value of a function on a linear order

The left value of a function `f : T → E` at a point `t` is the value of `f` just before `t`. If `t`
covers a point `s`, that is if `s` is the immediate predecessor of `t`, it is `f s`. Otherwise it is
the strict left limit `Function.leftLim f t`, which by Mathlib's convention is `f t` if `t` is the
least point or if `f` has no left limit at `t`. It is denoted by `Function.leftLimOrPred f t`.

On `ℕ` the left value at `n` is `f (n - 1)`, and on `ℝ` it is the left limit. Mathlib's
`Function.leftLim` alone does not describe the past at a point with an immediate predecessor: such a
point is isolated from the left, so `Function.leftLim f t = f t` there.

If `f` has a limit from the left at `t` and `t` is not the least point, the left value is the limit
of `f` along the points strictly before `t`, ordered increasingly, whether `t` has an immediate
predecessor or not (`TauCeti.tendsto_coe_Iio_leftLimOrPred`). Most properties below follow from this
description, without distinguishing the two cases.

## Main definitions

* `Function.leftLimOrPred f t`: the left value of `f` at `t`.

## Main statements

* `TauCeti.tendsto_coe_Iio_leftLimOrPred`, `TauCeti.leftLimOrPred_eq_of_tendsto`: if `f` has a limit
  from the left at `t`, the left value at `t` is the limit of `f s` along the points `s < t`.
* `IsClosed.leftLimOrPred_mem_of_forall_le`: the left value at `t` belongs to every closed set which
  contains the values of `f` on `(-∞, t]`, without any assumption on `f`.
* `ContinuousAt.leftLimOrPred_comp`, `ContinuousAt.leftLimOrPred_comp₂`: if `f` has a limit from the
  left at `t`, taking the left value at `t` commutes with a map continuous at this left value, and
  similarly for an operation applied to two functions with limits from the left.
* `Homeomorph.leftLimOrPred_comp`: taking left values commutes with homeomorphisms, whether the
  limits from the left exist or not.
* `Monotone.le_leftLimOrPred`, `Monotone.leftLimOrPred_le`: the left value of a monotone function at
  `t` lies between the values before `t` and the values from `t` on.
* `TendstoUniformlyOn.tendsto_leftLimOrPred`: if functions converge uniformly on `(-∞, t]`, and both
  the limit and eventually the functions have a limit from the left at `t`, then their left values
  at `t` converge to the left value of the limit.

## References

* C. Dellacherie and P.-A. Meyer, *Probabilities and Potential B*, North-Holland, 1982, Chapter VI.

## Provenance

The convention at the points with an immediate predecessor, and the statements on the value of
`Function.leftLimOrPred`, are adapted from the files `BrownianMotion/StochasticIntegral/Jump.lean`
and `BrownianMotion/StochasticIntegral/LeftLimitProcess.lean` by Rémy Degenne of the
[brownian-motion](https://github.com/RemyDegenne/brownian-motion) project, Copyright (c) 2026 Rémy
Degenne, Apache 2.0, at commit `3d15729500be9c7306cd6afa050b24e05d0d98f5`.
-/

public section

open Filter Function Set
open scoped Topology

variable {T E F G : Type*} [LinearOrder T]

open Classical in
/-- The **left value** of a function `f` at a point `t`. If `t` covers a point `s` it is `f s`, and
otherwise it is `Function.leftLim f t`: the strict left limit of `f` at `t` if `t` is not the least
point and this limit exists, and `f t` in the other cases. -/
noncomputable def Function.leftLimOrPred [TopologicalSpace E] (f : T → E) (t : T) : E :=
  if h : ∃ s, s ⋖ t then f h.choose else leftLim f t

namespace TauCeti

section Values

variable [TopologicalSpace E] {f g : T → E} {s t : T}

/-- At a point `t` which covers `s`, the left value of `f` is `f s`. -/
theorem _root_.CovBy.leftLimOrPred_eq (h : s ⋖ t) (f : T → E) : leftLimOrPred f t = f s := by
  have h' : ∃ s, s ⋖ t := ⟨s, h⟩
  rw [leftLimOrPred, dite_eq_left h', h'.choose_spec.unique_left h]

/-- At a point without an immediate predecessor, the left value is the strict left limit in the
sense of Mathlib. -/
theorem leftLimOrPred_of_not_covBy (h : ∀ s, ¬ s ⋖ t) (f : T → E) :
    leftLimOrPred f t = leftLim f t :=
  dite_eq_right (not_exists.2 h)

/-- At the least point, the left value of `f` is the value of `f`. -/
theorem _root_.IsMin.leftLimOrPred_eq (ht : IsMin t) (f : T → E) : leftLimOrPred f t = f t := by
  rw [leftLimOrPred_of_not_covBy (fun _ h ↦ ht.not_lt h.lt), leftLim_eq_of_isBot ht.isBot]

/-- At the bottom element, the left value of `f` is the value of `f`. -/
@[simp]
theorem leftLimOrPred_bot [OrderBot T] (f : T → E) : leftLimOrPred f ⊥ = f ⊥ :=
  isMin_bot.leftLimOrPred_eq f

/-- If every point but the least one has an immediate predecessor, the left value of `f` at `t` is
the value of `f` at the predecessor of `t`. -/
theorem leftLimOrPred_eq_pred [PredOrder T] (f : T → E) (t : T) :
    leftLimOrPred f t = f (Order.pred t) := by
  by_cases ht : IsMin t
  · rw [ht.leftLimOrPred_eq, ht.pred_eq]
  · exact CovBy.leftLimOrPred_eq (Order.pred_covBy_of_not_isMin ht) f

/-- On `ℕ`, the left value of `f` at `n` is `f (n - 1)`. -/
@[simp]
theorem leftLimOrPred_nat (f : ℕ → E) (n : ℕ) : leftLimOrPred f n = f (n - 1) := by
  rw [leftLimOrPred_eq_pred, Order.pred_eq_sub_one]

/-- The left value at `t` depends only on the function on `(-∞, t]`. -/
theorem _root_.Set.EqOn.leftLimOrPred_eq (h : EqOn f g (Iic t)) :
    leftLimOrPred f t = leftLimOrPred g t := by
  by_cases hcov : ∃ s, s ⋖ t
  · obtain ⟨s, hs⟩ := hcov
    simpa only [hs.leftLimOrPred_eq] using h hs.le
  · rw [leftLimOrPred_of_not_covBy (not_exists.1 hcov),
      leftLimOrPred_of_not_covBy (not_exists.1 hcov), leftLim_congr h]

/-- The left value of `f` at `t` belongs to every closed set which contains the values of `f` on
`(-∞, t]`. No left limit is assumed to exist. -/
theorem _root_.IsClosed.leftLimOrPred_mem_of_forall_le {A : Set E} (hA : IsClosed A)
    (h : ∀ s ≤ t, f s ∈ A) : leftLimOrPred f t ∈ A := by
  by_cases hcov : ∃ s, s ⋖ t
  · obtain ⟨s, hs⟩ := hcov
    rw [hs.leftLimOrPred_eq]
    exact h s hs.le
  · let _ : TopologicalSpace T := Preorder.topology T
    have : OrderTopology T := ⟨rfl⟩
    rw [leftLimOrPred_of_not_covBy (not_exists.1 hcov)]
    exact hA.mem_of_mapClusterPt (mapClusterPt_leftLim f t) (eventually_nhdsWithin_of_forall h)

/-- The left values of a constant function are equal to the constant. -/
@[simp]
theorem leftLimOrPred_const [T1Space E] (c : E) (t : T) : leftLimOrPred (fun _ ↦ c) t = c :=
  isClosed_singleton.leftLimOrPred_mem_of_forall_le fun _ _ ↦ mem_singleton c

/-- Taking the left value commutes with a homeomorphism, whether the left limit exists or not. -/
theorem _root_.Homeomorph.leftLimOrPred_comp [TopologicalSpace F] [T2Space F] (e : E ≃ₜ F)
    (f : T → E) (t : T) : leftLimOrPred (fun s ↦ e (f s)) t = e (leftLimOrPred f t) := by
  by_cases hcov : ∃ s, s ⋖ t
  · obtain ⟨s, hs⟩ := hcov
    simp only [hs.leftLimOrPred_eq]
  · let _ : TopologicalSpace T := Preorder.topology T
    have : OrderTopology T := ⟨rfl⟩
    simp only [leftLimOrPred_of_not_covBy (not_exists.1 hcov), e.leftLim_comp]

end Values

section Limit

variable [TopologicalSpace T] [OrderTopology T] [TopologicalSpace E] {f : T → E} {s t : T}

/-- If `f` has a limit from the left at `t`, then its left value at `t` is the limit of `f` along
the points strictly before `t`, whether `t` has an immediate predecessor or not. -/
theorem tendsto_coe_Iio_leftLimOrPred (hf : ∃ l, Tendsto f (𝓝[<] t) (𝓝 l)) :
    Tendsto (fun s : Iio t ↦ f s) atTop (𝓝 (leftLimOrPred f t)) := by
  by_cases hcov : ∃ s, s ⋖ t
  · obtain ⟨s, hs⟩ := hcov
    rw [hs.leftLimOrPred_eq]
    exact hs.tendsto_coe_Iio_atTop f
  · rw [leftLimOrPred_of_not_covBy (not_exists.1 hcov)]
    exact (tendsto_comp_coe_Iio_atTop (not_exists.1 hcov)).2 (tendsto_leftLim_of_tendsto hf)

omit [TopologicalSpace T] [OrderTopology T] in
/-- If `f` converges to `l` along the points strictly before `t`, and there are such points, then
the left value of `f` at `t` is `l`. -/
theorem leftLimOrPred_eq_of_tendsto [T2Space E] {l : E} (ht : ¬ IsMin t)
    (h : Tendsto (fun s : Iio t ↦ f s) atTop (𝓝 l)) : leftLimOrPred f t = l := by
  let _ : TopologicalSpace T := Preorder.topology T
  have : OrderTopology T := ⟨rfl⟩
  have : Nonempty (Iio t) := nonempty_subtype.2 (not_isMin_iff.1 ht)
  refine tendsto_nhds_unique (tendsto_coe_Iio_leftLimOrPred ?_) h
  by_cases hcov : ∃ s, s ⋖ t
  · exact ⟨l, by simp [nhdsLT_eq_bot_iff.2 (.inr hcov)]⟩
  · exact ⟨l, (tendsto_comp_coe_Iio_atTop (not_exists.1 hcov)).1 h⟩

/-- At a point which is not isolated from the left, the left value is the strict left limit. -/
theorem leftLimOrPred_eq_leftLim [(𝓝[<] t).NeBot] (f : T → E) :
    leftLimOrPred f t = leftLim f t :=
  leftLimOrPred_of_not_covBy (fun s hs ↦ NeBot.ne ‹_› (nhdsLT_eq_bot_iff.2 (.inr ⟨s, hs⟩))) f

/-- If `f` is continuous from the left at `t`, and `f t = f s` when `t` covers `s`, then the left
value of `f` at `t` is `f t`. -/
theorem _root_.ContinuousWithinAt.leftLimOrPred_eq [T2Space E] (hf : ContinuousWithinAt f (Iio t) t)
    (hcov : ∀ s, s ⋖ t → f t = f s) : leftLimOrPred f t = f t := by
  by_cases h : ∃ s, s ⋖ t
  · obtain ⟨s, hs⟩ := h
    rw [hs.leftLimOrPred_eq, hcov s hs]
  · rw [leftLimOrPred_of_not_covBy (not_exists.1 h)]
    exact (continuousWithinAt_Iio_iff_Iic.1 hf).leftLim_eq

/-- If `f` has a limit from the left at `t` and its left value at `t` is `f t`, then `f` is
continuous from the left at `t`. -/
theorem continuousWithinAt_Iic_of_leftLimOrPred_eq (hf : ∃ l, Tendsto f (𝓝[<] t) (𝓝 l))
    (h : leftLimOrPred f t = f t) : ContinuousWithinAt f (Iic t) t := by
  rw [← continuousWithinAt_Iio_iff_Iic, ContinuousWithinAt]
  rcases eq_or_neBot (𝓝[<] t) with hbot | hbot
  · simp [hbot]
  · simpa only [← leftLimOrPred_eq_leftLim, h] using tendsto_leftLim_of_tendsto hf

/-- At a point `t` which is not the least one, two functions which agree strictly before `t` and
have a limit from the left at `t` have the same left value at `t`. -/
theorem leftLimOrPred_congr_of_lt {g : T → E} (ht : ¬ IsMin t)
    (hf : ∃ l, Tendsto f (𝓝[<] t) (𝓝 l)) (h : EqOn f g (Iio t)) :
    leftLimOrPred f t = leftLimOrPred g t := by
  by_cases hcov : ∃ s, s ⋖ t
  · obtain ⟨s, hs⟩ := hcov
    simpa only [hs.leftLimOrPred_eq] using h hs.lt
  · have : (𝓝[<] t).NeBot := neBot_iff.2 fun hbot ↦
      (nhdsLT_eq_bot_iff.1 hbot).elim (fun hb ↦ ht hb.isMin) hcov
    simpa only [leftLimOrPred_eq_leftLim] using leftLim_congr_of_lt hf h

omit [TopologicalSpace T] [OrderTopology T] in
/-- If `f` is equal to `c` on an interval `[s, t)` with `s < t`, its left value at `t` is `c`. -/
theorem leftLimOrPred_eq_of_forall_mem_Ico [T1Space E] {c : E} (hst : s < t)
    (h : ∀ r ∈ Ico s t, f r = c) : leftLimOrPred f t = c := by
  let _ : TopologicalSpace T := Preorder.topology T
  have : OrderTopology T := ⟨rfl⟩
  have : Nonempty (Iio t) := ⟨⟨s, hst⟩⟩
  have hf : Tendsto f (𝓝[<] t) (𝓝 c) := tendsto_const_nhds.congr' <|
    eventually_of_mem (Ioo_mem_nhdsLT hst) fun r hr ↦ (h r (Ioo_subset_Ico_self hr)).symm
  refine isClosed_singleton.mem_of_tendsto (tendsto_coe_Iio_leftLimOrPred ⟨c, hf⟩) ?_
  filter_upwards [eventually_ge_atTop (⟨s, hst⟩ : Iio t)] with r hr using h r ⟨hr, r.property⟩

/-- At a point `t` which is not the least one and where `f` has a limit from the left, the left
value of `f` belongs to every closed set which contains the values of `f` strictly before `t`. -/
theorem _root_.IsClosed.leftLimOrPred_mem_of_forall_lt {A : Set E} (hA : IsClosed A)
    (ht : ¬ IsMin t) (hf : ∃ l, Tendsto f (𝓝[<] t) (𝓝 l)) (h : ∀ s < t, f s ∈ A) :
    leftLimOrPred f t ∈ A := by
  have : Nonempty (Iio t) := nonempty_subtype.2 (not_isMin_iff.1 ht)
  exact hA.mem_of_tendsto (tendsto_coe_Iio_leftLimOrPred hf) (.of_forall fun s ↦ h s s.property)

/-- At a point where `f` has a limit from the left, taking the left value commutes with a map which
is continuous at the left value of `f`. -/
theorem _root_.ContinuousAt.leftLimOrPred_comp [TopologicalSpace F] [T2Space F] {φ : E → F}
    (hφ : ContinuousAt φ (leftLimOrPred f t)) (hf : ∃ l, Tendsto f (𝓝[<] t) (𝓝 l)) :
    leftLimOrPred (fun s ↦ φ (f s)) t = φ (leftLimOrPred f t) := by
  by_cases ht : IsMin t
  · simp only [ht.leftLimOrPred_eq]
  · exact leftLimOrPred_eq_of_tendsto ht
      (hφ.tendsto.comp (tendsto_coe_Iio_leftLimOrPred hf))

/-- At a point where two functions have a limit from the left, taking the left value commutes with
an operation which is continuous at the pair of their left values. -/
theorem _root_.ContinuousAt.leftLimOrPred_comp₂ [TopologicalSpace F] [TopologicalSpace G]
    [T2Space G] {g : T → F} {φ : E → F → G}
    (hφ : ContinuousAt φ.uncurry (leftLimOrPred f t, leftLimOrPred g t))
    (hf : ∃ l, Tendsto f (𝓝[<] t) (𝓝 l)) (hg : ∃ l, Tendsto g (𝓝[<] t) (𝓝 l)) :
    leftLimOrPred (fun s ↦ φ (f s) (g s)) t = φ (leftLimOrPred f t) (leftLimOrPred g t) := by
  by_cases ht : IsMin t
  · simp only [ht.leftLimOrPred_eq]
  · exact leftLimOrPred_eq_of_tendsto ht (hφ.tendsto.comp
      ((tendsto_coe_Iio_leftLimOrPred hf).prodMk_nhds (tendsto_coe_Iio_leftLimOrPred hg)))

/-- The left value of a sum of functions with limits from the left is the sum of the left values. -/
theorem leftLimOrPred_add [T2Space E] [Add E] [ContinuousAdd E] {g : T → E}
    (hf : ∃ l, Tendsto f (𝓝[<] t) (𝓝 l)) (hg : ∃ l, Tendsto g (𝓝[<] t) (𝓝 l)) :
    leftLimOrPred (f + g) t = leftLimOrPred f t + leftLimOrPred g t :=
  continuous_add.continuousAt.leftLimOrPred_comp₂ hf hg

/-- The left value of a difference of functions with limits from the left is the difference of the
left values. -/
theorem leftLimOrPred_sub [T2Space E] [Sub E] [ContinuousSub E] {g : T → E}
    (hf : ∃ l, Tendsto f (𝓝[<] t) (𝓝 l)) (hg : ∃ l, Tendsto g (𝓝[<] t) (𝓝 l)) :
    leftLimOrPred (f - g) t = leftLimOrPred f t - leftLimOrPred g t :=
  continuous_sub.continuousAt.leftLimOrPred_comp₂ hf hg

/-- The left value of a multiple of a function with a limit from the left. -/
theorem leftLimOrPred_const_smul [T2Space E] {R : Type*} [SMul R E] [ContinuousConstSMul R E]
    (c : R) (hf : ∃ l, Tendsto f (𝓝[<] t) (𝓝 l)) :
    leftLimOrPred (c • f) t = c • leftLimOrPred f t :=
  (continuous_const_smul c).continuousAt.leftLimOrPred_comp hf

end Limit

/-- The left value at `t` of `f` stopped at `u` is the left value of `f` if `t ≤ u`, and `f u`
otherwise. -/
theorem leftLimOrPred_comp_min_const [TopologicalSpace E] [T1Space E] (f : T → E) (t u : T) :
    leftLimOrPred (fun s ↦ f (min s u)) t = if t ≤ u then leftLimOrPred f t else f u := by
  split_ifs with htu
  · exact EqOn.leftLimOrPred_eq fun s hs ↦ congrArg f (min_eq_left (le_trans hs htu))
  · exact leftLimOrPred_eq_of_forall_mem_Ico (not_le.1 htu)
      fun r hr ↦ congrArg f (min_eq_right hr.1)

end TauCeti

namespace Monotone

variable [Preorder E] [TopologicalSpace E] {f : T → E} {s t : T}

/-- The left value of a monotone function at `t` dominates its values strictly before `t`. -/
theorem le_leftLimOrPred [ClosedIciTopology E] (hf : Monotone f) (h : s < t) :
    f s ≤ leftLimOrPred f t := by
  by_cases hcov : ∃ r, r ⋖ t
  · obtain ⟨r, hr⟩ := hcov
    rw [hr.leftLimOrPred_eq]
    exact hf (hr.le_of_lt h)
  · let _ : TopologicalSpace T := Preorder.topology T
    have : OrderTopology T := ⟨rfl⟩
    rw [TauCeti.leftLimOrPred_of_not_covBy (not_exists.1 hcov)]
    exact TauCeti.le_leftLim_of_eventually_le <|
      eventually_of_mem (Ioc_mem_nhdsLE h) fun r hr ↦ hf hr.1.le

/-- The left value of a monotone function at `s` is at most its values from `s` on. -/
theorem leftLimOrPred_le [ClosedIicTopology E] (hf : Monotone f) (h : s ≤ t) :
    leftLimOrPred f s ≤ f t :=
  isClosed_Iic.leftLimOrPred_mem_of_forall_le fun _ hr ↦ hf (hr.trans h)

/-- The left values of a monotone function form a monotone function. -/
protected theorem leftLimOrPred [ClosedIciTopology E] [ClosedIicTopology E] (hf : Monotone f) :
    Monotone (leftLimOrPred f) := fun s t hst ↦ by
  rcases hst.eq_or_lt with rfl | hst
  · exact le_rfl
  · exact (hf.leftLimOrPred_le le_rfl).trans (hf.le_leftLimOrPred hst)

end Monotone

/-- If functions with limits from the left at `t` converge uniformly on `(-∞, t]` to a function `f`
which also has a limit from the left at `t`, then their left values at `t` converge to the left
value of `f`. -/
theorem TendstoUniformlyOn.tendsto_leftLimOrPred [TopologicalSpace T] [OrderTopology T]
    [UniformSpace E] {κ : Type*} {p : Filter κ} {H : κ → T → E} {f : T → E} {t : T}
    (h : TendstoUniformlyOn H f p (Iic t)) (hH : ∀ᶠ n in p, ∃ l, Tendsto (H n) (𝓝[<] t) (𝓝 l))
    (hf : ∃ l, Tendsto f (𝓝[<] t) (𝓝 l)) :
    Tendsto (fun n ↦ leftLimOrPred (H n) t) p (𝓝 (leftLimOrPred f t)) := by
  by_cases ht : IsMin t
  · simpa only [ht.leftLimOrPred_eq] using h.tendsto_at self_mem_Iic
  have : Nonempty (Iio t) := nonempty_subtype.2 (not_isMin_iff.1 ht)
  rw [Uniform.tendsto_nhds_right, uniformity_hasBasis_closed.tendsto_right_iff]
  rintro V ⟨hV, hVc⟩
  filter_upwards [h V hV, hH] with n hn hnl
  exact hVc.mem_of_tendsto ((TauCeti.tendsto_coe_Iio_leftLimOrPred hf).prodMk_nhds
    (TauCeti.tendsto_coe_Iio_leftLimOrPred hnl)) (.of_forall fun s ↦ hn s (le_of_lt s.property))
