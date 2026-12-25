/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.VectorBundle.ContinuousAlternatingMap
public import Mathlib.Topology.VectorBundle.Riemannian
public import Mathlib.Analysis.Normed.Module.Alternating.Basic

/-!
# Continuity of the comass of a continuous form

Let `V` be a vector bundle with a continuous Riemannian metric, and let `α` be a continuous section
of the bundle of alternating forms on `V` with values in a normed space `G`. The operator norm
`‖α x‖`, for the norm of the fibre `V x`, is the comass of `α x` when `G = ℝ`. It is a continuous
function of `x`.

Near a point `x`, the trivialization at `x` identifies `V y` with `V x` up to a factor arbitrarily
close to one in norm, so `‖α y‖` is close to the norm of the pullback of `α y` to `V x`, which
depends continuously on `y` in a fixed normed space.

## Main results

* `ContinuousAt.norm_continuousAlternatingMap`, `Continuous.norm_continuousAlternatingMap`: the
  operator norm of a continuous section of the bundle of alternating forms is continuous.
-/

public section

open Bundle Filter Set Topology

/-- A strict inequality survives multiplication by a power of a factor close to one. -/
private theorem exists_one_lt_mul_pow_lt {a b : ℝ} (hab : a < b) (n : ℕ) :
    ∃ r : ℝ, 1 < r ∧ a * r ^ n < b := by
  have h : Tendsto (fun r : ℝ ↦ a * r ^ n) (𝓝[>] 1) (𝓝 a) := by
    have h : Continuous fun r : ℝ ↦ a * r ^ n := by fun_prop
    simpa using (h.tendsto 1).mono_left nhdsWithin_le_nhds
  obtain ⟨r, hr, hr₁⟩ := ((h.eventually (gt_mem_nhds hab)).and self_mem_nhdsWithin).exists
  exact ⟨r, hr₁, hr⟩

variable {B F G ι : Type*} [TopologicalSpace B] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [Fintype ι]
  {V : B → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, NormedAddCommGroup (V x)]
  [∀ x, InnerProductSpace ℝ (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
  [IsContinuousRiemannianBundle F V]

/-- For a continuous Riemannian metric, the operator norm of a section of the bundle of alternating
forms is continuous at each point where the section is. -/
theorem ContinuousAt.norm_continuousAlternatingMap {α : ∀ x, V x [⋀^ι]→L[ℝ] G} {x : B}
    (hα : ContinuousAt (fun y ↦ TotalSpace.mk' (F [⋀^ι]→L[ℝ] G)
      (E := fun y ↦ V y [⋀^ι]→L[ℝ] Trivial B G y) y (α y)) x) :
    ContinuousAt (fun y ↦ ‖α y‖) x := by
  let e := trivializationAt F V x
  -- The pullback of `α y` to the fibre at `x`.
  let β (y : B) : V x [⋀^ι]→L[ℝ] G :=
    ((α y).compContinuousLinearMap (e.symmL ℝ y)).compContinuousLinearMap
      (e.continuousLinearMapAt ℝ x)
  have hβ : ContinuousAt β x := by
    have h := ((FiberBundle.continuousAt_totalSpace _ _).1 hα).2
    have h' : ContinuousAt (fun y ↦ (α y).compContinuousLinearMap (e.symmL ℝ y)) x := by
      refine h.congr (.of_forall fun y ↦ ?_)
      ext v
      simp [FiberBundle.trivializationAt_continuousAlternatingMap_apply,
        ContinuousAlternatingMap.inCoordinates, e, Function.comp_def]
    exact (ContinuousAlternatingMap.compContinuousLinearMapCLM
      (e.continuousLinearMapAt ℝ x)).continuous.continuousAt.comp h'
  have hx : x ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' x
  have hβα {y : B} : ‖β y‖ ≤ ‖α y‖ * ‖e.symmL ℝ y ∘L e.continuousLinearMapAt ℝ x‖ ^
      Fintype.card ι :=
    (α y).norm_compContinuousLinearMap_le (e.symmL ℝ y ∘L e.continuousLinearMapAt ℝ x)
  have hαβ {y : B} (hy : y ∈ e.baseSet) : ‖α y‖ ≤ ‖β y‖ *
      ‖e.symmL ℝ x ∘L e.continuousLinearMapAt ℝ y‖ ^ Fintype.card ι := by
    have : α y = (β y).compContinuousLinearMap (e.symmL ℝ x ∘L e.continuousLinearMapAt ℝ y) := by
      ext v
      simp only [β, ContinuousAlternatingMap.compContinuousLinearMap_apply, Function.comp_def,
        ContinuousLinearMap.comp_apply, e.continuousLinearMapAt_symmL hx,
        e.symmL_continuousLinearMapAt hy]
    calc ‖α y‖ = ‖(β y).compContinuousLinearMap (e.symmL ℝ x ∘L e.continuousLinearMapAt ℝ y)‖ :=
          congrArg (fun a : V y [⋀^ι]→L[ℝ] G ↦ ‖a‖) this
      _ ≤ _ := (β y).norm_compContinuousLinearMap_le _
  have hβx : ‖β x‖ = ‖α x‖ := by
    refine congrArg (fun a : V x [⋀^ι]→L[ℝ] G ↦ ‖a‖) ?_
    ext v
    simp only [β, ContinuousAlternatingMap.compContinuousLinearMap_apply, Function.comp_def,
      e.symmL_continuousLinearMapAt hx]
  have hlim : Tendsto (fun y ↦ ‖β y‖) (𝓝 x) (𝓝 ‖α x‖) := hβx ▸ hβ.norm
  refine tendsto_order.2 ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · obtain ⟨r, hr, har⟩ := exists_one_lt_mul_pow_lt ha (Fintype.card ι)
    filter_upwards [hlim.eventually (lt_mem_nhds har),
      eventually_norm_symmL_trivializationAt_comp_self_lt F V x hr] with y hy hyr
    have : a * r ^ Fintype.card ι < ‖α y‖ * r ^ Fintype.card ι :=
      hy.trans_le (hβα.trans (by gcongr))
    exact lt_of_mul_lt_mul_right this (by positivity)
  · obtain ⟨r, hr, hbr⟩ := exists_one_lt_mul_pow_lt hb (Fintype.card ι)
    filter_upwards [(hlim.mul_const (r ^ Fintype.card ι)).eventually (gt_mem_nhds hbr),
      eventually_norm_symmL_trivializationAt_self_comp_lt F V x hr,
      e.open_baseSet.mem_nhds hx] with y hy hyr hye
    exact ((hαβ hye).trans (by gcongr)).trans_lt hy

/-- **The comass of a continuous form is continuous.** For a continuous Riemannian metric, the
operator norm of a continuous section of the bundle of alternating forms is a continuous
function. -/
theorem Continuous.norm_continuousAlternatingMap {α : ∀ x, V x [⋀^ι]→L[ℝ] G}
    (hα : Continuous fun y ↦ TotalSpace.mk' (F [⋀^ι]→L[ℝ] G)
      (E := fun y ↦ V y [⋀^ι]→L[ℝ] Trivial B G y) y (α y)) :
    Continuous fun y ↦ ‖α y‖ :=
  continuous_iff_continuousAt.2 fun _ ↦ hα.continuousAt.norm_continuousAlternatingMap
