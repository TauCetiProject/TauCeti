/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Rémy Degenne, Gaëtan Serré
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Topology.Instances.EReal.Lemmas
public import TauCeti.Data.EReal.Module
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Convex.Deriv
import TauCeti.Analysis.Convex.ContinuousFDeriv
import TauCeti.Analysis.Convex.ENNReal
import TauCeti.Analysis.Convex.Strong
import TauCeti.Topology.Instances.ENNReal.Dense
import TauCeti.Topology.Instances.EReal.Affine
import TauCeti.Topology.Order.Monotone.Basic

/-!
# Utilities of an e-value

An e-value is a number in `[0, ∞]` which measures the evidence against a null hypothesis. A
*utility* of an e-value is a function `U : [0, ∞] → [-∞, ∞]` which is nondecreasing, continuous,
concave, finite on `(0, ∞)`, and continuously differentiable there. The values `U 0 = -∞` and
`U ∞ = ∞` are allowed: the main example is the logarithm. The e-variables which maximize an expected
utility are characterized by a first-order condition, written with the derivative of `U`. This file
defines this derivative at all points of `[0, ∞]` and proves the inequalities behind the condition.

## Main definitions

* `TauCeti.EVarUtility`: the utilities of an e-value.
* `TauCeti.EVarUtility.real`: the real function of a utility.
* `TauCeti.EVarUtility.deriv`: the derivative, extended to `0` and `∞` by its limits.
* `TauCeti.EVarUtility.ofConcaveOn`: a utility from a continuous function on `[0, ∞]` which is given
  on `(0, ∞)` by a nondecreasing, concave and differentiable real function.

## Main statements

* `TauCeti.EVarUtility.deriv_nonneg`, `TauCeti.EVarUtility.antitone_deriv`,
  `TauCeti.EVarUtility.continuous_deriv`: the derivative is nonnegative, antitone and continuous on
  `[0, ∞]`.
* `TauCeti.EVarUtility.deriv_eq_of_hasDerivAt`: it is the only continuous function on `[0, ∞]` which
  is the derivative of the real function on `(0, ∞)`.
* `TauCeti.EVarUtility.le_add_deriv_mul_sub`: the tangent inequality
  `U x ≤ U y + U.deriv y * (x - y)`, for all `x` and `y` in `[0, ∞]` for which the two terms of
  the right side are not opposite infinities.
* `TauCeti.EVarUtility.deriv_mul_sub_add_deriv_mul_sub_nonneg`,
  `TauCeti.EVarUtility.deriv_mul_sub_add_deriv_mul_sub_pos`: the monotonicity of the derivative, as
  the sign of `U.deriv x * (y - x) + U.deriv y * (x - y)`.
* `TauCeti.EVarUtility.deriv_top_eq_zero`: if `U ∞ ≠ ∞`, for example if `U` is bounded above by a
  real number, then the derivative vanishes at `∞`.

## Provenance

Adapted from Statlib (https://github.com/stat-lib/statlib), commit
`8c95743db43600d829d675bf3f8675be65e1ef10`, Apache 2.0, Copyright (c) 2025 Rémy Degenne:
file `Statlib/EValues/Utility/Basic.lean` by Rémy Degenne and Gaëtan Serré, declarations `Utility`,
`Utility.real`, `Utility.deriv`, `Utility.antitone_deriv`, `Utility.continuous_deriv`,
`Utility.le_add_deriv_mul'`, `Utility.deriv_mul_sub_add_deriv_mul_sub_nonneg`,
`Utility.deriv_mul_sub_add_deriv_mul_sub_pos` and `Utility.deriv_top_eq_zero`. The constructor
`EVarUtility.ofConcaveOn`, the characterization `EVarUtility.deriv_eq_of_hasDerivAt` and the proofs
by density of `(0, ∞)` in `[0, ∞]` are new, and the hypotheses of the inequalities are weaker.

## References

* M. Larsson, A. Ramdas, J. Ruf, *The numeraire e-variable and reverse information projection*,
  Ann. Statist. 53 (2025), 1015–1043.
-/

public section

open Filter Set
open scoped ENNReal NNReal Topology

namespace TauCeti

/-- A utility of an e-value: a nondecreasing, continuous, concave function on `[0, ∞]` with values
in `[-∞, ∞]`, finite and continuously differentiable on `(0, ∞)`. The values `-∞` at `0` and `∞` at
`∞` are allowed. -/
structure EVarUtility where
  /-- The underlying function. -/
  toFun : ℝ≥0∞ → EReal
  /-- A utility is finite on `(0, ∞)`. -/
  finite' : ∀ x, x ≠ 0 → x ≠ ∞ → toFun x ≠ ⊥ ∧ toFun x ≠ ⊤
  /-- A utility is nondecreasing. -/
  monotone' : Monotone toFun
  /-- A utility is continuous. -/
  continuous' : Continuous toFun
  /-- A utility is concave. -/
  concaveOn' : ConcaveOn ℝ≥0 univ toFun
  /-- A utility is continuously differentiable on `(0, ∞)`. -/
  contDiffOn' : ContDiffOn ℝ 1 (fun x ↦ (toFun (ENNReal.ofReal x)).toReal) (Ioi 0)

namespace EVarUtility

instance : FunLike EVarUtility ℝ≥0∞ EReal where
  coe := toFun
  coe_injective U V h := by cases U; cases V; congr

instance : ContinuousMapClass EVarUtility ℝ≥0∞ EReal where
  map_continuous U := U.continuous'

/-- The function underlying a utility given by its fields. -/
@[simp]
theorem coe_mk (f : ℝ≥0∞ → EReal) (h₁ h₂ h₃ h₄ h₅) : ⇑(mk f h₁ h₂ h₃ h₄ h₅) = f := (rfl)

/-- Two utilities with the same values are equal. -/
@[ext]
theorem ext {U V : EVarUtility} (h : ∀ x, U x = V x) : U = V := DFunLike.ext U V h

variable (U : EVarUtility)

/-! ### The real function of a utility -/

/-- A utility is nondecreasing. -/
protected theorem monotone : Monotone U := U.monotone'

/-- A utility is continuous. -/
protected theorem continuous : Continuous U := U.continuous'

/-- A utility is concave. -/
protected theorem concaveOn : ConcaveOn ℝ≥0 univ U := U.concaveOn'

/-- A utility takes the value `-∞` at most at `0`. -/
theorem ne_bot {x : ℝ≥0∞} (hx : x ≠ 0) : U x ≠ ⊥ := by
  have h := (U.finite' (min x 1) (by simp [hx]) (by simp)).1
  exact ne_bot_of_le_ne_bot h (U.monotone (min_le_left x 1))

/-- A utility takes the value `∞` at most at `∞`. -/
theorem ne_top {x : ℝ≥0∞} (hx : x ≠ ∞) : U x ≠ ⊤ := by
  have h := (U.finite' (max x 1) (by simp) (by simp [hx])).2
  exact ne_top_of_le_ne_top h (U.monotone (le_max_left x 1))

/-- The real function of a utility `U`. Its value at `x > 0` is `U x`, as a real number. -/
def real (x : ℝ) : ℝ := (U (ENNReal.ofReal x)).toReal

/-- The definition of the real function of a utility. -/
theorem real_def (x : ℝ) : U.real x = (U (ENNReal.ofReal x)).toReal := (rfl)

/-- A utility is given on `(0, ∞)` by its real function. -/
theorem apply_ofReal {x : ℝ} (hx : 0 < x) : U (ENNReal.ofReal x) = U.real x :=
  (EReal.coe_toReal (U.ne_top (by simp)) (U.ne_bot (by simpa using hx))).symm

/-- The real function of a utility is nondecreasing on `(0, ∞)`. -/
theorem monotoneOn_real : MonotoneOn U.real (Ioi 0) := fun x hx y hy hxy ↦ by
  rw [← EReal.coe_le_coe_iff, ← U.apply_ofReal hx, ← U.apply_ofReal hy]
  exact U.monotone (ENNReal.ofReal_le_ofReal hxy)

/-- The real function of a utility is concave on `(0, ∞)`. -/
theorem concaveOn_real : ConcaveOn ℝ (Ioi 0) U.real :=
  (U.continuous.concaveOn_ennreal_ereal_iff fun _ ↦ U.apply_ofReal).1 U.concaveOn

/-- The real function of a utility is continuously differentiable on `(0, ∞)`. -/
theorem contDiffOn_real : ContDiffOn ℝ 1 U.real (Ioi 0) := U.contDiffOn'

/-- The real function of a utility is differentiable on `(0, ∞)`. -/
theorem differentiableAt_real {x : ℝ} (hx : 0 < x) : DifferentiableAt ℝ U.real x :=
  (U.contDiffOn_real.differentiableOn one_ne_zero).differentiableAt (Ioi_mem_nhds hx)

/-- The derivative of the real function of a utility is nonnegative on `(0, ∞)`. -/
theorem deriv_real_nonneg {x : ℝ} (hx : 0 < x) : 0 ≤ _root_.deriv U.real x := by
  rw [← derivWithin_of_mem_nhds (Ioi_mem_nhds hx)]
  exact U.monotoneOn_real.derivWithin_nonneg

/-- The derivative of the real function of a utility is antitone on `(0, ∞)`. -/
theorem antitoneOn_deriv_real : AntitoneOn (_root_.deriv U.real) (Ioi 0) :=
  U.concaveOn_real.antitoneOn_deriv fun _ ↦ U.differentiableAt_real

/-- The tangent inequality for the real function of a utility. -/
theorem real_le_add_deriv_mul_sub {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    U.real x ≤ U.real y + _root_.deriv U.real y * (x - y) := by
  have h := U.concaveOn_real.le_add_of_hasFDerivWithinAt hy hx
    (U.differentiableAt_real hy).hasDerivAt.hasFDerivAt.hasFDerivWithinAt
  simpa [mul_comm] using h

/-- The utility given by a continuous function `f` on `[0, ∞]` and a nondecreasing, concave and
differentiable real function `g` on `(0, ∞)`, if `f` and `g` are equal on `(0, ∞)`. The derivative
of `g` is continuous, since `g` is concave. -/
def ofConcaveOn (f : ℝ≥0∞ → EReal) (g : ℝ → ℝ) (hf : Continuous f)
    (hfg : ∀ x, 0 < x → f (ENNReal.ofReal x) = g x) (hg_mono : MonotoneOn g (Ioi 0))
    (hg_concave : ConcaveOn ℝ (Ioi 0) g) (hg_diff : DifferentiableOn ℝ g (Ioi 0)) :
    EVarUtility where
  toFun := f
  finite' x h0 htop := by
    rw [← ENNReal.ofReal_toReal htop, hfg _ (ENNReal.toReal_pos h0 htop)]
    simp
  monotone' := by
    refine ENNReal.dense_image_ofReal_Ioi.monotone_of_continuous hf ?_
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hxy
    rw [hfg x hx, hfg y hy, EReal.coe_le_coe_iff]
    exact hg_mono hx hy ((ENNReal.ofReal_le_ofReal_iff (le_of_lt hy)).1 hxy)
  continuous' := hf
  concaveOn' := (hf.concaveOn_ennreal_ereal_iff hfg).2 hg_concave
  contDiffOn' := by
    have h : ContDiffOn ℝ (0 + 1) (-g) (Ioi 0) :=
      (contDiffOn_succ_iff_fderiv_of_isOpen isOpen_Ioi).2 ⟨hg_diff.neg, by simp,
        contDiffOn_zero.2 (hg_concave.neg.continuousOn_fderiv isOpen_Ioi hg_diff.neg)⟩
    rw [zero_add] at h
    exact h.neg.congr fun x hx ↦ by simp [hfg x hx]

section ofConcaveOn

variable {f : ℝ≥0∞ → EReal} {g : ℝ → ℝ} (hf : Continuous f)
  (hfg : ∀ x, 0 < x → f (ENNReal.ofReal x) = g x) (hg_mono : MonotoneOn g (Ioi 0))
  (hg_concave : ConcaveOn ℝ (Ioi 0) g) (hg_diff : DifferentiableOn ℝ g (Ioi 0))

/-- The values of the utility `EVarUtility.ofConcaveOn f g`. -/
@[simp]
theorem ofConcaveOn_apply (x : ℝ≥0∞) :
    ofConcaveOn f g hf hfg hg_mono hg_concave hg_diff x = f x := (rfl)

/-- The real function of the utility `EVarUtility.ofConcaveOn f g` is `g` on `(0, ∞)`. -/
theorem real_ofConcaveOn {x : ℝ} (hx : 0 < x) :
    (ofConcaveOn f g hf hfg hg_mono hg_concave hg_diff).real x = g x := by
  simp [real_def, hfg x hx]

end ofConcaveOn

/-! ### The derivative -/

/-- The derivative of a utility, with values in `[-∞, ∞]`. At `0` and at `∞` it is the limit of the
derivative at the points of `(0, ∞)`. -/
protected noncomputable def deriv (x : ℝ≥0∞) : EReal :=
  if x = 0 then limsup (fun y ↦ ((_root_.deriv U.real y : ℝ) : EReal)) (𝓝[>] 0)
  else if x = ∞ then limsup (fun y ↦ ((_root_.deriv U.real y : ℝ) : EReal)) atTop
  else ((_root_.deriv U.real x.toReal : ℝ) : EReal)

/-- The derivative of a utility on `(0, ∞)` is the derivative of its real function. -/
theorem deriv_ofReal {x : ℝ} (hx : 0 < x) :
    U.deriv (ENNReal.ofReal x) = _root_.deriv U.real x := by
  simp [EVarUtility.deriv, hx, hx.le]

/-- The derivative of a utility at `0` is the right limit of the derivative of its real function. -/
theorem tendsto_deriv_real_nhdsGT_zero :
    Tendsto (fun x ↦ ((_root_.deriv U.real x : ℝ) : EReal)) (𝓝[>] 0) (𝓝 (U.deriv 0)) := by
  have h : AntitoneOn (fun x ↦ ((_root_.deriv U.real x : ℝ) : EReal)) (Ioi 0) :=
    fun x hx y hy hxy ↦ EReal.coe_le_coe_iff.2 (U.antitoneOn_deriv_real hx hy hxy)
  have h' := h.tendsto_nhdsGT (OrderTop.bddAbove _)
  rwa [EVarUtility.deriv, ite_eq_left rfl, h'.limsup_eq]

/-- The derivative of a utility at `∞` is the limit at `∞` of the derivative of its real
function. -/
theorem tendsto_deriv_real_atTop :
    Tendsto (fun x ↦ ((_root_.deriv U.real x : ℝ) : EReal)) atTop (𝓝 (U.deriv ∞)) := by
  have h : Antitone fun x : Ioi (0 : ℝ) ↦ ((_root_.deriv U.real x : ℝ) : EReal) :=
    EReal.coe_strictMono.monotone.comp_antitone fun x y hxy ↦
      U.antitoneOn_deriv_real x.property y.property hxy
  have h' := (tendsto_comp_val_Ioi_atTop (f := fun x ↦ ((_root_.deriv U.real x : ℝ) : EReal))).1
    (tendsto_atTop_iInf h)
  rwa [EVarUtility.deriv, ite_eq_right ENNReal.top_ne_zero, ite_eq_left rfl, h'.limsup_eq]

/-- The derivative of a utility is continuous on `[0, ∞]`. -/
@[fun_prop]
theorem continuous_deriv : Continuous U.deriv := by
  have hcongr {x : ℝ≥0∞} (h0 : x ≠ 0) (htop : x ≠ ∞) :
      ((_root_.deriv U.real x.toReal : ℝ) : EReal) = U.deriv x := by
    rw [← U.deriv_ofReal (ENNReal.toReal_pos h0 htop), ENNReal.ofReal_toReal htop]
  refine continuous_iff_continuousAt.2 fun x ↦ ?_
  rcases eq_or_ne x 0 with rfl | h0
  · have htop : ∀ᶠ y : ℝ≥0∞ in 𝓝[≠] 0, y ≠ ∞ :=
      eventually_nhdsWithin_of_eventually_nhds (isOpen_ne.mem_nhds ENNReal.zero_ne_top)
    have hreal : Tendsto ENNReal.toReal (𝓝[≠] 0) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨by simpa only [ENNReal.toReal_zero] using
        (ENNReal.tendsto_toReal ENNReal.zero_ne_top).mono_left nhdsWithin_le_nhds, ?_⟩
      filter_upwards [self_mem_nhdsWithin, htop] with y hy hy' using ENNReal.toReal_pos hy hy'
    refine continuousAt_iff_punctured_nhds.2 <|
      (U.tendsto_deriv_real_nhdsGT_zero.comp hreal).congr' ?_
    filter_upwards [self_mem_nhdsWithin, htop] with y hy hy' using hcongr hy hy'
  rcases eq_or_ne x ∞ with rfl | htop
  · have h0 : ∀ᶠ y : ℝ≥0∞ in 𝓝[≠] ∞, y ≠ 0 :=
      eventually_nhdsWithin_of_eventually_nhds (isOpen_ne.mem_nhds ENNReal.top_ne_zero)
    have hcoe : Tendsto ((↑) : ℝ≥0∞ → EReal) (𝓝[≠] ∞) (𝓝[≠] ⊤) :=
      tendsto_nhdsWithin_iff.2 ⟨by simpa only [EReal.coe_ennreal_top] using
        (continuous_coe_ennreal_ereal.tendsto ∞).mono_left nhdsWithin_le_nhds,
        eventually_nhdsWithin_of_forall fun y hy ↦ by simpa using hy⟩
    refine continuousAt_iff_punctured_nhds.2 <| (U.tendsto_deriv_real_atTop.comp
      (EReal.tendsto_toReal_atTop.comp hcoe)).congr' ?_
    filter_upwards [self_mem_nhdsWithin, h0] with y hy hy'
    simpa using hcongr hy' hy
  · have hpos := ENNReal.toReal_pos h0 htop
    have h := (U.contDiffOn_real.continuousOn_deriv_of_isOpen isOpen_Ioi le_rfl).continuousAt
      (Ioi_mem_nhds hpos)
    have h' := (continuous_coe_real_ereal.tendsto _).comp
      (h.tendsto.comp (ENNReal.tendsto_toReal htop))
    rw [ContinuousAt, ← hcongr h0 htop]
    refine h'.congr' ?_
    filter_upwards [isOpen_ne.mem_nhds h0, isOpen_ne.mem_nhds htop] with y hy hy'
      using hcongr hy hy'

/-- To compute the derivative of a utility given by a real function `g` on `(0, ∞)`, differentiate
`g` there and extend the result to a continuous function on `[0, ∞]`. -/
theorem deriv_eq_of_hasDerivAt {d : ℝ≥0∞ → EReal} {g g' : ℝ → ℝ} (hd : Continuous d)
    (hg : ∀ x, 0 < x → U (ENNReal.ofReal x) = g x) (hg' : ∀ x, 0 < x → HasDerivAt g (g' x) x)
    (hdg : ∀ x, 0 < x → d (ENNReal.ofReal x) = g' x) : U.deriv = d := by
  refine U.continuous_deriv.ext_on ENNReal.dense_image_ofReal_Ioi hd ?_
  rintro _ ⟨x, hx, rfl⟩
  have heq : U.real =ᶠ[𝓝 x] g := by
    filter_upwards [Ioi_mem_nhds hx] with y hy
    rw [real_def, hg y hy, EReal.toReal_coe]
  rw [U.deriv_ofReal hx, heq.deriv_eq, (hg' x hx).deriv, hdg x hx]

/-- The derivative of a utility is antitone on `[0, ∞]`. -/
theorem antitone_deriv : Antitone U.deriv := by
  refine ENNReal.dense_image_ofReal_Ioi.antitone_of_continuous U.continuous_deriv ?_
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hxy
  rw [U.deriv_ofReal hx, U.deriv_ofReal hy, EReal.coe_le_coe_iff]
  exact U.antitoneOn_deriv_real hx hy ((ENNReal.ofReal_le_ofReal_iff (le_of_lt hy)).1 hxy)

/-- The derivative of a utility is nonnegative on `[0, ∞]`. -/
theorem deriv_nonneg (x : ℝ≥0∞) : 0 ≤ U.deriv x := by
  refine (ge_of_tendsto U.tendsto_deriv_real_atTop ?_).trans (U.antitone_deriv le_top)
  filter_upwards [eventually_gt_atTop 0] with y hy
  exact EReal.coe_nonneg.2 (U.deriv_real_nonneg hy)

/-- The derivative of a utility is not `-∞`. -/
@[simp]
theorem deriv_ne_bot (x : ℝ≥0∞) : U.deriv x ≠ ⊥ :=
  (EReal.bot_lt_zero.trans_le (U.deriv_nonneg x)).ne'

/-- The derivative of a utility takes the value `∞` at most at `0`. -/
theorem deriv_ne_top {x : ℝ≥0∞} (hx : x ≠ 0) : U.deriv x ≠ ⊤ := by
  have hpos : 0 < min x 1 := by simpa [pos_iff_ne_zero] using hx
  have htop : min x 1 ≠ ∞ := by simp
  refine ne_top_of_le_ne_top ?_ (U.antitone_deriv (min_le_left x 1))
  rw [← ENNReal.ofReal_toReal htop, U.deriv_ofReal (ENNReal.toReal_pos hpos.ne' htop)]
  exact EReal.coe_ne_top _

/-- If the derivative of a utility is strictly antitone on `(0, ∞)`, it is so on `[0, ∞]`. -/
theorem strictAnti_deriv (hU : StrictAntiOn U.deriv (Ioo 0 ∞)) : StrictAnti U.deriv := by
  have hd : Dense (Ioo (0 : ℝ≥0∞) ∞) := by
    rw [dense_iff_closure_eq, closure_Ioo ENNReal.zero_ne_top]
    exact Icc_bot_top
  exact hd.strictMono_of_monotone (β := ERealᵒᵈ) U.antitone_deriv.dual_right hU.dual_right

/-- If a utility is finite at `∞`, for example if it is bounded above by a real number, then its
derivative vanishes at `∞`. -/
theorem deriv_top_eq_zero (h : U ∞ ≠ ⊤) : U.deriv ∞ = 0 := by
  by_contra hne
  have hpos : 0 < U.deriv ∞ := (U.deriv_nonneg ∞).lt_of_ne' hne
  obtain ⟨d, hd⟩ : ∃ d : ℝ, (d : EReal) = U.deriv ∞ :=
    ⟨_, EReal.coe_toReal (U.deriv_ne_top ENNReal.top_ne_zero) (U.deriv_ne_bot ∞)⟩
  obtain ⟨b, hb⟩ : ∃ b : ℝ, (b : EReal) = U ∞ :=
    ⟨_, EReal.coe_toReal h (U.ne_bot ENNReal.top_ne_zero)⟩
  have hd0 : 0 < d := by rwa [← hd, EReal.coe_pos] at hpos
  have hreal {x : ℝ} (hx : 0 < x) : U.real x ≤ b := by
    rw [← EReal.coe_le_coe_iff, hb, ← U.apply_ofReal hx]
    exact U.monotone le_top
  -- The slope of the tangent at `y` is at least `d`, so `U y - U 1 ≥ d (y - 1)` is unbounded.
  have hc : 0 ≤ (b - U.real 1) / d := div_nonneg (sub_nonneg.2 (hreal one_pos)) hd0.le
  have hy : 0 < 2 + (b - U.real 1) / d := by positivity
  have hdy : d ≤ _root_.deriv U.real (2 + (b - U.real 1) / d) := by
    rw [← EReal.coe_le_coe_iff, hd, ← U.deriv_ofReal hy]
    exact U.antitone_deriv le_top
  have htan := U.real_le_add_deriv_mul_sub one_pos hy
  have hmul := mul_le_mul_of_nonneg_right hdy (by linarith : 0 ≤ 1 + (b - U.real 1) / d)
  have hcancel : d * ((b - U.real 1) / d) = b - U.real 1 := mul_div_cancel₀ _ hd0.ne'
  linarith [hreal hy]

/-! ### The tangent inequality -/

/-- An inequality between a utility and an affine function on `(0, ∞)` holds on `[0, ∞]`. -/
private theorem le_coe_add_coe_mul_sub {a d y : ℝ}
    (h : ∀ x, 0 < x → U.real x ≤ a + d * (x - y)) (x : ℝ≥0∞) :
    U x ≤ a + d * ((x : EReal) - y) := by
  have hcont : Continuous fun x : ℝ≥0∞ ↦ (a : EReal) + d * ((x : EReal) - y) := by
    simp only [sub_eq_add_neg, ← EReal.coe_neg, add_comm (a : EReal)]
    exact (EReal.continuous_add_coe a).comp <| (EReal.continuous_coe_mul d).comp <|
      (EReal.continuous_add_coe (-y)).comp continuous_coe_ennreal_ereal
  refine le_on_closure (s := ENNReal.ofReal '' Ioi 0) ?_ U.continuous.continuousOn
    hcont.continuousOn (ENNReal.dense_image_ofReal_Ioi x)
  rintro _ ⟨x, hx, rfl⟩
  rw [U.apply_ofReal hx, EReal.coe_ennreal_ofReal, max_eq_left (le_of_lt hx)]
  exact_mod_cast h x hx

/-- The tangent inequality at a point of `(0, ∞)`. The point `x` may be infinite. -/
theorem le_add_deriv_mul_sub_of_ne {x y : ℝ≥0∞} (h0 : y ≠ 0) (htop : y ≠ ∞) :
    U x ≤ U y + U.deriv y * ((x : EReal) - y) := by
  have hy := ENNReal.toReal_pos h0 htop
  rw [← ENNReal.ofReal_toReal htop, U.apply_ofReal hy, U.deriv_ofReal hy, EReal.coe_ennreal_ofReal,
    max_eq_left hy.le]
  exact U.le_coe_add_coe_mul_sub (fun x hx ↦ U.real_le_add_deriv_mul_sub hx hy) x

/-- The tangent inequality at `0` for points of `(0, ∞)`, if the derivative at `0` is finite. -/
private theorem apply_ofReal_le_add_deriv_zero_mul (h : U.deriv 0 ≠ ⊤) {x : ℝ} (hx : 0 < x) :
    U (ENNReal.ofReal x) ≤ U 0 + U.deriv 0 * (x : EReal) := by
  obtain ⟨d, hd⟩ : ∃ d : ℝ, (d : EReal) = U.deriv 0 :=
    ⟨_, EReal.coe_toReal h (U.deriv_ne_bot 0)⟩
  have hU : Tendsto (fun y : ℝ ↦ U (ENNReal.ofReal y)) (𝓝[>] 0) (𝓝 (U 0)) := by
    have := (U.continuous.comp ENNReal.continuous_ofReal).tendsto 0
    simp only [Function.comp_apply, ENNReal.ofReal_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  have hsub : Tendsto (fun y : ℝ ↦ ((x - y : ℝ) : EReal)) (𝓝[>] 0) (𝓝 (x : EReal)) := by
    have : Continuous fun y : ℝ ↦ ((x - y : ℝ) : EReal) :=
      continuous_coe_real_ereal.comp (by fun_prop)
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  have hmul : Tendsto (fun y : ℝ ↦ ((_root_.deriv U.real y : ℝ) : EReal) * ((x - y : ℝ) : EReal))
      (𝓝[>] 0) (𝓝 (U.deriv 0 * x)) :=
    EReal.Tendsto.mul U.tendsto_deriv_real_nhdsGT_zero hsub (.inr (EReal.coe_ne_bot x))
      (.inr (EReal.coe_ne_top x)) (.inl (U.deriv_ne_bot 0)) (.inl h)
  have hreal : U.deriv 0 * x = ((d * x : ℝ) : EReal) := by rw [← hd, EReal.coe_mul]
  refine ge_of_tendsto ((EReal.continuousAt_add (p := (U 0, U.deriv 0 * x))
    (.inr (hreal ▸ EReal.coe_ne_bot _)) (.inr (hreal ▸ EReal.coe_ne_top _))).tendsto.comp
      (hU.prodMk_nhds hmul)) ?_
  filter_upwards [self_mem_nhdsWithin] with y hy
  simp only [Function.comp_apply]
  rw [U.apply_ofReal hx, U.apply_ofReal hy]
  exact_mod_cast U.real_le_add_deriv_mul_sub hx hy

/-- If the derivative of a utility is finite at `0`, then so is the utility. -/
theorem apply_zero_ne_bot (h : U.deriv 0 ≠ ⊤) : U 0 ≠ ⊥ := fun h0 ↦ by
  have := U.apply_ofReal_le_add_deriv_zero_mul h one_pos
  rw [h0, EReal.bot_add, le_bot_iff] at this
  exact U.ne_bot (by simp) this

/-- **The tangent inequality** for a utility. The point `y` where the tangent is taken and the
point `x` are arbitrary in `[0, ∞]`. The two hypotheses say that the terms `U y` and
`U.deriv y * (x - y)` are not opposite infinities. They cannot be dropped: for the logarithm and
`y = 0 < x`, the right side is `-∞ + ∞ = -∞`. The difference `x - y` and the product are not
restricted, and have their values in `EReal`: `∞ - ∞ = -∞` and `0 * (-∞) = 0`. -/
theorem le_add_deriv_mul_sub {x y : ℝ≥0∞}
    (h₁ : U y ≠ ⊥ ∨ U.deriv y * ((x : EReal) - y) ≠ ⊤)
    (h₂ : U y ≠ ⊤ ∨ U.deriv y * ((x : EReal) - y) ≠ ⊥) :
    U x ≤ U y + U.deriv y * ((x : EReal) - y) := by
  rcases eq_or_ne y ∞ with rfl | htop
  · have hd : U.deriv ∞ = 0 := by
      by_contra hne
      have hbot : U.deriv ∞ * ((x : EReal) - (∞ : ℝ≥0∞)) = ⊥ := by
        rw [EReal.coe_ennreal_top, EReal.sub_top,
          EReal.mul_bot_of_pos ((U.deriv_nonneg ∞).lt_of_ne' hne)]
      exact hne (U.deriv_top_eq_zero (h₂.resolve_right (not_not.2 hbot)))
    simpa [hd] using U.monotone le_top
  rcases eq_or_ne y 0 with rfl | h0
  · rcases eq_or_ne x 0 with rfl | hx
    · simp
    simp only [EReal.coe_ennreal_zero, sub_zero] at h₁ ⊢
    by_cases hd : U.deriv 0 = ⊤
    · have hmul : U.deriv 0 * (x : EReal) = ⊤ := by
        rw [hd, EReal.top_mul_of_pos (EReal.coe_ennreal_pos.2 (pos_iff_ne_zero.2 hx))]
      rw [hmul, EReal.add_top_of_ne_bot (h₁.resolve_right (not_not.2 hmul))]
      exact le_top
    · have hU := U.apply_zero_ne_bot hd
      rw [← EReal.coe_toReal hd (U.deriv_ne_bot 0),
        ← EReal.coe_toReal (U.ne_top ENNReal.zero_ne_top) hU]
      simpa using U.le_coe_add_coe_mul_sub (a := (U 0).toReal) (d := (U.deriv 0).toReal) (y := 0)
        (fun z hz ↦ by
          have := U.apply_ofReal_le_add_deriv_zero_mul hd hz
          rw [U.apply_ofReal hz, ← EReal.coe_toReal hd (U.deriv_ne_bot 0),
            ← EReal.coe_toReal (U.ne_top ENNReal.zero_ne_top) hU] at this
          rw [sub_zero]
          exact_mod_cast this) x
  · exact U.le_add_deriv_mul_sub_of_ne h0 htop

/-! ### Monotonicity of the derivative -/

/-- The monotonicity of the derivative for `x < y`, with the case of equality. -/
private theorem deriv_mul_sub_add_deriv_mul_sub_of_lt {x y : ℝ≥0∞} (hxy : x < y)
    (h : U.deriv y * ((x : EReal) - y) ≠ ⊥) :
    0 ≤ U.deriv x * ((y : EReal) - x) + U.deriv y * ((x : EReal) - y) ∧
      (U.deriv x ≠ U.deriv y →
        0 < U.deriv x * ((y : EReal) - x) + U.deriv y * ((x : EReal) - y)) := by
  have hanti := U.antitone_deriv hxy.le
  have hx : x ≠ ∞ := hxy.ne_top
  rcases eq_or_ne y ∞ with rfl | hy
  · have hd : U.deriv ∞ = 0 := by
      by_contra hne
      exact h (by rw [EReal.coe_ennreal_top, EReal.sub_top,
        EReal.mul_bot_of_pos ((U.deriv_nonneg ∞).lt_of_ne' hne)])
    rw [hd, zero_mul, add_zero, EReal.coe_ennreal_top, EReal.top_sub (by simpa using hx)]
    refine ⟨mul_nonneg (U.deriv_nonneg x) le_top, fun hne ↦ ?_⟩
    rw [EReal.mul_top_of_pos ((U.deriv_nonneg x).lt_of_ne' hne)]
    exact EReal.zero_lt_top
  have hy0 : y ≠ 0 := hxy.ne_bot
  have hreal : x.toReal < y.toReal := (ENNReal.toReal_lt_toReal hx hy).2 hxy
  obtain ⟨b, hb⟩ : ∃ b : ℝ, U.deriv y = b :=
    ⟨_, (EReal.coe_toReal (U.deriv_ne_top hy0) (U.deriv_ne_bot y)).symm⟩
  rw [hb] at hanti ⊢
  rw [← EReal.coe_ennreal_toReal hx, ← EReal.coe_ennreal_toReal hy, ← EReal.coe_sub,
    ← EReal.coe_sub, ← EReal.coe_mul b]
  by_cases hd : U.deriv x = ⊤
  · rw [hd, EReal.top_mul_coe_of_pos (sub_pos.2 hreal), EReal.top_add_coe]
    exact ⟨le_top, fun _ ↦ EReal.zero_lt_top⟩
  obtain ⟨a, ha⟩ : ∃ a : ℝ, U.deriv x = a := ⟨_, (EReal.coe_toReal hd (U.deriv_ne_bot x)).symm⟩
  rw [ha] at hanti ⊢
  norm_cast at hanti ⊢
  exact ⟨by nlinarith, fun hne ↦ by nlinarith [lt_of_le_of_ne hanti (Ne.symm hne)]⟩

/-- **Monotonicity of the derivative** of a utility:
`0 ≤ U'(x) (y - x) + U'(y) (x - y)` for all `x` and `y` in `[0, ∞]` for which no term is `-∞`. If a
term is `-∞`, then so is the sum. -/
theorem deriv_mul_sub_add_deriv_mul_sub_nonneg {x y : ℝ≥0∞}
    (hx : U.deriv x * ((y : EReal) - x) ≠ ⊥) (hy : U.deriv y * ((x : EReal) - y) ≠ ⊥) :
    0 ≤ U.deriv x * ((y : EReal) - x) + U.deriv y * ((x : EReal) - y) := by
  rcases lt_trichotomy x y with hxy | rfl | hxy
  · exact (U.deriv_mul_sub_add_deriv_mul_sub_of_lt hxy hy).1
  · suffices U.deriv x * ((x : EReal) - x) = 0 by simp [this]
    rcases eq_or_ne x ∞ with rfl | htop
    · by_contra hne
      have hpos := (U.deriv_nonneg ∞).lt_of_ne' (left_ne_zero_of_mul hne)
      exact hx (by rw [EReal.coe_ennreal_top, EReal.sub_top, EReal.mul_bot_of_pos hpos])
    · rw [EReal.sub_self (by simpa using htop) (EReal.coe_ennreal_ne_bot x), mul_zero]
  · rw [add_comm]
    exact (U.deriv_mul_sub_add_deriv_mul_sub_of_lt hxy hx).1

/-- **Strict monotonicity of the derivative** of a utility:
`0 < U'(x) (y - x) + U'(y) (x - y)` if `U'(x) ≠ U'(y)` and no term is `-∞`. The derivatives are
different for `x ≠ y` if the derivative is strictly antitone, see
`TauCeti.EVarUtility.strictAnti_deriv`. -/
theorem deriv_mul_sub_add_deriv_mul_sub_pos {x y : ℝ≥0∞} (hne : U.deriv x ≠ U.deriv y)
    (hx : U.deriv x * ((y : EReal) - x) ≠ ⊥) (hy : U.deriv y * ((x : EReal) - y) ≠ ⊥) :
    0 < U.deriv x * ((y : EReal) - x) + U.deriv y * ((x : EReal) - y) := by
  rcases lt_trichotomy x y with hxy | rfl | hxy
  · exact (U.deriv_mul_sub_add_deriv_mul_sub_of_lt hxy hy).2 hne
  · exact absurd rfl hne
  · rw [add_comm]
    exact (U.deriv_mul_sub_add_deriv_mul_sub_of_lt hxy hx).2 hne.symm

end EVarUtility

end TauCeti
