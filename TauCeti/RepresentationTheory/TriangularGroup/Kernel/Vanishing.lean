/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.TriangularGroup.Kernel
import TauCeti.Algebra.Ring.Int.Units
import TauCeti.Analysis.SpecialFunctions.Integrability.Cpow
import TauCeti.MeasureTheory.Integral.Bochner.Basic

/-!
# Vanishing of triangular group kernels

Write `K_{εη}(w, z; g)` for the Mellin kernel `TauCeti.triangularKernel` with parameters `σ, ω`
and signs `ε, η` at `g = (a, b, d, τ)`. A divergent integral gives zero by convention.
The differential relations use `g_1(x) = (x, x²/2, x, 0)`
(`TauCeti.TriangularGroup.equalTranslationModulation`).

## Main results

* `TauCeti.triangularKernel_of_re_nonpos` gives zero for `η a > 0` and `Re w ≤ 0`.
* `TauCeti.triangularKernel_of_one_le_re` gives zero for `ε a < 0` and `Re z ≥ 1`.
* `TauCeti.triangularKernel_self_of_pos` gives zero for equal signs and `Re σ · ε d > 0`.

At `g_1(x)` with `η = 1`, the following conditions suffice for vanishing.

* `TauCeti.triangularKernel_equalTranslationModulation_of_re_nonpos` uses `x ≥ 0` and `Re w ≤ 0`.
* `TauCeti.triangularKernel_neg_one_one_equalTranslationModulation_of_one_le_re` uses `ε = -1`
  and `Re z ≥ 1`.
* `TauCeti.triangularKernel_equalTranslationModulation_of_nonpos` uses `x ≤ 0` and `Re σ < 0`.
-/

public section

open Complex Filter MeasureTheory Set Topology

namespace TauCeti

open TriangularGroup

variable {w z σ : ℂ} {ε η : ℤˣ} {g : TriangularGroup} {x : ℝ}

/-- If `η a > 0` and `Re w ≤ 0`, then `K_{εη}(w, z; g) = 0` because the factor `y^(w-1)`
forces divergence at zero. -/
theorem triangularKernel_of_re_nonpos (σ ω : ℂ) (hw : w.re ≤ 0) (ha : 0 < (η : ℝ) * g.a) :
    triangularKernel σ ω ε η w z g = 0 := by
  have ha₀ := right_ne_zero_of_mul (ne_of_gt ha)
  have hc : ContinuousAt (fun y : ℝ ↦ (η : ℝ) * (Real.exp g.τ * (ε * y) + g.a)) 0 := by
    fun_prop
  obtain ⟨b, hb, hpos⟩ := (nhdsGT_basis (0 : ℝ)).eventually_iff.mp
    (hc.continuousWithinAt.tendsto.eventually (lt_mem_nhds (by simpa using ha : (0 : ℝ) <
      (η : ℝ) * (Real.exp g.τ * (ε * (0 : ℝ)) + g.a))))
  rw [triangularKernel_def, integral_undef, zero_div]
  intro hint
  refine not_integrableOn_Ioo_cpow_mul hb (s := w - 1) (by simpa using hw)
    (h := fun y ↦ triangularCocycle σ ω g (ε * y) *
      ((|Real.exp g.τ * (ε * y) + g.a| : ℝ) : ℂ) ^ (-z)) (ContinuousWithinAt.tendsto ?_) ?_ ?_
  · simp only [triangularCocycle_def]
    apply ContinuousAt.continuousWithinAt
    apply ContinuousAt.mul (by fun_prop)
    apply ContinuousAt.cpow (by fun_prop) continuousAt_const
    simpa using abs_pos.mpr ha₀
  · simp [triangularCocycle_def, exp_ne_zero, cpow_eq_zero_iff, ha₀]
  · simpa only [mul_assoc] using IntegrableOn.mono_set hint
      (show Ioo 0 b ⊆ _ from fun _ hu ↦ ⟨hu.1, hpos hu⟩)

/-- If `ε a < 0` and `Re z ≥ 1`, then `K_{εη}(w, z; g) = 0` because the integral diverges
at the positive zero of the translated argument. -/
theorem triangularKernel_of_one_le_re (σ ω : ℂ) (hz : 1 ≤ z.re) (ha : (ε : ℝ) * g.a < 0) :
    triangularKernel σ ω ε η w z g = 0 := by
  let r := -((ε : ℝ) * g.a) / Real.exp g.τ
  have hr : 0 < r := div_pos (neg_pos.mpr ha) (Real.exp_pos _)
  let e (u : ℝ) := r + (ε : ℝ) * η * u
  have he : MeasurePreserving e volume volume ∧ MeasurableEmbedding e := by
    rcases Int.units_eq_one_or ε with rfl | rfl <;>
      rcases Int.units_eq_one_or η with rfl | rfl <;> simp only [e, Units.val_one, Units.val_neg,
        Int.cast_neg, Int.cast_one, neg_mul, mul_neg, one_mul, neg_neg, ← sub_eq_add_neg]
    all_goals first
      | exact ⟨measurePreserving_add_left volume r, measurableEmbedding_addLeft r⟩
      | exact ⟨volume.measurePreserving_sub_left r, measurableEmbedding_subLeft r⟩
  have heq (u : ℝ) : Real.exp g.τ * (ε * e u) + g.a = (η : ℝ) * (Real.exp g.τ * u) := by
    dsimp [e, r]
    field_simp
    ring_nf
    simp [Int.cast_units_sq]
  have he₀ : e 0 = r := by simp [e]
  have hc : ContinuousAt e 0 := by unfold e; fun_prop
  obtain ⟨b, hb, hpos⟩ := (nhdsGT_basis (0 : ℝ)).eventually_iff.mp
    (hc.continuousWithinAt.tendsto.eventually (lt_mem_nhds (he₀.symm ▸ hr : 0 < e 0)))
  rw [triangularKernel_def, integral_undef, zero_div]
  intro hint
  have hi := (he.1.integrableOn_comp_preimage he.2).mpr hint
  refine not_integrableOn_Ioo_cpow_mul hb (s := -z) (by simpa using hz)
    (h := fun u ↦ (e u : ℂ) ^ (w - 1) * triangularCocycle σ ω g (ε * e u) *
      (Real.exp g.τ : ℂ) ^ (-z)) (ContinuousWithinAt.tendsto ?_) ?_ ?_
  · simp only [triangularCocycle_def]
    exact ((ContinuousAt.cpow (continuous_ofReal.continuousAt.comp hc) continuousAt_const
      (ofReal_mem_slitPlane.mpr (he₀.symm ▸ hr))).mul
      (by unfold e; fun_prop) |>.mul continuousAt_const).continuousWithinAt
  · simp [he₀, triangularCocycle_def, exp_ne_zero, cpow_eq_zero_iff, hr.ne']
  · refine (hi.mono_set ?_).congr_fun (fun u hu ↦ ?_) measurableSet_Ioo
    · intro u hu
      refine ⟨hpos hu, ?_⟩
      rw [heq, ← mul_assoc, Int.cast_units_mul_self, one_mul]
      exact mul_pos (Real.exp_pos _) hu.1
    · simp only [Function.comp_apply, heq, abs_mul, abs_unit_intCast, one_mul,
        abs_of_pos (Real.exp_pos _),
        abs_of_pos hu.1, ofReal_mul, ofReal_mul_cpow (Real.exp_pos _).le]
      ring

/-- If `Re σ · ε d > 0`, then `K_{εε}(w, z; g) = 0` for all `w, z` because the cocycle
grows exponentially at infinity. -/
theorem triangularKernel_self_of_pos (ω : ℂ) (hd : 0 < σ.re * (ε : ℝ) * g.d) :
    triangularKernel σ ω ε ε w z g = 0 := by
  let a := (ε : ℝ) * g.a
  let c := σ.re * (ε : ℝ) * g.d / 2
  have hc : 0 < c := half_pos hd
  have ht : Tendsto (fun y : ℝ ↦ Real.exp g.τ * y + a) atTop atTop :=
    tendsto_atTop_add_const_right _ a (tendsto_id.const_mul_atTop (Real.exp_pos g.τ))
  have heq (y : ℝ) : (ε : ℝ) * (Real.exp g.τ * (ε * y) + g.a) = Real.exp g.τ * y + a := by
    unfold a
    ring_nf
    simp [Int.cast_units_sq]
  obtain ⟨b, hb⟩ := eventually_atTop.1 ((eventually_gt_atTop (0 : ℝ)).and
    (ht.eventually (eventually_gt_atTop 0)))
  rw [triangularKernel_def, integral_undef, zero_div]
  intro hint
  have hi := IntegrableOn.mono_set hint (show Ioi b ⊆ _ from fun y hy ↦
    ⟨(hb y hy.le).1, by rw [heq]; exact (hb y hy.le).2⟩)
  let k := ω.re * g.τ + σ.re * g.b - c / Real.exp g.τ * a
  refine MeasureTheory.not_integrableOn_Ioi_of_eventually_le_norm (Real.exp_pos k) b ?_ hi
  have h₁ := (tendsto_exp_mul_div_rpow_atTop (1 - w.re) _ hc).eventually_ge_atTop 1
  have h₂ := ((tendsto_exp_mul_div_rpow_atTop z.re _ (div_pos hc (Real.exp_pos g.τ))).comp
    ht).eventually_ge_atTop 1
  filter_upwards [h₁, h₂, eventually_ge_atTop b] with y h₁ h₂ hy
  obtain ⟨hy₀, hyx⟩ := hb y hy
  have habs : |Real.exp g.τ * (ε * y) + g.a| = Real.exp g.τ * y + a := by
    simpa only [abs_mul, abs_unit_intCast, one_mul] using
      (congrArg abs (heq y)).trans (abs_of_pos hyx)
  refine (le_mul_of_one_le_right (Real.exp_pos k).le
    (one_le_mul_of_one_le_of_one_le h₁ h₂)).trans_eq ?_
  simp only [Function.comp_apply, norm_mul, norm_triangularCocycle, habs,
    norm_cpow_eq_rpow_re_of_pos hy₀, norm_cpow_eq_rpow_re_of_pos hyx, sub_re, one_re, neg_re]
  rw [show w.re - 1 = -(1 - w.re) by ring, Real.rpow_neg hy₀.le, Real.rpow_neg hyx.le,
    show ω.re * g.τ + σ.re * (g.d * (ε * y) + g.b) =
      k + (c * y + c / Real.exp g.τ * (Real.exp g.τ * y + a)) by
        unfold k c
        field_simp
        ring, Real.exp_add, Real.exp_add]
  ring

/-- For `Re w ≤ 0` and `x ≥ 0` the kernel `K_{ε+}(w, z; g_1(x))` vanishes. For `x > 0` its
integral diverges at `0`, and for `x = 0` the group element is the identity. -/
@[simp] theorem triangularKernel_equalTranslationModulation_of_re_nonpos (σ ω : ℂ) (hw : w.re ≤ 0)
    (hx : 0 ≤ x) :
    triangularKernel σ ω ε 1 w z (equalTranslationModulation x) = 0 := by
  rcases hx.eq_or_lt with rfl | hx
  · simp
  exact triangularKernel_of_re_nonpos σ ω hw (by simpa using hx)

/-- For `Re z ≥ 1` the kernel `K_{-+}(w, z; g_1(x))` is `0`: for `x > 0` its integral diverges at
`x` and is `0` by convention, and for `x ≤ 0` the domain of integration is empty. -/
@[simp] theorem triangularKernel_neg_one_one_equalTranslationModulation_of_one_le_re (σ ω w : ℂ)
    (hz : 1 ≤ z.re) (x : ℝ) :
    triangularKernel σ ω (-1) 1 w z (equalTranslationModulation x) = 0 := by
  rcases le_or_gt x 0 with hx | hx
  · simpa using triangularKernel_neg_eq_zero σ ω (-1) w z (g := equalTranslationModulation x)
      (by simpa using hx)
  exact triangularKernel_of_one_le_re σ ω hz (by simpa using hx)

/-- For `x ≤ 0` and `Re σ < 0`, `K_{ε+}(w, z; g_1(x))` vanishes. For `ε = -1` the domain of
integration is empty. For `ε = 1` and `x < 0` the integral diverges at `∞` and is `0` by convention.
At `x = 0`, `g_1(0)` is the identity. -/
@[simp] theorem triangularKernel_equalTranslationModulation_of_nonpos {σ : ℂ} (ω : ℂ)
    (hσ : σ.re < 0) (hx : x ≤ 0) :
    triangularKernel σ ω ε 1 w z (equalTranslationModulation x) = 0 := by
  rcases Int.units_eq_one_or ε with rfl | rfl
  swap
  · simpa using triangularKernel_neg_eq_zero σ ω (-1) w z (g := equalTranslationModulation x)
      (by simpa using hx)
  rcases hx.eq_or_lt with rfl | hx
  · simp
  exact triangularKernel_self_of_pos ω (by simpa using mul_pos_of_neg_of_neg hσ hx)

end TauCeti
