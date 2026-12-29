/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.TriangularGroup.Kernel
import TauCeti.Analysis.SpecialFunctions.Whittaker.Recurrences
import TauCeti.MeasureTheory.Integral.Bochner.Basic
import TauCeti.RepresentationTheory.TriangularGroup.WhittakerKernel

/-!
# Differential relations of the Whittaker kernels of the triangular group

Let `K(w, z; x) = K_{ε+}(w, z; g_1(x))`, `ε = ±1`, be the Mellin kernels
(`TauCeti.triangularKernel`) at `σ = -1` of the representation `T_χ` of the triangular group on the
elements `g_1(x) = (x, x²/2, x, 0)` (`TauCeti.TriangularGroup.equalTranslationModulation`). For
`x > 0`, where the integrals of the kernels converge absolutely for `Re w > 0` and, if `ε = -1`,
`Re z < 1`, this file proves

* (5) `½ ∂ₓ K(w, z) + ((w - z)/(2x) - x/2) K(w, z) = -ε (w - 1) K(w - 1, z)`, if `Re w > 1`;
* (6) `½ ∂ₓ K(w, z) + ((z - w)/(2x) + x/2) K(w, z) = -ε K(w + 1, z)`, if `Re w > 0`;

(Vilenkin–Klimyk, *Representation of Lie Groups and Special Functions*, Vol. 1, §5.2.1 (5)–(6),
p. 214, there with `w = λ` and `z = μ`), and the differential equation

`K'' + K' / x = (x² + 2(w + z - 1) + (w - z)² / x²) K`,

which results from (6) at `w` and (5) at `w + 1` by elimination of `K(w + 1, z)`.

Up to a Gamma factor and the factor `2πi x`, `K(w, z; x)` is the Whittaker function `W_{κ,m}(x²)`
for `ε = 1` and `𝐌_{κ,m}(x²)` for `ε = -1`, with `κ = (1 - w - z)/2` and `m = (w - z)/2`. So (5) and
(6) are the derivative formulas DLMF 13.15.25 and 13.15.21 of `W_{κ,m}` for `ε = 1`, and DLMF
13.15.18 and 13.15.16 of `𝐌_{κ,m}` for `ε = -1`, at `n = 1`, and the differential equation is
Whittaker's equation DLMF 13.14.1 in the variable `x`. The relations are proved from these formulas.

Where the integral of a kernel does not converge absolutely, the kernel is `0` by the convention for
integrals. With this convention the relations need neither `x > 0` nor `Re z < 1`: outside this
range all kernels in them are `0`. The lemmas on the vanishing of the kernels state this.

## Main results

* `TauCeti.triangularKernel_equalTranslationModulation_of_nonpos`,
  `TauCeti.triangularKernel_equalTranslationModulation_of_re_nonpos`,
  `TauCeti.triangularKernel_neg_one_one_equalTranslationModulation_of_one_le_re`: the kernels are
  `0` for `x ≤ 0`, for `Re w ≤ 0` and `x > 0`, and, if `ε = -1`, for `Re z ≥ 1`.
* `TauCeti.hasDerivAt_triangularKernel_equalTranslationModulation_sub_one`,
  `TauCeti.deriv_triangularKernel_equalTranslationModulation_sub_one`: relation (5).
* `TauCeti.hasDerivAt_triangularKernel_equalTranslationModulation_add_one`,
  `TauCeti.deriv_triangularKernel_equalTranslationModulation_add_one`: relation (6).
* `TauCeti.hasDerivAt_deriv_triangularKernel_equalTranslationModulation`: the differential equation.

## References

* N. Ja. Vilenkin and A. U. Klimyk, *Representation of Lie Groups and Special Functions*, Vol. 1,
  Kluwer, 1991, §5.2.1–§5.2.3.
* NIST Digital Library of Mathematical Functions, §13.15, <https://dlmf.nist.gov/13.15>.
-/

public section

open Complex Filter MeasureTheory Set Topology
open scoped Real

namespace TauCeti

open TriangularGroup

variable {w z : ℂ} {ε : ℤˣ} {x : ℝ}

private theorem sq_mem_slitPlane (hx : x ≠ 0) : (x : ℂ) ^ 2 ∈ slitPlane := by
  rw [← ofReal_pow, ofReal_mem_slitPlane]
  positivity

/-! ### Vanishing of the kernels -/

/-- `u ↦ u^s h(u)` is not integrable near `0`, for `Re s ≤ -1` and `h` continuous without zeros. -/
private theorem not_integrableOn_Ioo_cpow_mul {s : ℂ} {δ : ℝ} (hδ : 0 < δ) (hs : s.re ≤ -1)
    {h : ℝ → ℂ} (hc : ContinuousOn h (Icc 0 δ)) (h₀ : ∀ u ∈ Icc 0 δ, h u ≠ 0) :
    ¬ IntegrableOn (fun u : ℝ ↦ (u : ℂ) ^ s * h u) (Ioo 0 δ) := by
  intro hint
  refine ((intervalIntegral.integrableOn_Ioo_cpow_iff hδ).1 ?_).not_ge hs
  refine (hint.mul_continuousOn_of_subset (hc.inv₀ h₀) measurableSet_Ioo isCompact_Icc
    Ioo_subset_Icc_self).congr_fun (fun u hu ↦ ?_) measurableSet_Ioo
  exact mul_inv_cancel_right₀ (h₀ u (Ioo_subset_Icc_self hu)) _

/-- For `Re w ≤ 0` and `x > 0` the integral of the kernel `K_{ε+}(w, z; g_1(x))` diverges at `0`,
and the kernel is `0` by the convention for integrals. -/
theorem triangularKernel_equalTranslationModulation_of_re_nonpos (σ ω : ℂ) (hw : w.re ≤ 0)
    (hx : 0 < x) :
    triangularKernel σ ω ε 1 w z (equalTranslationModulation x) = 0 := by
  have hpos {u : ℝ} (hu : u ∈ Icc 0 (x / 2)) : 0 < (ε : ℝ) * u + x := by
    rcases Int.units_eq_one_or ε with rfl | rfl <;> simp <;> linarith [hu.1, hu.2]
  rw [triangularKernel_def, integral_undef, zero_div]
  intro hint
  refine not_integrableOn_Ioo_cpow_mul (half_pos hx) (s := w - 1) (by simpa using hw)
    (h := fun u ↦ triangularCocycle σ ω (equalTranslationModulation x) (ε * u) *
      ((ε * u + x : ℝ) : ℂ) ^ (-z)) ?_ ?_ ?_
  · simp only [triangularCocycle_def]
    refine ContinuousOn.mul (by fun_prop)
      (ContinuousOn.cpow_const (by fun_prop) fun u hu ↦ ofReal_mem_slitPlane.2 (hpos hu))
  · intro u hu
    rw [triangularCocycle_def]
    exact mul_ne_zero (exp_ne_zero _) fun h ↦
      (hpos hu).ne' (ofReal_eq_zero.1 (cpow_eq_zero_iff _ _ |>.1 h).1)
  · have hsub : Ioo 0 (x / 2) ⊆ {y : ℝ | 0 < y ∧ 0 < ((1 : ℤˣ) : ℝ) *
        (Real.exp (equalTranslationModulation x).τ * (ε * y) +
          (equalTranslationModulation x).a)} := fun u hu ↦
      ⟨hu.1, by simpa using hpos (Ioo_subset_Icc_self hu)⟩
    refine (IntegrableOn.mono_set hint hsub).congr_fun (fun u hu ↦ ?_) measurableSet_Ioo
    simp [abs_of_pos (hpos (Ioo_subset_Icc_self hu)), mul_assoc]

/-- For `Re z ≥ 1` the kernel `K_{-+}(w, z; g_1(x))` is `0`: for `x > 0` its integral diverges at
`x` and is `0` by convention, and for `x ≤ 0` the domain of integration is empty. -/
theorem triangularKernel_neg_one_one_equalTranslationModulation_of_one_le_re (σ ω w : ℂ)
    (hz : 1 ≤ z.re) (x : ℝ) :
    triangularKernel σ ω (-1) 1 w z (equalTranslationModulation x) = 0 := by
  rcases le_or_gt x 0 with hx | hx
  · simpa using triangularKernel_neg_eq_zero σ ω (-1) w z (g := equalTranslationModulation x)
      (by simpa using hx)
  have hS : {y : ℝ | 0 < y ∧ 0 < ((1 : ℤˣ) : ℝ) * (Real.exp (equalTranslationModulation x).τ *
      ((-1 : ℤˣ) * y) + (equalTranslationModulation x).a)} = Ioo 0 x := by
    ext y
    simp [neg_add_eq_sub]
  rw [triangularKernel_def, hS, integral_undef, zero_div]
  intro hint
  have hint' := ((intervalIntegrable_iff_integrableOn_Ioo_of_le hx.le).2 hint).comp_sub_left x
  rw [sub_zero, sub_self] at hint'
  have hint₂ := (intervalIntegrable_iff_integrableOn_Ioo_of_le hx.le).1 hint'.symm
  refine not_integrableOn_Ioo_cpow_mul (half_pos hx) (s := -z) (by simpa using hz)
    (h := fun u ↦ ((x - u : ℝ) : ℂ) ^ (w - 1) *
      triangularCocycle σ ω (equalTranslationModulation x) (-(x - u))) ?_ ?_ ?_
  · simp only [triangularCocycle_def]
    refine (ContinuousOn.cpow_const (by fun_prop) fun u hu ↦ ofReal_mem_slitPlane.2 ?_).mul
      (by fun_prop)
    linarith [hu.2]
  · intro u hu
    rw [triangularCocycle_def]
    exact mul_ne_zero (fun h ↦ (by linarith [hu.2] : 0 < x - u).ne'
      (ofReal_eq_zero.1 (cpow_eq_zero_iff _ _ |>.1 h).1)) (exp_ne_zero _)
  · refine (hint₂.mono_set (Ioo_subset_Ioo_right (half_le_self hx.le))).congr_fun
      (fun u hu ↦ ?_) measurableSet_Ioo
    simp [abs_of_pos hu.1, mul_comm]

/-- For `x ≤ 0` the kernels `K_{ε+}(w, z; g_1(x))` at `σ = -1` are `0`: for `ε = -1` the domain of
integration is empty, for `ε = 1` and `x < 0` the integral diverges at `∞` and is `0` by convention,
and `g_1(0)` is the identity. -/
theorem triangularKernel_equalTranslationModulation_of_nonpos (ω : ℂ) (hx : x ≤ 0) :
    triangularKernel (-1) ω ε 1 w z (equalTranslationModulation x) = 0 := by
  rcases Int.units_eq_one_or ε with rfl | rfl
  swap
  · simpa using triangularKernel_neg_eq_zero (-1) ω (-1) w z (g := equalTranslationModulation x)
      (by simpa using hx)
  rcases hx.eq_or_lt with rfl | hx
  · simp
  have hS : {y : ℝ | 0 < y ∧ 0 < ((1 : ℤˣ) : ℝ) * (Real.exp (equalTranslationModulation x).τ *
      ((1 : ℤˣ) * y) + (equalTranslationModulation x).a)} = Ioi (-x) := by
    ext y
    simp only [mem_ofPred_eq, mem_Ioi, Units.val_one, Int.cast_one, one_mul,
      equalTranslationModulation_τ, equalTranslationModulation_a, Real.exp_zero]
    exact ⟨fun h ↦ by linarith [h.2], fun h ↦ ⟨by linarith, by linarith⟩⟩
  rw [triangularKernel_def, hS, integral_undef, zero_div]
  refine MeasureTheory.not_integrableOn_Ioi_of_eventually_le_norm one_pos (-x) ?_
  have hc : 0 < -x / 2 := by linarith
  have h₁ := (tendsto_exp_mul_div_rpow_atTop (1 - w.re) _ hc).eventually_ge_atTop 1
  have h₂ := ((tendsto_exp_mul_div_rpow_atTop z.re _ hc).comp
    (tendsto_atTop_add_const_right _ x tendsto_id)).eventually_ge_atTop 1
  filter_upwards [h₁, h₂, eventually_gt_atTop (-x)] with y h₁ h₂ hy
  have hy₀ : 0 < y := by linarith
  have hyx : 0 < y + x := by linarith
  refine (one_le_mul_of_one_le_of_one_le h₁ h₂).trans_eq ?_
  simp only [Function.comp_apply, id_eq, norm_mul, norm_triangularCocycle,
    equalTranslationModulation_τ, equalTranslationModulation_a, equalTranslationModulation_b,
    equalTranslationModulation_d, Real.exp_zero, Units.val_one, Int.cast_one, one_mul,
    abs_of_pos hyx, norm_cpow_eq_rpow_re_of_pos hy₀, norm_cpow_eq_rpow_re_of_pos hyx, sub_re,
    one_re, neg_re, mul_zero, zero_add]
  rw [show w.re - 1 = -(1 - w.re) by ring, Real.rpow_neg hy₀.le, Real.rpow_neg hyx.le,
    show -1 * (x * y + x ^ 2 / 2) = -x / 2 * y + -x / 2 * (y + x) by ring, Real.exp_add]
  ring

/-! ### The kernels as Whittaker functions -/

/-- If `K(t) = C F(t²)/t` for `t > 0`, and `s ↦ e^{δs/2} s^{-μ-1/2} F(s)` has the derivative
`e^{δs/2} s^{-μ-1} G` at `s = x²`, then `K` has the derivative `(2μ/x - δx) K(x) + 2 C G/x` at
`x`. -/
private theorem hasDerivAt_of_eq_mul_comp_sq_div {K : ℝ → ℂ} {F : ℂ → ℂ} {C G : ℂ} (δ μ : ℂ)
    (hx : 0 < x) (hK : ∀ t : ℝ, 0 < t → K t = C * (F ((t : ℂ) ^ 2) / t))
    (hF : DifferentiableAt ℂ F ((x : ℂ) ^ 2))
    (h : deriv (fun s : ℂ ↦ cexp (δ * s / 2) * s ^ (-μ - 1 / 2) * F s) ((x : ℂ) ^ 2) =
      cexp (δ * (x : ℂ) ^ 2 / 2) * ((x : ℂ) ^ 2) ^ (-μ - 1) * G) :
    HasDerivAt K ((2 * μ / x - δ * x) * K x + 2 * (C * (G / x))) x := by
  have hx₀ : (x : ℂ) ≠ 0 := ofReal_ne_zero.2 hx.ne'
  have hz := sq_mem_slitPlane hx.ne'
  have hx₂ : (x : ℂ) ^ 2 ≠ 0 := slitPlane_ne_zero hz
  set F' := deriv F ((x : ℂ) ^ 2) with hF'_def
  -- The derivative of `F` at `x²`, from that of its product with the elementary factor.
  have hexp : HasDerivAt (fun s : ℂ ↦ cexp (δ * s / 2)) (cexp (δ * (x : ℂ) ^ 2 / 2) * (δ / 2))
      ((x : ℂ) ^ 2) := by
    simpa using (((hasDerivAt_id ((x : ℂ) ^ 2)).const_mul δ).div_const 2).cexp
  have hprod := ((hexp.fun_mul (hasStrictDerivAt_id _ |>.cpow_const
    (c := -μ - 1 / 2) hz).hasDerivAt).fun_mul hF.hasDerivAt).deriv
  have hpow : ((x : ℂ) ^ 2) ^ (-μ - 1) = ((x : ℂ) ^ 2) ^ (-μ - 1 / 2) / x := by
    rw [show -μ - 1 = -μ - 1 / 2 - 2⁻¹ by ring, cpow_sub _ _ hx₂,
      sq_cpow_two_inv (by simpa using hx)]
  rw [hpow] at h
  have hF' : F' = G / x - (δ / 2 + (-μ - 1 / 2) / (x : ℂ) ^ 2) * F ((x : ℂ) ^ 2) := by
    refine mul_left_cancel₀ (a := cexp (δ * (x : ℂ) ^ 2 / 2) * ((x : ℂ) ^ 2) ^ (-μ - 1 / 2))
      (mul_ne_zero (exp_ne_zero _)
      fun h₀ ↦ hx₂ (cpow_eq_zero_iff _ _ |>.1 h₀).1) ?_
    have key := hprod.symm.trans h
    simp only [id_eq, mul_one, cpow_sub _ 1 hx₂, cpow_one, ← hF'_def] at key
    linear_combination key
  have hsq : HasDerivAt (fun t : ℝ ↦ (t : ℂ) ^ 2) (2 * x) x := by
    simpa using (hasDerivAt_id x).ofReal_comp.fun_pow 2
  have hmain := ((hF.hasDerivAt.comp x hsq).fun_div (hasDerivAt_id x).ofReal_comp hx₀).const_mul C
  refine (hmain.congr_of_eventuallyEq ((eventually_gt_nhds hx).mono hK)).congr_deriv ?_
  simp only [id_eq, ofReal_one, Function.comp_apply, ← hF'_def]
  rw [hK x hx, hF']
  field_simp
  ring

/-- `K_{++}(w, z; g_1(t))` is a multiple of `W_{κ,m}(t²)/t`. -/
private theorem triangularKernel_one_eq (ω : ℂ) (hw : 0 < w.re) {t : ℝ} (ht : 0 ≤ t) :
    triangularKernel (-1) ω 1 1 w z (equalTranslationModulation t) = Gamma w / (2 * π * I) *
      (whittakerW ((1 - w - z) / 2) ((w - z) / 2) ((t : ℂ) ^ 2) / t) := by
  rw [triangularKernel_one_one_equalTranslationModulation ω z ht hw, div_mul_div_comm]

/-- `K_{-+}(w, z; g_1(t))` is a multiple of `𝐌_{κ,m}(t²)/t`. -/
private theorem triangularKernel_neg_one_eq (ω : ℂ) (hw : 0 < w.re) (hz : z.re < 1) {t : ℝ}
    (ht : 0 ≤ t) :
    triangularKernel (-1) ω (-1) 1 w z (equalTranslationModulation t) =
      Gamma w * Gamma (1 - z) / (2 * π * I) *
        (regularizedWhittakerM ((1 - w - z) / 2) ((w - z) / 2) ((t : ℂ) ^ 2) / t) := by
  have h : Gamma (w - z + 1) ≠ 0 :=
    Gamma_ne_zero_of_re_pos (by simp only [add_re, sub_re, one_re]; linarith)
  rw [triangularKernel_neg_one_one_equalTranslationModulation ω ht hw hz,
    whittakerM_eq_Gamma_mul_regularizedWhittakerM,
    show 1 + 2 * ((w - z) / 2) = w - z + 1 by ring, div_mul_div_comm]
  field_simp

/-! ### The relations -/

/-- For `x < 0`, and for `ε = -1`, `x > 0` and `Re z ≥ 1`, the kernels `K_{ε+}` are `0` near `x`. -/
private theorem eventually_triangularKernel_eq_zero (ω w : ℂ) (hx : x ≠ 0)
    (h : ¬(0 < x ∧ (ε = -1 → z.re < 1))) :
    ∀ᶠ t in 𝓝 x, triangularKernel (-1) ω ε 1 w z (equalTranslationModulation t) = 0 := by
  rcases hx.lt_or_gt with hx | hx
  · exact (eventually_lt_nhds hx).mono fun t ht ↦
      triangularKernel_equalTranslationModulation_of_nonpos ω ht.le
  · simp only [hx, true_and, Classical.not_imp, not_lt] at h
    obtain ⟨rfl, hz⟩ := h
    exact .of_forall (triangularKernel_neg_one_one_equalTranslationModulation_of_one_le_re _ ω w hz)

/-- **Differential relation (6)** for the kernels `K_{ε+}` at `σ = -1`, solved for the derivative:
`∂ₓ K(w, z) = ((w - z)/x - x) K(w, z) - 2ε K(w + 1, z)` at `g_1(x)`, for `x ≠ 0` and `Re w > 0`. -/
theorem hasDerivAt_triangularKernel_equalTranslationModulation_add_one (ε : ℤˣ) (ω z : ℂ)
    (hx : x ≠ 0) (hw : 0 < w.re) :
    HasDerivAt (fun t : ℝ ↦ triangularKernel (-1) ω ε 1 w z (equalTranslationModulation t))
      (((w - z) / x - x) * triangularKernel (-1) ω ε 1 w z (equalTranslationModulation x) -
        2 * (ε : ℤ) * triangularKernel (-1) ω ε 1 (w + 1) z (equalTranslationModulation x)) x := by
  by_cases h : 0 < x ∧ (ε = -1 → z.re < 1)
  swap
  · have h₀ := eventually_triangularKernel_eq_zero ω w hx h
    refine ((hasDerivAt_const x 0).congr_of_eventuallyEq h₀).congr_deriv ?_
    rw [h₀.self_of_nhds, (eventually_triangularKernel_eq_zero ω (w + 1) hx h).self_of_nhds]
    simp only [mul_zero, sub_zero]
  obtain ⟨hx, hz⟩ := h
  have hx₂ := sq_mem_slitPlane hx.ne'
  have hw₁ : 0 < (w + 1).re := by simp only [add_re, one_re]; linarith
  have hΓ := Gamma_add_one w (ne_zero_of_re_pos hw)
  have hκ : (1 - (w + 1) - z) / 2 = (1 - w - z) / 2 - 1 / 2 := by ring
  have hm : (w + 1 - z) / 2 = (w - z) / 2 + 1 / 2 := by ring
  rcases Int.units_eq_one_or ε with rfl | rfl
  · have h := iteratedDeriv_exp_mul_cpow_neg_sub_half_mul_whittakerW 1 ((1 - w - z) / 2)
      ((w - z) / 2) hx₂
    simp only [iteratedDeriv_one, Nat.cast_one, ascPochhammer_one, Polynomial.eval_X, pow_one,
      one_add_one_eq_two, div_self (two_ne_zero (α := ℂ))] at h
    refine (hasDerivAt_of_eq_mul_comp_sq_div 1 ((w - z) / 2) hx
      (fun t ht ↦ triangularKernel_one_eq ω hw ht.le)
      (hasDerivAt_whittakerW _ _ hx₂).differentiableAt
      (G := -w * whittakerW ((1 - w - z) / 2 - 1 / 2) ((w - z) / 2 + 1 / 2) ((x : ℂ) ^ 2))
      (by simp only [one_mul]; rw [h]; ring)).congr_deriv ?_
    rw [triangularKernel_one_eq ω hw₁ hx.le, hκ, hm, hΓ, Units.val_one, Int.cast_one]
    ring
  · have hz := hz rfl
    have h := iteratedDeriv_exp_mul_cpow_neg_sub_half_mul_regularizedWhittakerM 1
      ((1 - w - z) / 2) ((w - z) / 2) (slitPlane_ne_zero hx₂)
    simp only [iteratedDeriv_one, Nat.cast_one, ascPochhammer_one, Polynomial.eval_X,
      one_add_one_eq_two, div_self (two_ne_zero (α := ℂ))] at h
    refine (hasDerivAt_of_eq_mul_comp_sq_div 1 ((w - z) / 2) hx
      (fun t ht ↦ triangularKernel_neg_one_eq ω hw hz ht.le)
      (hasDerivAt_regularizedWhittakerM _ _ hx₂).differentiableAt
      (G := w * regularizedWhittakerM ((1 - w - z) / 2 - 1 / 2) ((w - z) / 2 + 1 / 2)
        ((x : ℂ) ^ 2)) (by simp only [one_mul]; rw [h]; ring)).congr_deriv ?_
    rw [triangularKernel_neg_one_eq ω hw₁ hz hx.le, hκ, hm, hΓ, Units.val_neg, Units.val_one,
      Int.cast_neg, Int.cast_one]
    ring

/-- **Differential relation (5)** for the kernels `K_{ε+}` at `σ = -1`, solved for the derivative:
`∂ₓ K(w, z) = ((z - w)/x + x) K(w, z) - 2ε (w - 1) K(w - 1, z)` at `g_1(x)`, for `x ≠ 0` and
`Re w > 1`. -/
theorem hasDerivAt_triangularKernel_equalTranslationModulation_sub_one (ε : ℤˣ) (ω z : ℂ)
    (hx : x ≠ 0) (hw : 1 < w.re) :
    HasDerivAt (fun t : ℝ ↦ triangularKernel (-1) ω ε 1 w z (equalTranslationModulation t))
      (((z - w) / x + x) * triangularKernel (-1) ω ε 1 w z (equalTranslationModulation x) -
        2 * (ε : ℤ) * (w - 1) *
          triangularKernel (-1) ω ε 1 (w - 1) z (equalTranslationModulation x)) x := by
  by_cases h : 0 < x ∧ (ε = -1 → z.re < 1)
  swap
  · have h₀ := eventually_triangularKernel_eq_zero ω w hx h
    refine ((hasDerivAt_const x 0).congr_of_eventuallyEq h₀).congr_deriv ?_
    rw [h₀.self_of_nhds, (eventually_triangularKernel_eq_zero ω (w - 1) hx h).self_of_nhds]
    simp only [mul_zero, sub_zero]
  obtain ⟨hx, hz⟩ := h
  have hx₂ := sq_mem_slitPlane hx.ne'
  have hw₀ : 0 < w.re := zero_lt_one.trans hw
  have hw₁ : 0 < (w - 1).re := by simpa using hw
  have hΓ : Gamma w = (w - 1) * Gamma (w - 1) := by
    simpa using Gamma_add_one (w - 1) (ne_zero_of_re_pos hw₁)
  have hκ : (1 - (w - 1) - z) / 2 = (1 - w - z) / 2 + 1 / 2 := by ring
  have hm : (w - 1 - z) / 2 = (w - z) / 2 - 1 / 2 := by ring
  rcases Int.units_eq_one_or ε with rfl | rfl
  · have h := iteratedDeriv_exp_neg_mul_cpow_sub_half_mul_whittakerW 1 ((1 - w - z) / 2)
      ((w - z) / 2) hx₂
    simp only [iteratedDeriv_one, Nat.cast_one, pow_one, one_add_one_eq_two,
      div_self (two_ne_zero (α := ℂ))] at h
    refine (hasDerivAt_of_eq_mul_comp_sq_div (-1) (-((w - z) / 2)) hx
      (fun t ht ↦ triangularKernel_one_eq ω hw₀ ht.le)
      (hasDerivAt_whittakerW _ _ hx₂).differentiableAt
      (G := -whittakerW ((1 - w - z) / 2 + 1 / 2) ((w - z) / 2 - 1 / 2) ((x : ℂ) ^ 2))
      (by simp only [neg_one_mul, neg_neg]; rw [h]; ring)).congr_deriv ?_
    rw [triangularKernel_one_eq ω hw₁ hx.le, hκ, hm, hΓ, Units.val_one, Int.cast_one]
    ring
  · have hz := hz rfl
    have h := iteratedDeriv_exp_neg_mul_cpow_sub_half_mul_regularizedWhittakerM 1
      ((1 - w - z) / 2) ((w - z) / 2) hx₂
    simp only [iteratedDeriv_one, Nat.cast_one, one_add_one_eq_two,
      div_self (two_ne_zero (α := ℂ))] at h
    refine (hasDerivAt_of_eq_mul_comp_sq_div (-1) (-((w - z) / 2)) hx
      (fun t ht ↦ triangularKernel_neg_one_eq ω hw₀ hz ht.le)
      (hasDerivAt_regularizedWhittakerM _ _ hx₂).differentiableAt
      (by simpa only [neg_one_mul, neg_neg] using h)).congr_deriv ?_
    rw [triangularKernel_neg_one_eq ω hw₁ hz hx.le, hκ, hm, hΓ, Units.val_neg, Units.val_one,
      Int.cast_neg, Int.cast_one]
    ring

/-- The derivative of the kernels at `x = 0` is `0`, since they are `0` for `x ≤ 0`; where they are
not differentiable this is the convention for `deriv`. -/
private theorem deriv_triangularKernel_zero (ε : ℤˣ) (ω w z : ℂ) :
    deriv (fun t : ℝ ↦ triangularKernel (-1) ω ε 1 w z (equalTranslationModulation t)) 0 = 0 := by
  by_cases h : DifferentiableAt ℝ
      (fun t : ℝ ↦ triangularKernel (-1) ω ε 1 w z (equalTranslationModulation t)) 0
  · refine (uniqueDiffWithinAt_Iic (0 : ℝ)).eq_deriv _ h.hasDerivAt.hasDerivWithinAt
      ((hasDerivWithinAt_const _ _ 0).congr (fun t ht ↦ ?_) ?_)
    · exact triangularKernel_equalTranslationModulation_of_nonpos ω ht
    · exact triangularKernel_equalTranslationModulation_of_nonpos ω le_rfl
  · exact deriv_zero_of_not_differentiableAt h

/-- **Differential relation (5)** (Vilenkin–Klimyk, §5.2.1 (5)) for the kernels `K_{ε+}` at
`σ = -1`: `½ ∂ₓ K(w, z) + ((w - z)/(2x) - x/2) K(w, z) = -ε (w - 1) K(w - 1, z)` at `g_1(x)`, for
`Re w > 1`. The source has `x > 0`; for `x ≤ 0` both sides are `0`. -/
theorem deriv_triangularKernel_equalTranslationModulation_sub_one (ε : ℤˣ) (ω z : ℂ) (x : ℝ)
    (hw : 1 < w.re) :
    1 / 2 * deriv (fun t : ℝ ↦
        triangularKernel (-1) ω ε 1 w z (equalTranslationModulation t)) x +
      ((w - z) / (2 * x) - x / 2) *
        triangularKernel (-1) ω ε 1 w z (equalTranslationModulation x) =
      -(ε : ℤ) * (w - 1) *
        triangularKernel (-1) ω ε 1 (w - 1) z (equalTranslationModulation x) := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [deriv_triangularKernel_zero]
  rw [(hasDerivAt_triangularKernel_equalTranslationModulation_sub_one ε ω z hx hw).deriv]
  ring

/-- **Differential relation (6)** (Vilenkin–Klimyk, §5.2.1 (6)) for the kernels `K_{ε+}` at
`σ = -1`: `½ ∂ₓ K(w, z) + ((z - w)/(2x) + x/2) K(w, z) = -ε K(w + 1, z)` at `g_1(x)`, for
`Re w > 0`. The source has `x > 0`; for `x ≤ 0` both sides are `0`. -/
theorem deriv_triangularKernel_equalTranslationModulation_add_one (ε : ℤˣ) (ω z : ℂ) (x : ℝ)
    (hw : 0 < w.re) :
    1 / 2 * deriv (fun t : ℝ ↦
        triangularKernel (-1) ω ε 1 w z (equalTranslationModulation t)) x +
      ((z - w) / (2 * x) + x / 2) *
        triangularKernel (-1) ω ε 1 w z (equalTranslationModulation x) =
      -(ε : ℤ) * triangularKernel (-1) ω ε 1 (w + 1) z (equalTranslationModulation x) := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [deriv_triangularKernel_zero]
  rw [(hasDerivAt_triangularKernel_equalTranslationModulation_add_one ε ω z hx hw).deriv]
  ring

/-- **Whittaker's equation for the kernels** `K_{ε+}` at `σ = -1`: for `x ≠ 0`,
`K(x) = K(w, z; g_1(x))` satisfies `K'' = (x² + 2(w + z - 1) + (w - z)²/x²) K - K'/x`. For
`Re w > 0` this is the result of eliminating `K(w + 1, z)` between the relation (6) at `w` and the
relation (5) at `w + 1`; for `Re w ≤ 0` the kernel is `0`. -/
theorem hasDerivAt_deriv_triangularKernel_equalTranslationModulation (ε : ℤˣ) (ω w z : ℂ)
    (hx : x ≠ 0) :
    HasDerivAt (deriv fun t : ℝ ↦ triangularKernel (-1) ω ε 1 w z (equalTranslationModulation t))
      (((x : ℂ) ^ 2 + 2 * (w + z - 1) + (w - z) ^ 2 / (x : ℂ) ^ 2) *
          triangularKernel (-1) ω ε 1 w z (equalTranslationModulation x) -
        deriv (fun t : ℝ ↦
          triangularKernel (-1) ω ε 1 w z (equalTranslationModulation t)) x / x) x := by
  have hx₀ : (x : ℂ) ≠ 0 := ofReal_ne_zero.2 hx
  rcases le_or_gt w.re 0 with hw | hw
  · have h₀ : ∀ᶠ t in 𝓝 x,
        triangularKernel (-1) ω ε 1 w z (equalTranslationModulation t) = 0 := .of_forall fun t ↦
      (le_or_gt t 0).elim (triangularKernel_equalTranslationModulation_of_nonpos ω)
        (triangularKernel_equalTranslationModulation_of_re_nonpos (-1) ω hw)
    have h₁ := EventuallyEq.deriv h₀
    simp only [deriv_const'] at h₁
    refine ((hasDerivAt_const x 0).congr_of_eventuallyEq h₁).congr_deriv ?_
    rw [h₀.self_of_nhds, h₁.self_of_nhds, mul_zero, zero_div, sub_zero]
  have hw₁ : 1 < (w + 1).re := by simpa using hw
  have hK := hasDerivAt_triangularKernel_equalTranslationModulation_add_one ε ω z hx hw
  have hK₁ := hasDerivAt_triangularKernel_equalTranslationModulation_sub_one ε ω z hx hw₁
  have hid : HasDerivAt (fun t : ℝ ↦ (t : ℂ)) 1 x := by
    simpa using (hasDerivAt_id x).ofReal_comp
  have hcoef := ((hasDerivAt_const x (w - z)).fun_div hid hx₀).fun_sub hid
  have heq : (deriv fun t : ℝ ↦
      triangularKernel (-1) ω ε 1 w z (equalTranslationModulation t)) =ᶠ[𝓝 x] fun t : ℝ ↦
        ((w - z) / t - t) * triangularKernel (-1) ω ε 1 w z (equalTranslationModulation t) -
          2 * (ε : ℤ) * triangularKernel (-1) ω ε 1 (w + 1) z (equalTranslationModulation t) :=
    (eventually_ne_nhds hx).mono fun t ht ↦
      (hasDerivAt_triangularKernel_equalTranslationModulation_add_one ε ω z ht hw).deriv
  refine (((hcoef.fun_mul hK).fun_sub (hK₁.const_mul (2 * ((ε : ℤ) : ℂ)))).congr_of_eventuallyEq
    heq).congr_deriv ?_
  have hε : ((ε : ℤ) : ℂ) ^ 2 = 1 := by
    rw [← Int.cast_pow, ← Units.val_pow_eq_pow_val, Int.units_sq, Units.val_one, Int.cast_one]
  rw [hK.deriv, add_sub_cancel_right]
  field_simp
  linear_combination 4 * (x : ℂ) ^ 2 * w *
    triangularKernel (-1) ω ε 1 w z (equalTranslationModulation x) * hε

end TauCeti
