/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.TriangularGroup.Kernel.Vanishing
import TauCeti.Algebra.Ring.Int.Units
import TauCeti.Analysis.Complex.SlitPlane
import TauCeti.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.SpecialFunctions.Whittaker.Recurrences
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
integrals. All kernels in the relations vanish when `x ≤ 0` or when `ε = -1` and `Re z ≥ 1`.

## Main results

* `TauCeti.deriv_triangularKernel_equalTranslationModulation_zero`: the derivative at zero.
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

/-! ### The kernels as Whittaker functions -/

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
      triangularKernel_equalTranslationModulation_of_nonpos ω (by simp) ht.le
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
  have hx₂ := ofReal_sq_mem_slitPlane_iff.mpr hx.ne'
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
      ((eventually_gt_nhds hx).mono fun t ht ↦ triangularKernel_one_eq ω hw ht.le)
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
      ((eventually_gt_nhds hx).mono fun t ht ↦ triangularKernel_neg_one_eq ω hw hz ht.le)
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
  have hx₂ := ofReal_sq_mem_slitPlane_iff.mpr hx.ne'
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
      ((eventually_gt_nhds hx).mono fun t ht ↦ triangularKernel_one_eq ω hw₀ ht.le)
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
      ((eventually_gt_nhds hx).mono fun t ht ↦ triangularKernel_neg_one_eq ω hw₀ hz ht.le)
      (hasDerivAt_regularizedWhittakerM _ _ hx₂).differentiableAt
      (by simpa only [neg_one_mul, neg_neg] using h)).congr_deriv ?_
    rw [triangularKernel_neg_one_eq ω hw₁ hz hx.le, hκ, hm, hΓ, Units.val_neg, Units.val_one,
      Int.cast_neg, Int.cast_one]
    ring

/-- If `Re σ ≠ 0` or `ε = -1`, the derivative of `K_{ε+}(w, z; g_1(x))` at zero is zero.
The kernel vanishes on one side of zero, and `deriv` is zero by convention when the kernel
is not differentiable. -/
@[simp] theorem deriv_triangularKernel_equalTranslationModulation_zero (ε : ℤˣ)
    {σ : ℂ} (ω w z : ℂ) (hσ : σ.re ≠ 0 ∨ ε = -1) :
    deriv (fun t : ℝ ↦ triangularKernel σ ω ε 1 w z (equalTranslationModulation t)) 0 = 0 := by
  apply deriv_zero_of_frequently_const (c := 0)
  apply frequently_nhdsWithin_iff.mpr
  rcases Int.units_eq_one_or ε with rfl | rfl
  · rcases (hσ.resolve_right (by decide)).lt_or_gt with h | h
    · exact (frequently_lt_nhds (0 : ℝ)).mono fun t ht ↦
        ⟨triangularKernel_equalTranslationModulation_of_nonpos ω h ht.le, ht.ne⟩
    exact (frequently_gt_nhds (0 : ℝ)).mono fun t ht ↦
      ⟨triangularKernel_self_of_pos ω (by simpa using mul_pos h ht), ht.ne'⟩
  refine (frequently_lt_nhds (0 : ℝ)).mono fun t ht ↦ ⟨?_, ht.ne⟩
  simpa using triangularKernel_neg_eq_zero σ ω (-1) w z (g := equalTranslationModulation t)
    (by simpa using ht.le)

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
  · simp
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
  · simp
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
      (le_total t 0).elim (triangularKernel_equalTranslationModulation_of_nonpos ω (by simp))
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
  rw [hK.deriv, add_sub_cancel_right]
  field_simp
  linear_combination 4 * (x : ℂ) ^ 2 * w *
    triangularKernel (-1) ω ε 1 w z (equalTranslationModulation x) * Int.cast_units_sq (R := ℂ) ε

end TauCeti
