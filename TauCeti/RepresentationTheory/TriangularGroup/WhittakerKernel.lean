/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Whittaker.W
public import TauCeti.RepresentationTheory.TriangularGroup.Kernel
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import TauCeti.MeasureTheory.Integral.IntegralEqImproper

/-!
# The Whittaker kernels of the triangular group

At `σ = -1` the Mellin kernels `K_{εη}(w, z; g)` of the representation `T_χ`, `χ = (σ, ω)`, of the
triangular group (`TauCeti.triangularKernel`) on the elements
`g_1(t) = (t, t²/2, t, 0)` (`TauCeti.TriangularGroup.equalTranslationModulation`) and
`g_2(t) = (-t, -t²/2, t, 0)` (`TauCeti.TriangularGroup.oppositeTranslationModulation`) are
Whittaker functions of `t²` (Vilenkin–Klimyk, *Representation of Lie Groups and Special Functions*,
Vol. 1, §5.1.4 (7)–(14), pp. 212–213): for `t ≥ 0`,

* `K_{++}(w, z; g_1(t)) = Γ(w) W_{(1-w-z)/2, (w-z)/2}(t²) / (2πi t)` for `Re w > 0`;
* `K_{-+}(w, z; g_1(t)) = Γ(w) Γ(1 - z) M_{(1-w-z)/2, (w-z)/2}(t²) / (2πi t Γ(w - z + 1))` for
  `Re w > 0`, `Re z < 1`;
* `K_{++}(w, z; g_2(t)) = Γ(1 - z) W_{(w+z-1)/2, (w-z)/2}(t²) / (2πi t)` for `Re z < 1`;
* `K_{+-}(w, z; g_2(t)) = Γ(w) Γ(1 - z) M_{(w+z-1)/2, (w-z)/2}(t²) / (2πi t Γ(w - z + 1))` for
  `Re w > 0`, `Re z < 1`;
* `K_{+-}(g_1(t)) = K_{-+}(g_2(t)) = 0`, for every `σ`.

The substitution `x = tu` (or `x = t(1 - u)`, after a shift or a reflection of the domain) turns
the kernel integrals into the Laplace integral of `W_{κ,μ}` (DLMF 13.16.5,
`Complex.whittakerW_sq_eq_integral`) and the Euler integral of `M_{κ,μ}` (DLMF 13.16.1,
`Complex.whittakerM_sq_eq_integral`) at `z = t²`. At `t = 0` the element is the identity, whose
kernels vanish (`TauCeti.triangularKernel_one`), and the right sides vanish through the division
by `t = 0`. Klimyk–Vilenkin's survey (Chapter 4, §1.4 (18)–(21), p. 207) misprints the factor
`Γ(w - z + 1)` of its (19) as `Γ(w - z - 1)`.

Replacing `(a, d)` by `(-a, -d)` exchanges the sign indices (`TauCeti.triangularKernel_reflect`);
in particular `t ↦ -t` in `g_1(t)` and `g_2(t)` does (Vilenkin–Klimyk, Vol. 1, §5.1.4 (14),
p. 213).

## Main results

* `TauCeti.triangularKernel_one`: the kernels of the identity vanish.
* `TauCeti.triangularKernel_one_one_equalTranslationModulation`,
  `TauCeti.triangularKernel_neg_one_one_equalTranslationModulation`,
  `TauCeti.triangularKernel_one_neg_one_equalTranslationModulation`: the kernels of `g_1(t)`.
* `TauCeti.triangularKernel_one_one_oppositeTranslationModulation`,
  `TauCeti.triangularKernel_one_neg_one_oppositeTranslationModulation`,
  `TauCeti.triangularKernel_neg_one_one_oppositeTranslationModulation`: the kernels of `g_2(t)`.
* `TauCeti.triangularKernel_reflect`, `TauCeti.triangularKernel_equalTranslationModulation_neg`,
  `TauCeti.triangularKernel_oppositeTranslationModulation_neg`: the reflection.

## References

* N. Ja. Vilenkin and A. U. Klimyk, *Representation of Lie Groups and Special Functions*, Vol. 1,
  Kluwer, 1991, §5.1.4.
* A. U. Klimyk and N. Ja. Vilenkin, *Representations of Lie groups and special functions*, in
  *Representation Theory and Noncommutative Harmonic Analysis II*, Encyclopaedia of Mathematical
  Sciences 59, Springer, 1995, Chapter 4, §1.4.
* NIST Digital Library of Mathematical Functions, §13.16, <https://dlmf.nist.gov/13.16>.

The statements and the route through the Whittaker integrals follow B. Braams, `lean-SFVK`,
<https://github.com/bjbraams/lean-SFVK>, `SFVK/AffineHeisenberg/TriangularKernels.lean`
(`triangularKernel_equalTranslationModulation`, `triangularKernel_oppositeTranslationModulation`,
`triangularKernel_reflect`); here the conjunctions are split into separate theorems, and the
integrals are those of Tau Ceti's `Complex.whittakerW` and `Complex.whittakerM`.
-/

public section

noncomputable section

open Complex MeasureTheory Set
open scoped Real

namespace TauCeti

open TriangularGroup

/-- The kernels of the identity vanish: `K_{εη}(w, z; 1) = 0`. For `η = -ε` the domain of
integration is empty, and for `η = ε` the integrand is `x^{w - z - 1}`, which is integrable on
`(0, ∞)` for no exponent, so the integral takes the junk value `0`. -/
theorem triangularKernel_one (σ ω : ℂ) (ε η : ℤˣ) (w z : ℂ) :
    triangularKernel σ ω ε η w z 1 = 0 := by
  by_cases h : η = ε
  · subst h
    have hS : {x : ℝ | 0 < x ∧ 0 < η * (Real.exp (1 : TriangularGroup).τ * (η * x) +
        (1 : TriangularGroup).a)} = Ioi 0 := by
      ext x
      rcases Int.units_eq_one_or η with rfl | rfl <;> simp
    rw [triangularKernel_def, hS, setIntegral_congr_fun measurableSet_Ioi
      (g := fun x : ℝ ↦ (x : ℂ) ^ (w - 1 + -z)), setIntegral_Ioi_zero_cpow, zero_div]
    intro x (hx : 0 < x)
    dsimp only
    rw [cpow_add _ _ (ofReal_ne_zero.mpr hx.ne')]
    rcases Int.units_eq_one_or η with rfl | rfl <;>
      simp [triangularCocycle_def, abs_of_pos hx]
  · rw [Int.units_ne_iff_eq_neg.mp h]
    exact triangularKernel_neg_eq_zero σ ω ε w z (by simp)

/-- **Whittaker kernel `K_{++}` of `g_1(t)`**: at `σ = -1`, for `t ≥ 0` and `Re w > 0`,
`K_{++}(w, z; g_1(t)) = Γ(w) W_{(1 - w - z)/2, (w - z)/2}(t²) / (2πi t)`. At `t = 0` both sides
are `0` (the right side through division by `0`). -/
theorem triangularKernel_one_one_equalTranslationModulation (ω : ℂ) {w : ℂ} (z : ℂ) {t : ℝ}
    (ht : 0 ≤ t) (hw : 0 < w.re) :
    triangularKernel (-1) ω 1 1 w z (equalTranslationModulation t) =
      Gamma w * whittakerW ((1 - w - z) / 2) ((w - z) / 2) ((t : ℂ) ^ 2) / (2 * π * I * t) := by
  rcases ht.eq_or_lt with rfl | ht
  · simp [triangularKernel_one]
  have hκ : 1 / 2 + (w - z) / 2 - (1 - w - z) / 2 = w := by ring
  have hS : {x : ℝ | 0 < x ∧ 0 < ((1 : ℤˣ) : ℝ) * (Real.exp (equalTranslationModulation t).τ *
      ((1 : ℤˣ) * x) + (equalTranslationModulation t).a)} = Ioi 0 := by
    ext x
    simpa using fun hx : 0 < x ↦ by linarith
  rw [triangularKernel_def, hS, setIntegral_congr_fun measurableSet_Ioi (g := fun x : ℝ ↦
      cexp (-(t : ℂ) ^ 2 / 2) * ((x : ℂ) ^ (w - 1) * ((x : ℂ) + t) ^ (-z) * cexp (-(t * x)))),
    integral_const_mul, whittakerW_sq_eq_integral (by rwa [hκ]) ht, hκ,
    show (w - z) / 2 - (1 - w - z) / 2 - 1 / 2 = w - 1 by ring,
    show (w - z) / 2 + (1 - w - z) / 2 - 1 / 2 = -z by ring]
  · have := Gamma_ne_zero_of_re_pos hw
    have : (t : ℂ) ≠ 0 := ofReal_ne_zero.mpr ht.ne'
    field_simp
  · intro x (hx : 0 < x)
    simp only [triangularCocycle_def, equalTranslationModulation_τ, equalTranslationModulation_a,
      equalTranslationModulation_b, equalTranslationModulation_d, Real.exp_zero, Units.val_one,
      Int.cast_one, one_mul, abs_of_pos (add_pos hx ht)]
    push_cast
    rw [show ω * 0 + -1 * (t * x + t ^ 2 / 2) = -(t : ℂ) ^ 2 / 2 + -(t * x) by ring, exp_add]
    ring

/-- The Gamma factors of the `M` kernels do not vanish when `Re w > 0` and `Re z < 1`. -/
private theorem gamma_ne_zero_of_re {w z : ℂ} (hw : 0 < w.re) (hz : z.re < 1) :
    Gamma w ≠ 0 ∧ Gamma (1 - z) ≠ 0 ∧ Gamma (w - z + 1) ≠ 0 :=
  ⟨Gamma_ne_zero_of_re_pos hw, Gamma_ne_zero_of_re_pos (by simp only [sub_re, one_re]; linarith),
    Gamma_ne_zero_of_re_pos (by simp only [add_re, sub_re, one_re]; linarith)⟩

/-- **Whittaker kernel `K_{-+}` of `g_1(t)`**: at `σ = -1`, for `t ≥ 0`, `Re w > 0` and `Re z < 1`,
`K_{-+}(w, z; g_1(t)) = Γ(w) Γ(1 - z) M_{(1 - w - z)/2, (w - z)/2}(t²) / (2πi t Γ(w - z + 1))`.
At `t = 0` both sides are `0`. -/
theorem triangularKernel_neg_one_one_equalTranslationModulation (ω : ℂ) {w z : ℂ} {t : ℝ}
    (ht : 0 ≤ t) (hw : 0 < w.re) (hz : z.re < 1) :
    triangularKernel (-1) ω (-1) 1 w z (equalTranslationModulation t) =
      Gamma w * Gamma (1 - z) * whittakerM ((1 - w - z) / 2) ((w - z) / 2) ((t : ℂ) ^ 2) /
        (2 * π * I * t * Gamma (w - z + 1)) := by
  rcases ht.eq_or_lt with rfl | ht
  · simp [triangularKernel_one]
  have hκ : 1 / 2 + (w - z) / 2 - (1 - w - z) / 2 = w := by ring
  have hκ' : 1 / 2 + (w - z) / 2 + (1 - w - z) / 2 = 1 - z := by ring
  have hS : {x : ℝ | 0 < x ∧ 0 < ((1 : ℤˣ) : ℝ) * (Real.exp (equalTranslationModulation t).τ *
      ((-1 : ℤˣ) * x) + (equalTranslationModulation t).a)} = Ioo 0 t := by
    ext x
    simp [neg_add_eq_sub]
  have hz' : 0 < (1 - z).re := by simp only [sub_re, one_re]; linarith
  rw [triangularKernel_def, hS, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le ht.le, intervalIntegral.integral_congr (g := fun x : ℝ ↦
      cexp (-(t : ℂ) ^ 2 / 2) * ((x : ℂ) ^ (w - 1) * ((t : ℂ) - x) ^ (-z) * cexp (t * x))),
    intervalIntegral.integral_const_mul,
    whittakerM_sq_eq_integral (by rwa [hκ']) (by rwa [hκ]) ht.le, hκ, hκ',
    show (w - z) / 2 - (1 - w - z) / 2 - 1 / 2 = w - 1 by ring,
    show (w - z) / 2 + (1 - w - z) / 2 - 1 / 2 = -z by ring,
    show 1 + 2 * ((w - z) / 2) = w - z + 1 by ring]
  · obtain ⟨_, _, _⟩ := gamma_ne_zero_of_re hw hz
    have : (t : ℂ) ≠ 0 := ofReal_ne_zero.mpr ht.ne'
    field_simp
  · intro x hx
    rw [uIcc_of_le ht.le, mem_Icc] at hx
    simp only [triangularCocycle_def, equalTranslationModulation_τ, equalTranslationModulation_a,
      equalTranslationModulation_b, equalTranslationModulation_d, Real.exp_zero, Units.val_one,
      Units.val_neg, Int.cast_one, Int.cast_neg, one_mul, neg_one_mul, neg_add_eq_sub,
      abs_of_nonneg (sub_nonneg.mpr hx.2)]
    push_cast
    rw [show ω * 0 + -(t * -x + t ^ 2 / 2) = -(t : ℂ) ^ 2 / 2 + t * x by ring, exp_add]
    ring

/-- **Whittaker kernel `K_{++}` of `g_2(t)`**: at `σ = -1`, for `t ≥ 0` and `Re z < 1`,
`K_{++}(w, z; g_2(t)) = Γ(1 - z) W_{(w + z - 1)/2, (w - z)/2}(t²) / (2πi t)`. At `t = 0` both sides
are `0`. -/
theorem triangularKernel_one_one_oppositeTranslationModulation (ω w : ℂ) {z : ℂ} {t : ℝ}
    (ht : 0 ≤ t) (hz : z.re < 1) :
    triangularKernel (-1) ω 1 1 w z (oppositeTranslationModulation t) =
      Gamma (1 - z) * whittakerW ((w + z - 1) / 2) ((w - z) / 2) ((t : ℂ) ^ 2) /
        (2 * π * I * t) := by
  rcases ht.eq_or_lt with rfl | ht
  · simp [triangularKernel_one]
  have hκ : 1 / 2 + (w - z) / 2 - (w + z - 1) / 2 = 1 - z := by ring
  have hS : {x : ℝ | 0 < x ∧ 0 < ((1 : ℤˣ) : ℝ) * (Real.exp (oppositeTranslationModulation t).τ *
      ((1 : ℤˣ) * x) + (oppositeTranslationModulation t).a)} = Ioi (0 + t) := by
    ext x
    simpa [← sub_eq_add_neg] using fun hx : t < x ↦ by linarith
  have hz' : 0 < (1 - z).re := by simp only [sub_re, one_re]; linarith
  -- shift the half-line `(t, ∞)` to `(0, ∞)` by `x = y + t`
  rw [triangularKernel_def, hS, ← integral_comp_add_right_Ioi,
    setIntegral_congr_fun measurableSet_Ioi (g := fun y : ℝ ↦
      cexp (-(t : ℂ) ^ 2 / 2) * ((y : ℂ) ^ (-z) * ((y : ℂ) + t) ^ (w - 1) * cexp (-(t * y)))),
    integral_const_mul, whittakerW_sq_eq_integral (by rwa [hκ]) ht, hκ,
    show (w - z) / 2 - (w + z - 1) / 2 - 1 / 2 = -z by ring,
    show (w - z) / 2 + (w + z - 1) / 2 - 1 / 2 = w - 1 by ring]
  · have := Gamma_ne_zero_of_re_pos hz'
    have : (t : ℂ) ≠ 0 := ofReal_ne_zero.mpr ht.ne'
    field_simp
  · intro y (hy : 0 < y)
    simp only [triangularCocycle_def, oppositeTranslationModulation_τ,
      oppositeTranslationModulation_a, oppositeTranslationModulation_b,
      oppositeTranslationModulation_d, Real.exp_zero, Units.val_one, Int.cast_one, one_mul,
      neg_one_mul, add_neg_cancel_right, abs_of_pos hy]
    push_cast
    rw [show ω * 0 + -(t * (y + t) + -(t ^ 2 / 2)) = -(t : ℂ) ^ 2 / 2 + -(t * y) by ring,
      exp_add]
    ring

/-- **Whittaker kernel `K_{+-}` of `g_2(t)`**: at `σ = -1`, for `t ≥ 0`, `Re w > 0` and `Re z < 1`,
`K_{+-}(w, z; g_2(t)) = Γ(w) Γ(1 - z) M_{(w + z - 1)/2, (w - z)/2}(t²) / (2πi t Γ(w - z + 1))`.
At `t = 0` both sides are `0`. -/
theorem triangularKernel_one_neg_one_oppositeTranslationModulation (ω : ℂ) {w z : ℂ} {t : ℝ}
    (ht : 0 ≤ t) (hw : 0 < w.re) (hz : z.re < 1) :
    triangularKernel (-1) ω 1 (-1) w z (oppositeTranslationModulation t) =
      Gamma w * Gamma (1 - z) * whittakerM ((w + z - 1) / 2) ((w - z) / 2) ((t : ℂ) ^ 2) /
        (2 * π * I * t * Gamma (w - z + 1)) := by
  rcases ht.eq_or_lt with rfl | ht
  · simp [triangularKernel_one]
  have hκ : 1 / 2 + (w - z) / 2 - (w + z - 1) / 2 = 1 - z := by ring
  have hκ' : 1 / 2 + (w - z) / 2 + (w + z - 1) / 2 = w := by ring
  have hS : {x : ℝ | 0 < x ∧ 0 < ((-1 : ℤˣ) : ℝ) * (Real.exp (oppositeTranslationModulation t).τ *
      ((1 : ℤˣ) * x) + (oppositeTranslationModulation t).a)} = Ioo 0 t := by
    ext x
    simp [← sub_eq_add_neg]
  have hz' : 0 < (1 - z).re := by simp only [sub_re, one_re]; linarith
  -- reflect `(0, t)` by `x = t - y`
  have hr (f : ℝ → ℂ) : ∫ x in 0..t, f x = ∫ y in 0..t, f (t - y) := by
    rw [intervalIntegral.integral_comp_sub_left, sub_self, sub_zero]
  rw [triangularKernel_def, hS, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le ht.le, hr, intervalIntegral.integral_congr (g := fun y : ℝ ↦
      cexp (-(t : ℂ) ^ 2 / 2) * ((y : ℂ) ^ (-z) * ((t : ℂ) - y) ^ (w - 1) * cexp (t * y))),
    intervalIntegral.integral_const_mul,
    whittakerM_sq_eq_integral (by rwa [hκ']) (by rwa [hκ]) ht.le, hκ, hκ',
    show (w - z) / 2 - (w + z - 1) / 2 - 1 / 2 = -z by ring,
    show (w - z) / 2 + (w + z - 1) / 2 - 1 / 2 = w - 1 by ring,
    show 1 + 2 * ((w - z) / 2) = w - z + 1 by ring]
  · obtain ⟨_, _, _⟩ := gamma_ne_zero_of_re hw hz
    have : (t : ℂ) ≠ 0 := ofReal_ne_zero.mpr ht.ne'
    field_simp
  · intro y hy
    rw [uIcc_of_le ht.le, mem_Icc] at hy
    simp only [triangularCocycle_def, oppositeTranslationModulation_τ,
      oppositeTranslationModulation_a, oppositeTranslationModulation_b,
      oppositeTranslationModulation_d, Real.exp_zero, Units.val_one, Int.cast_one, one_mul,
      neg_one_mul, ← sub_eq_add_neg, sub_sub_cancel_left, abs_neg, abs_of_nonneg hy.1]
    push_cast
    rw [show ω * 0 - (t * (t - y) + -(t ^ 2 / 2)) = -(t : ℂ) ^ 2 / 2 + t * y by ring, exp_add]
    ring

/-- The kernel `K_{+-}` of `g_1(t)` vanishes for `t ≥ 0` and every `σ`: then `x + t > 0` for all
`x > 0`. -/
theorem triangularKernel_one_neg_one_equalTranslationModulation (σ ω w z : ℂ) {t : ℝ}
    (ht : 0 ≤ t) : triangularKernel σ ω 1 (-1) w z (equalTranslationModulation t) = 0 :=
  triangularKernel_neg_eq_zero σ ω 1 w z (by simpa using ht)

/-- The kernel `K_{-+}` of `g_2(t)` vanishes for `t ≥ 0` and every `σ`: then `-x - t < 0` for all
`x > 0`. -/
theorem triangularKernel_neg_one_one_oppositeTranslationModulation (σ ω w z : ℂ) {t : ℝ}
    (ht : 0 ≤ t) : triangularKernel σ ω (-1) 1 w z (oppositeTranslationModulation t) = 0 := by
  simpa using triangularKernel_neg_eq_zero σ ω (-1) w z (g := oppositeTranslationModulation t)
    (by simpa using ht)

/-- **Reflection**: replacing `(a, d)` by `(-a, -d)` exchanges the sign indices,
`K_{εη}(w, z; (-a, b, -d, τ)) = K_{-ε,-η}(w, z; (a, b, d, τ))`. -/
theorem triangularKernel_reflect (σ ω : ℂ) (ε η : ℤˣ) (w z : ℂ) (g : TriangularGroup) :
    triangularKernel σ ω ε η w z ⟨-g.a, g.b, -g.d, g.τ⟩ =
      triangularKernel σ ω (-ε) (-η) w z g := by
  have h (x : ℝ) : Real.exp g.τ * (ε * x) + -g.a = -(Real.exp g.τ * (-ε * x) + g.a) := by ring
  simp only [triangularKernel_def, triangularCocycle_def, Units.val_neg, Int.cast_neg, h,
    abs_neg, mul_neg, neg_mul, ofReal_neg]

/-- The reflection `t ↦ -t` of `g_1(t)` exchanges the sign indices:
`K_{εη}(w, z; g_1(-t)) = K_{-ε,-η}(w, z; g_1(t))`. -/
theorem triangularKernel_equalTranslationModulation_neg (σ ω : ℂ) (ε η : ℤˣ) (w z : ℂ) (t : ℝ) :
    triangularKernel σ ω ε η w z (equalTranslationModulation (-t)) =
      triangularKernel σ ω (-ε) (-η) w z (equalTranslationModulation t) := by
  rw [← triangularKernel_reflect]
  congr 1
  ext <;> simp

/-- The reflection `t ↦ -t` of `g_2(t)` exchanges the sign indices:
`K_{εη}(w, z; g_2(-t)) = K_{-ε,-η}(w, z; g_2(t))`. -/
theorem triangularKernel_oppositeTranslationModulation_neg (σ ω : ℂ) (ε η : ℤˣ) (w z : ℂ)
    (t : ℝ) :
    triangularKernel σ ω ε η w z (oppositeTranslationModulation (-t)) =
      triangularKernel σ ω (-ε) (-η) w z (oppositeTranslationModulation t) := by
  rw [← triangularKernel_reflect]
  congr 1
  ext <;> simp

end TauCeti
