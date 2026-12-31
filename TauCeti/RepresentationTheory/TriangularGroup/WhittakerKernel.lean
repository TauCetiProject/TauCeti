/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Whittaker.W
public import TauCeti.RepresentationTheory.TriangularGroup.Kernel
import TauCeti.Analysis.SpecialFunctions.Integrability.Cpow
import TauCeti.MeasureTheory.Integral.Bochner.Basic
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

* `TauCeti.triangularKernel_one_one_equalTranslationModulation`,
  `TauCeti.triangularKernel_neg_one_one_equalTranslationModulation`,
  `TauCeti.triangularKernel_one_neg_one_equalTranslationModulation`: the kernels of `g_1(t)`.
* `TauCeti.triangularKernel_one_one_oppositeTranslationModulation`,
  `TauCeti.triangularKernel_one_neg_one_oppositeTranslationModulation`,
  `TauCeti.triangularKernel_neg_one_one_oppositeTranslationModulation`: the kernels of `g_2(t)`.
* `TauCeti.triangularKernel_equalTranslationModulation_neg`,
  `TauCeti.triangularKernel_oppositeTranslationModulation_neg`: the reflection `t ↦ -t`.

## References

* N. Ja. Vilenkin and A. U. Klimyk, *Representation of Lie Groups and Special Functions*, Vol. 1,
  Kluwer, 1991, §5.1.4.
* A. U. Klimyk and N. Ja. Vilenkin, *Representations of Lie groups and special functions*, in
  *Representation Theory and Noncommutative Harmonic Analysis II*, Encyclopaedia of Mathematical
  Sciences 59, Springer, 1995, Chapter 4, §1.4.
* NIST Digital Library of Mathematical Functions, §13.16, <https://dlmf.nist.gov/13.16>.

The statements and the route through the Whittaker integrals follow B. Braams, `lean-SFVK`,
<https://github.com/bjbraams/lean-SFVK>, `SFVK/AffineHeisenberg/TriangularKernels.lean`
(`triangularKernel_equalTranslationModulation`, `triangularKernel_oppositeTranslationModulation`);
here the conjunctions are split into separate theorems, and the integrals are those of Tau Ceti's
`Complex.whittakerW` and `Complex.whittakerM`. The helper integrals `integral_scaled_whittakerW`
and `integral_scaled_whittakerM` of that file are adapted as `Complex.whittakerW_sq_eq_integral`
and `Complex.whittakerM_sq_eq_integral`, and `triangularKernel_reflect` as
`TauCeti.triangularKernel_reflect`.
-/

public section

noncomputable section

open Complex MeasureTheory Set
open scoped Real

namespace TauCeti

open TriangularGroup

/-- **Whittaker kernel `K_{++}` of `g_1(t)`**: at `σ = -1`, for `t ≥ 0` and `Re w > 0`,
`K_{++}(w, z; g_1(t)) = Γ(w) W_{(1 - w - z)/2, (w - z)/2}(t²) / (2πi t)`. At `t = 0` both sides
are `0` (the right side through division by `0`). -/
theorem triangularKernel_one_one_equalTranslationModulation (ω : ℂ) {w : ℂ} (z : ℂ) {t : ℝ}
    (ht : 0 ≤ t) (hw : 0 < w.re) :
    triangularKernel (-1) ω 1 1 w z (equalTranslationModulation t) =
      Gamma w * whittakerW ((1 - w - z) / 2) ((w - z) / 2) ((t : ℂ) ^ 2) / (2 * π * I * t) := by
  rcases ht.eq_or_lt with rfl | ht
  · simp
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
  · simp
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
  · simp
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
  · simp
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

/-! ### Vanishing of the kernels -/

open Filter

variable {w z : ℂ} {ε : ℤˣ} {x : ℝ}

/-- For `Re w ≤ 0` and `x ≥ 0` the kernel `K_{ε+}(w, z; g_1(x))` vanishes. For `x > 0` its
integral diverges at `0`, and for `x = 0` the group element is the identity. -/
theorem triangularKernel_equalTranslationModulation_of_re_nonpos (σ ω : ℂ) (hw : w.re ≤ 0)
    (hx : 0 ≤ x) :
    triangularKernel σ ω ε 1 w z (equalTranslationModulation x) = 0 := by
  rcases hx.eq_or_lt with rfl | hx
  · simp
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

/-- For `x ≤ 0` and `Re σ < 0`, `K_{ε+}(w, z; g_1(x))` vanishes. For `ε = -1` the domain of
integration is empty. For `ε = 1` and `x < 0` the integral diverges at `∞` and is `0` by convention.
At `x = 0`, `g_1(0)` is the identity. -/
theorem triangularKernel_equalTranslationModulation_of_nonpos {σ : ℂ} (ω : ℂ)
    (hσ : σ.re < 0) (hx : x ≤ 0) :
    triangularKernel σ ω ε 1 w z (equalTranslationModulation x) = 0 := by
  rcases Int.units_eq_one_or ε with rfl | rfl
  swap
  · simpa using triangularKernel_neg_eq_zero σ ω (-1) w z (g := equalTranslationModulation x)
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
  have hc : 0 < σ.re * x / 2 := half_pos (mul_pos_of_neg_of_neg hσ hx)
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
    show σ.re * (x * y + x ^ 2 / 2) =
      σ.re * x / 2 * y + σ.re * x / 2 * (y + x) by ring, Real.exp_add]
  ring

end TauCeti
