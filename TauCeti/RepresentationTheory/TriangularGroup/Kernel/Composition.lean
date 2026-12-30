/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.TriangularGroup.Kernel
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import TauCeti.Analysis.SpecialFunctions.Gamma.MellinBarnes.Laplace

/-!
# Composition of the Mellin kernels of the triangular group

The kernels `K_{εη}(λ, μ; g)` of the representation `T_χ`, `χ = (σ, ω)`, of the triangular group
(`TauCeti.triangularKernel`) are formally composed by
`K_{εη}(λ, μ; g h) = ∑_ζ i ∫ K_{εζ}(λ, ν; g) K_{ζη}(ν, μ; h) ds` over a line `ν = c + is`
(Vilenkin–Klimyk, *Representation of Lie Groups and Special Functions*, Vol. 1, §5.2.4 (1), p. 219).
This file proves the formula, for `Re σ < 0`, for the two factorizations

`g_1(t) = g_-(t) · g_+(t) z(t²/2) = g_+(t) · g_-(t) z(-t²/2)`

of the elements `g_1(t) = (t, t²/2, t, 0)` (`TauCeti.TriangularGroup.equalTranslationModulation`)
into modulations `g_-(t)`, translations `g_+(t)` and central elements `z(b)`:

* `K_{++}(λ, μ; g_1(t))` along the first factorization for `0 < c < min(Re λ, Re μ)`;
* `K_{++}(λ, μ; g_1(t))` along the second factorization for `max(Re λ, Re μ) < c`;
* `K_{-+}(λ, μ; g_1(t))` along the second factorization for `Re μ < c < 1`.

In each sum one term vanishes, because `g_-(t)` maps each half-line to itself.

The kernel of `g_1(t)` is a Laplace integral at `-σt`. The Mellin–Barnes form of a Laplace integral,
`∫₀^∞ e^{-rx} φ(x) dx = (2π)⁻¹ ∫ Γ(s) r^{-s} 𝓜φ(1 - s) dy` over a line `Re s = const`
(`MellinConvergent.integral_cexp_neg_mul_smul_eq_mellinBarnes`), is the composition formula:
`Γ(s) r^{-s}` is the kernel of the modulation and `𝓜φ(1 - s)` that of the translation.

For `t ≤ 0`, and in the second factorization for `Re λ ≤ 0`, the kernel integrals diverge or have an
empty domain, and both sides are `0` by the convention for divergent integrals.

## Main results

* `TauCeti.triangularKernel_one_one_equalTranslationModulation_eq_integral_modulation_translation`,
  `TauCeti.triangularKernel_one_one_equalTranslationModulation_eq_integral_translation_modulation`,
  `TauCeti.triangularKernel_neg_one_one_equalTranslationModulation_eq_integral`: the three
  composition formulas, in this order.

## References

* N. Ja. Vilenkin and A. U. Klimyk, *Representation of Lie Groups and Special Functions*, Vol. 1,
  Kluwer, 1991, §5.2.4, pp. 219–220.
-/

public section

open Complex MeasureTheory Set
open scoped Real

namespace TauCeti

open TriangularGroup

private theorem measurableSet_kernelDomain (ε : ℤˣ) (t : ℝ) :
    MeasurableSet {x : ℝ | 0 < x ∧ 0 < ε * x + t} := by
  have h : MeasurableSet {x : ℝ | 0 < ε * x + t} := measurableSet_lt measurable_const (by fun_prop)
  rw [ofPred_and]
  exact measurableSet_Ioi.inter h

/-- The substitution `v = ε x + t` in a kernel integral over `{x > 0, ε x + t > 0}`. -/
private theorem setIntegral_eq_integral_indicator (ε : ℤˣ) (t : ℝ) (F : ℝ → ℂ) :
    ∫ x in {x : ℝ | 0 < x ∧ 0 < ε * x + t}, F x =
      ∫ v in Ioi 0, {v : ℝ | 0 < ε * (v - t)}.indicator (fun v ↦ F (ε * (v - t))) v := by
  rw [← integral_indicator (measurableSet_kernelDomain ε t), ← integral_indicator measurableSet_Ioi]
  have h (v : ℝ) : (Ioi 0).indicator
      ({v : ℝ | 0 < ε * (v - t)}.indicator fun v ↦ F (ε * (v - t))) v =
      {x : ℝ | 0 < x ∧ 0 < ε * x + t}.indicator F (ε * (v - t)) := by
    have hv : (ε : ℝ) * (ε * (v - t)) + t = v := by
      rcases Int.units_eq_one_or ε with rfl | rfl <;> simp
    simp only [indicator_apply, mem_ofPred_eq, mem_Ioi, hv]
    by_cases h₁ : 0 < v <;> by_cases h₂ : 0 < (ε : ℝ) * (v - t) <;> simp [h₁, h₂]
  simp only [h]
  rcases Int.units_eq_one_or ε with rfl | rfl
  · simpa using (integral_sub_right_eq_self (μ := volume)
      ({x : ℝ | 0 < x ∧ 0 < ((1 : ℤˣ) : ℝ) * x + t}.indicator F) t).symm
  · simpa using (integral_sub_left_eq_self
      ({x : ℝ | 0 < x ∧ 0 < ((-1 : ℤˣ) : ℝ) * x + t}.indicator F) volume t).symm

/-- The kernel `K_{ε+}` of `g_1(t)`, with its domain and multiplier written out. -/
private theorem kernel_equal (σ ω : ℂ) (ε : ℤˣ) (w z : ℂ) (t : ℝ) :
    triangularKernel σ ω ε 1 w z (equalTranslationModulation t) =
      (∫ x in {x : ℝ | 0 < x ∧ 0 < ε * x + t}, cexp (σ * (t * (ε * x) + t ^ 2 / 2)) *
        ((x : ℂ) ^ (w - 1) * ((ε * x + t : ℝ) : ℂ) ^ (-z))) / (2 * π * I) := by
  rw [triangularKernel_def]
  simp only [equalTranslationModulation_τ, equalTranslationModulation_a, Real.exp_zero, one_mul,
    Units.val_one, Int.cast_one]
  congr 1
  refine setIntegral_congr_fun (measurableSet_kernelDomain ε t) fun x hx ↦ ?_
  have hx' : 0 < ε * x + t := hx.2
  simp only [triangularCocycle_def, equalTranslationModulation_τ, equalTranslationModulation_b,
    equalTranslationModulation_d, abs_of_pos hx']
  push_cast
  ring_nf

/-- The kernel `K_{ε+}` of `g_+(t)`, with its domain written out. -/
private theorem kernel_translation (σ ω : ℂ) (ε : ℤˣ) (w z : ℂ) (t : ℝ) :
    triangularKernel σ ω ε 1 w z (translationElement t) =
      (∫ x in {x : ℝ | 0 < x ∧ 0 < ε * x + t},
        (x : ℂ) ^ (w - 1) * ((ε * x + t : ℝ) : ℂ) ^ (-z)) / (2 * π * I) := by
  rw [triangularKernel_translationElement_eq_integral]
  simp only [one_mul, Units.val_one, Int.cast_one]
  congr 1
  refine setIntegral_congr_fun (measurableSet_kernelDomain ε t) fun x hx ↦ ?_
  have hx' : 0 < ε * x + t := hx.2
  simp only [abs_of_pos hx']

private theorem setOf_one {t : ℝ} (ht : 0 < t) :
    {x : ℝ | 0 < x ∧ 0 < ((1 : ℤˣ) : ℝ) * x + t} = Ioi 0 := by
  ext x
  simpa using fun hx : 0 < x ↦ by linarith

/-- The constants in the composition formulas. If `L` is the Laplace integral of `φ` at `r`, then
`L / (2πi)` is `i ∫ (2πi)⁻² Γ(s) r^{-s} 𝓜φ(1 - s) dy` over the line `Re s = c`. -/
private theorem laplace_div_eq {φ : ℝ → ℂ} {c : ℝ} (hφ : MellinConvergent φ (1 - c)) (hc : 0 < c)
    {r : ℂ} (hr : 0 < r.re) (e : ℂ) :
    e * (∫ x in Ioi (0 : ℝ), cexp (-(r * x)) • φ x) / (2 * π * I) =
      I * ∫ y : ℝ, e * (Gamma (c + y * I) * r ^ (-((c : ℂ) + y * I)) / (2 * π * I)) *
        (mellin φ (1 - (c + y * I)) / (2 * π * I)) := by
  rw [(hφ.integral_cexp_neg_mul_smul_eq_mellinBarnes hc hr).2]
  have h (y : ℝ) : e * (Gamma (c + y * I) * r ^ (-((c : ℂ) + y * I)) / (2 * π * I)) *
      (mellin φ (1 - (c + y * I)) / (2 * π * I)) = e / (2 * π * I) ^ 2 *
        ((Gamma (c + y * I) * r ^ (-((c : ℂ) + y * I))) • mellin φ (1 - (c + y * I))) := by
    rw [smul_eq_mul]
    ring
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  simp only [h, integral_const_mul]
  generalize (∫ y : ℝ, (Gamma (c + y * I) * r ^ (-((c : ℂ) + y * I))) •
    mellin φ (1 - (c + y * I))) = J
  rw [smul_eq_mul]
  field_simp

private theorem re_neg_mul_pos {σ : ℂ} (hσ : σ.re < 0) {t : ℝ} (ht : 0 < t) :
    0 < (-σ * t).re := by
  rw [re_mul_ofReal, neg_re]
  exact mul_pos (by linarith) ht

/-- The kernel `K_{++}` of `g_+(t)` has no zeros for `t > 0` and `0 < Re w < Re z`. -/
private theorem triangularKernel_one_one_translationElement_ne_zero (σ ω : ℂ) {w z : ℂ} {t : ℝ}
    (ht : 0 < t) (hw : 0 < w.re) (hwz : w.re < z.re) :
    triangularKernel σ ω 1 1 w z (translationElement t) ≠ 0 := by
  rw [triangularKernel_one_one_translationElement σ ω ht hw hwz]
  have h₁ : Gamma (z - w) ≠ 0 := Gamma_ne_zero_of_re_pos (by rw [sub_re]; linarith)
  have h₂ : Gamma w ≠ 0 := Gamma_ne_zero_of_re_pos hw
  have h₃ : Gamma z ≠ 0 := Gamma_ne_zero_of_re_pos (by linarith)
  have h₄ : (t : ℂ) ≠ 0 := ofReal_ne_zero.2 ht.ne'
  exact div_ne_zero (mul_ne_zero (mul_ne_zero h₁ h₂) (by simp [h₄, cpow_eq_zero_iff]))
    (mul_ne_zero Complex.two_pi_I_ne_zero h₃)

private theorem compositionA {σ : ℂ} (hσ : σ.re < 0) (ω : ℂ) {w z : ℂ} {t c : ℝ} (ht : 0 < t)
    (hc : 0 < c) (hcw : c < w.re) (hcz : c < z.re) :
    triangularKernel σ ω 1 1 w z (equalTranslationModulation t) =
      ∑ η : ℤˣ, I * ∫ s : ℝ,
        triangularKernel σ ω 1 η w (c + s * I) (modulationElement t) *
          triangularKernel σ ω η 1 (c + s * I) z
            (translationElement t * centralElement (t ^ 2 / 2)) := by
  let φ : ℝ → ℂ := fun x ↦ (x : ℂ) ^ (w - 1) * ((((1 : ℤˣ) : ℝ) * x + t : ℝ) : ℂ) ^ (-z)
  have hM (s : ℂ) : mellin φ (1 - s) / (2 * π * I) =
      triangularKernel σ ω 1 1 (w - s) z (translationElement t) := by
    rw [kernel_translation, setOf_one ht]
    refine congrArg (· / _) (setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_)
    simp only [φ, smul_eq_mul]
    rw [← mul_assoc, ← cpow_add _ _ (ofReal_ne_zero.2 (ne_of_gt hx))]
    ring_nf
  have hconv : MellinConvergent φ (1 - (w.re - c : ℝ)) := by
    have hre : (w - (w.re - c : ℝ)).re = c := by simp
    have h := triangularKernel_one_one_translationElement_ne_zero σ ω ht
      (w := w - (w.re - c : ℝ)) (z := z) (by rwa [hre]) (by rwa [hre])
    exact Integrable.of_integral_ne_zero (div_ne_zero_iff.1 (hM (w.re - c : ℝ) ▸ h)).1
  have hr := re_neg_mul_pos hσ ht
  -- the other summand vanishes, because `g₋(t)` maps each half-line to itself
  have h₀ (s : ℝ) : triangularKernel σ ω 1 (-1) w (c + s * I) (modulationElement t) = 0 :=
    triangularKernel_neg_eq_zero _ _ _ _ _ (by simp)
  rw [UnitsInt.univ, Finset.sum_pair (by decide)]
  simp only [h₀, zero_mul, integral_zero, mul_zero, add_zero]
  have hL : triangularKernel σ ω 1 1 w z (equalTranslationModulation t) =
      cexp (σ * (t ^ 2 / 2 : ℝ)) * (∫ x in Ioi (0 : ℝ), cexp (-(-σ * t * x)) • φ x) /
        (2 * π * I) := by
    rw [kernel_equal, setOf_one ht, ← integral_const_mul]
    refine congrArg (· / _) (setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_)
    simp only [φ, smul_eq_mul]
    rw [← mul_assoc (cexp _) (cexp _), ← Complex.exp_add]
    congr 2
    push_cast [Units.val_one]
    ring
  rw [hL, laplace_div_eq hconv (by linarith) hr, ← integral_sub_left_eq_self _ volume w.im]
  refine congrArg (I * ·) (integral_congr_ae (.of_forall fun s ↦ ?_))
  have hs : ((w.re - c : ℝ) : ℂ) + (w.im - s : ℝ) * I = w - (c + s * I) := by
    conv_rhs => rw [← re_add_im w]
    push_cast
    ring
  beta_reduce
  rw [hs, hM, sub_sub_cancel, triangularKernel_mul_centralElement, neg_sub,
    triangularKernel_one_one_modulationElement ω (by simpa using hr) (by simpa using hcw)]
  ring

/-- The kernel `K_{-+}` of `g_-(t)` vanishes, because `g_-(t)` maps each half-line to itself. -/
private theorem kernel_modulation_neg_one (σ ω w z : ℂ) (t : ℝ) :
    triangularKernel σ ω (-1) 1 w z (modulationElement t) = 0 := by
  simpa using triangularKernel_neg_eq_zero σ ω (-1) w z (g := modulationElement t) (by simp)

private theorem compositionBC {σ : ℂ} (hσ : σ.re < 0) (ω : ℂ) (ε : ℤˣ) {w z : ℂ} {t c : ℝ}
    (ht : 0 < t) (hzc : z.re < c)
    (hne : triangularKernel σ ω ε 1 w (z + (c - z.re : ℝ)) (translationElement t) ≠ 0) :
    triangularKernel σ ω ε 1 w z (equalTranslationModulation t) =
      ∑ η : ℤˣ, I * ∫ s : ℝ,
        triangularKernel σ ω ε η w (c + s * I) (translationElement t) *
          triangularKernel σ ω η 1 (c + s * I) z
            (modulationElement t * centralElement (-(t ^ 2 / 2))) := by
  have hε : (ε : ℝ) * ε = 1 := by rcases Int.units_eq_one_or ε with rfl | rfl <;> simp
  let φ : ℝ → ℂ := {v : ℝ | 0 < ε * (v - t)}.indicator fun v ↦
    ((ε * (v - t) : ℝ) : ℂ) ^ (w - 1) * (v : ℂ) ^ (-z)
  have hM (s : ℂ) : mellin φ (1 - s) / (2 * π * I) =
      triangularKernel σ ω ε 1 w (z + s) (translationElement t) := by
    rw [kernel_translation, setIntegral_eq_integral_indicator]
    refine congrArg (· / _) (setIntegral_congr_fun measurableSet_Ioi fun v hv ↦ ?_)
    simp only [φ, indicator_apply, mem_ofPred_eq]
    split_ifs
    · rw [← mul_assoc (ε : ℝ), hε, one_mul, sub_add_cancel, smul_eq_mul, mul_left_comm,
        ← cpow_add _ _ (ofReal_ne_zero.2 (ne_of_gt hv))]
      ring_nf
    · simp
  have hconv : MellinConvergent φ (1 - (c - z.re : ℝ)) :=
    Integrable.of_integral_ne_zero (div_ne_zero_iff.1 (hM (c - z.re : ℝ) ▸ hne)).1
  have hr := re_neg_mul_pos hσ ht
  rw [UnitsInt.univ, Finset.sum_pair (by decide)]
  simp only [triangularKernel_mul_centralElement, kernel_modulation_neg_one, mul_zero,
    integral_zero, add_zero]
  have hL : triangularKernel σ ω ε 1 w z (equalTranslationModulation t) =
      cexp (σ * (-(t ^ 2 / 2) : ℝ)) * (∫ x in Ioi (0 : ℝ), cexp (-(-σ * t * x)) • φ x) /
        (2 * π * I) := by
    rw [kernel_equal, setIntegral_eq_integral_indicator, ← integral_const_mul]
    refine congrArg (· / _) (setIntegral_congr_fun measurableSet_Ioi fun v _ ↦ ?_)
    have hv : (ε : ℝ) * (ε * (v - t)) = v - t := by rw [← mul_assoc, hε, one_mul]
    have hv' : (ε : ℂ) * ((ε * (v - t) : ℝ) : ℂ) = v - t := by exact_mod_cast hv
    simp only [φ, indicator_apply, mem_ofPred_eq, hv, hv', sub_add_cancel]
    split_ifs
    · rw [smul_eq_mul, ← mul_assoc (cexp _) (cexp _), ← Complex.exp_add]
      congr 2
      push_cast
      ring
    · simp
  rw [hL, laplace_div_eq hconv (by linarith) hr, ← integral_sub_right_eq_self _ z.im]
  refine congrArg (I * ·) (integral_congr_ae (.of_forall fun s ↦ ?_))
  have hs : ((c - z.re : ℝ) : ℂ) + (s - z.im : ℝ) * I = c + s * I - z := by
    conv_rhs => rw [← re_add_im z]
    push_cast
    ring
  beta_reduce
  rw [hs, hM, add_sub_cancel, neg_sub,
    triangularKernel_one_one_modulationElement ω (by simpa using hr) (by simpa using hzc)]
  ring

/-- For `t ≤ 0` the kernel `K_{++}` of `g_1(t)` vanishes if `Re σ < 0`. -/
private theorem kernel_equal_of_nonpos {σ : ℂ} (hσ : σ.re < 0) (ω w z : ℂ) {t : ℝ} (ht : t ≤ 0) :
    triangularKernel σ ω 1 1 w z (equalTranslationModulation t) = 0 := by
  rcases ht.eq_or_lt with rfl | ht
  · simp
  · exact triangularKernel_one_one_eq_zero_of_re_mul_pos _ _ _
      (by simpa using mul_pos_of_neg_of_neg hσ ht)

/-- For `t ≤ 0` the kernel `K_{++}` of `g_-(t)` vanishes if `Re σ < 0`. -/
private theorem kernel_modulation_of_nonpos {σ : ℂ} (hσ : σ.re < 0) (ω w z : ℂ) {t : ℝ}
    (ht : t ≤ 0) : triangularKernel σ ω 1 1 w z (modulationElement t) = 0 := by
  rcases ht.eq_or_lt with rfl | ht
  · simp
  · exact triangularKernel_one_one_eq_zero_of_re_mul_pos _ _ _
      (by simpa using mul_pos_of_neg_of_neg hσ ht)

/-- If the kernel of the translation vanishes for every `ν` or that of the modulation does, then so
does the sum in the second factorization. -/
private theorem sum_eq_zero {σ ω : ℂ} {ε : ℤˣ} {w z : ℂ} {t c : ℝ}
    (h : ∀ s : ℝ, triangularKernel σ ω ε 1 w (c + s * I) (translationElement t) = 0 ∨
      triangularKernel σ ω 1 1 (c + s * I) z (modulationElement t) = 0) :
    ∑ η : ℤˣ, I * ∫ s : ℝ,
      triangularKernel σ ω ε η w (c + s * I) (translationElement t) *
        triangularKernel σ ω η 1 (c + s * I) z
          (modulationElement t * centralElement (-(t ^ 2 / 2))) = 0 := by
  have h₁ (s : ℝ) : triangularKernel σ ω ε 1 w (c + s * I) (translationElement t) *
      (cexp (σ * (-(t ^ 2 / 2) : ℝ)) *
        triangularKernel σ ω 1 1 (c + s * I) z (modulationElement t)) = 0 := by
    rcases h s with h | h <;> simp [h]
  rw [UnitsInt.univ, Finset.sum_pair (by decide)]
  simp only [triangularKernel_mul_centralElement, kernel_modulation_neg_one, h₁, mul_zero,
    integral_zero, add_zero]

/-- **Composition for `g_1(t) = g_-(t) · g_+(t) z(t²/2)`**, sign indices `++`: for `Re σ < 0` and
`0 < c < min(Re w, Re z)`, over the line `ν = c + is`,
`K_{++}(w, z; g_1(t)) = ∑_η i ∫ K_{+η}(w, ν; g_-(t)) K_{η+}(ν, z; g_+(t) z(t²/2)) ds`. -/
theorem triangularKernel_one_one_equalTranslationModulation_eq_integral_modulation_translation
    {σ : ℂ} (hσ : σ.re < 0) (ω : ℂ) {w z : ℂ} (t : ℝ) {c : ℝ} (hc : 0 < c) (hcw : c < w.re)
    (hcz : c < z.re) :
    triangularKernel σ ω 1 1 w z (equalTranslationModulation t) =
      ∑ η : ℤˣ, I * ∫ s : ℝ,
        triangularKernel σ ω 1 η w (c + s * I) (modulationElement t) *
          triangularKernel σ ω η 1 (c + s * I) z
            (translationElement t * centralElement (t ^ 2 / 2)) := by
  rcases lt_or_ge 0 t with ht | ht
  · exact compositionA hσ ω ht hc hcw hcz
  have h₀ (s : ℝ) : triangularKernel σ ω 1 (-1) w (c + s * I) (modulationElement t) = 0 :=
    triangularKernel_neg_eq_zero _ _ _ _ _ (by simp)
  rw [UnitsInt.univ, Finset.sum_pair (by decide), kernel_equal_of_nonpos hσ ω w z ht]
  simp [h₀, kernel_modulation_of_nonpos hσ ω _ _ ht]

/-- **Composition for `g_1(t) = g_+(t) · g_-(t) z(-t²/2)`**, sign indices `++`: for `Re σ < 0` and
`max(Re w, Re z) < c`, over the line `ν = c + is`,
`K_{++}(w, z; g_1(t)) = ∑_η i ∫ K_{+η}(w, ν; g_+(t)) K_{η+}(ν, z; g_-(t) z(-t²/2)) ds`. -/
theorem triangularKernel_one_one_equalTranslationModulation_eq_integral_translation_modulation
    {σ : ℂ} (hσ : σ.re < 0) (ω : ℂ) {w z : ℂ} (t : ℝ) {c : ℝ} (hwc : w.re < c) (hzc : z.re < c) :
    triangularKernel σ ω 1 1 w z (equalTranslationModulation t) =
      ∑ η : ℤˣ, I * ∫ s : ℝ,
        triangularKernel σ ω 1 η w (c + s * I) (translationElement t) *
          triangularKernel σ ω η 1 (c + s * I) z
            (modulationElement t * centralElement (-(t ^ 2 / 2))) := by
  rcases lt_or_ge 0 t with ht | ht
  · rcases lt_or_ge 0 w.re with hw | hw
    · refine compositionBC hσ ω 1 ht hzc ?_
      have hre : (z + (c - z.re : ℝ)).re = c := by simp
      exact triangularKernel_one_one_translationElement_ne_zero σ ω ht hw (by rwa [hre])
    · rw [triangularKernel_eq_zero_of_re_nonpos _ _ _ _ hw (by simpa using ht), sum_eq_zero]
      exact fun s ↦ .inl (triangularKernel_eq_zero_of_re_nonpos _ _ _ _ hw (by simpa using ht))
  · rw [kernel_equal_of_nonpos hσ ω w z ht, sum_eq_zero]
    exact fun s ↦ .inr (kernel_modulation_of_nonpos hσ ω _ _ ht)

/-- **Composition for `g_1(t) = g_+(t) · g_-(t) z(-t²/2)`**, sign indices `-+`: for `Re σ < 0` and
`Re z < c < 1`, over the line `ν = c + is`,
`K_{-+}(w, z; g_1(t)) = ∑_η i ∫ K_{-η}(w, ν; g_+(t)) K_{η+}(ν, z; g_-(t) z(-t²/2)) ds`. -/
theorem triangularKernel_neg_one_one_equalTranslationModulation_eq_integral
    {σ : ℂ} (hσ : σ.re < 0) (ω : ℂ) {w z : ℂ} (t : ℝ) {c : ℝ} (hzc : z.re < c) (hc : c < 1) :
    triangularKernel σ ω (-1) 1 w z (equalTranslationModulation t) =
      ∑ η : ℤˣ, I * ∫ s : ℝ,
        triangularKernel σ ω (-1) η w (c + s * I) (translationElement t) *
          triangularKernel σ ω η 1 (c + s * I) z
            (modulationElement t * centralElement (-(t ^ 2 / 2))) := by
  rcases lt_or_ge 0 t with ht | ht
  · rcases lt_or_ge 0 w.re with hw | hw
    · refine compositionBC hσ ω (-1) ht hzc ?_
      have hre : (z + (c - z.re : ℝ)).re = c := by simp
      rw [triangularKernel_neg_one_one_translationElement σ ω ht hw (by rwa [hre])]
      have h₁ : Gamma w ≠ 0 := Gamma_ne_zero_of_re_pos hw
      have h₂ : Gamma (1 - (z + (c - z.re : ℝ))) ≠ 0 :=
        Gamma_ne_zero_of_re_pos (by rw [sub_re, hre, one_re]; linarith)
      have h₃ : Gamma (w - (z + (c - z.re : ℝ)) + 1) ≠ 0 :=
        Gamma_ne_zero_of_re_pos (by rw [add_re, sub_re, hre, one_re]; linarith)
      have h₄ : (t : ℂ) ≠ 0 := ofReal_ne_zero.2 ht.ne'
      exact div_ne_zero (mul_ne_zero (mul_ne_zero h₁ h₂) (by simp [h₄, cpow_eq_zero_iff]))
        (mul_ne_zero Complex.two_pi_I_ne_zero h₃)
    · rw [triangularKernel_eq_zero_of_re_nonpos _ _ _ _ hw (by simpa using ht), sum_eq_zero]
      exact fun s ↦ .inl (triangularKernel_eq_zero_of_re_nonpos _ _ _ _ hw (by simpa using ht))
  · have h (z : ℂ) {g : TriangularGroup} (hg : 0 ≤ -g.a) :
        triangularKernel σ ω (-1) 1 w z g = 0 := by
      simpa using triangularKernel_neg_eq_zero σ ω (-1) w z (g := g) (by simpa using hg)
    rw [h z (by simpa using ht), sum_eq_zero]
    exact fun s ↦ .inl (h _ (by simpa using ht))

end TauCeti
