/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import TauCeti.RepresentationTheory.TriangularGroup
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import TauCeti.Analysis.SpecialFunctions.Beta.Complex
import TauCeti.Analysis.SpecialFunctions.Gamma.IntegralComplexRate

/-!
# The Mellin kernels of the triangular group and their power values

The representation `T_χ(g) f (x) = e^{ωτ + σ(dx + b)} f(e^τ x + a)` of the triangular group
(`TauCeti.triangularAction`) acts on the pair of signed Mellin transforms
`F_ε(λ) = ∫_0^∞ x^{λ - 1} f(εx) dx`, `ε = ±1`, by a `2 × 2` matrix of integral operators along
vertical lines. Writing `f(y) = f(η|y|)` with `η` the sign of `y` and inverting the Mellin
transform `F_η` at `|y|` gives the kernels

`K_{εη}(λ, μ; g) = (2πi)⁻¹ ∫ x^{λ - 1} e^{ωτ + σ(dεx + b)} |e^τ εx + a|^{-μ} dx`,

the integral running over the `x > 0` with `η(e^τ εx + a) > 0`
(Vilenkin–Klimyk, *Representation of Lie Groups and Special Functions*, Vol. 1, §5.1.3 (4)–(5),
p. 210). This file defines these kernels (`TauCeti.triangularKernel`), with the multiplier
written as `TauCeti.triangularCocycle` at the point `εx`.

On the translations `g_+(t)` and the modulations `g_-(t)` the kernels are Beta and Gamma
integrals, and their values are quotients of Gamma functions times powers of `t`
(Vilenkin–Klimyk, Vol. 1, §5.1.4 (1)–(6), pp. 211–212): for `t > 0`,

* `K_{++}(λ, μ; g_+(t)) = Γ(μ - λ) Γ(λ) t^{λ - μ} / (2πi Γ(μ))` for `0 < Re λ < Re μ`;
* `K_{-+}(λ, μ; g_+(t)) = Γ(λ) Γ(1 - μ) t^{λ - μ} / (2πi Γ(λ - μ + 1))` for `Re λ > 0`,
  `Re μ < 1`;
* `K_{--}(λ, μ; g_+(t)) = Γ(1 - μ) Γ(μ - λ) t^{λ - μ} / (2πi Γ(1 - λ))` for
  `Re λ < Re μ < 1`;
* `K_{++}(λ, μ; g_-(t)) = Γ(λ - μ) (-σt)^{μ - λ} / (2πi)` for `Re(σt) < 0`, `Re λ > Re μ`.

The kernels whose sign indices differ vanish whenever `x > 0` never moves `e^τ εx + a` to the
other side of `0`, that is whenever `ε a ≥ 0` (`TauCeti.triangularKernel_neg_eq_zero`). This gives
`K_{+-}(g_+(t)) = 0` for `t ≥ 0`, and `K_{+-}(g) = K_{-+}(g) = 0` for every `g` with `a = 0`, in
particular for the modulations `g_-(t)`.

Klimyk–Vilenkin's survey (Chapter 4, §1.4 (14)–(17), p. 206) states the same values; its (15) and
(16) omit the factor `1/(2πi)` that (14) and (17) carry, and the kernels here carry it throughout.

## Main definitions

* `TauCeti.triangularKernel σ ω ε η w z g`: the kernel `K_{εη}(w, z; g)` of `T_χ(g)`,
  `χ = (σ, ω)`, on the signed Mellin transforms.

## Main results

* `TauCeti.triangularKernel_neg_eq_zero`: `K_{ε,-ε}(g) = 0` when `ε a ≥ 0`.
* `TauCeti.triangularKernel_one_one_translationElement`,
  `TauCeti.triangularKernel_neg_one_one_translationElement`,
  `TauCeti.triangularKernel_neg_one_neg_one_translationElement`: the power kernels of `g_+(t)`.
* `TauCeti.triangularKernel_one_one_modulationElement`: the power kernel of `g_-(t)`.

## References

* N. Ja. Vilenkin and A. U. Klimyk, *Representation of Lie Groups and Special Functions*, Vol. 1,
  Kluwer, 1991, §5.1.3–§5.1.4.
* A. U. Klimyk and N. Ja. Vilenkin, *Representations of Lie groups and special functions*, in
  *Representation Theory and Noncommutative Harmonic Analysis II*, Encyclopaedia of Mathematical
  Sciences 59, Springer, 1995, Chapter 4, §1.4.

The definition of the kernel and the statements of its power values follow the conventions and
names of the lean-SFVK project (B. Braams, `lean-SFVK`, <https://github.com/bjbraams/lean-SFVK>),
`SFVK/AffineHeisenberg/Basic/Models.lean` (`triangularKernel`) and
`SFVK/AffineHeisenberg/TriangularKernels.lean`; here the multiplier is written through
`TauCeti.triangularCocycle`, and the values are derived from Mathlib's scaled Beta integral and
Tau Ceti's shifted Beta integral and Gamma integral with a complex rate.
-/

public section

noncomputable section

open Complex MeasureTheory Set
open scoped Real

namespace TauCeti

open TriangularGroup

/-- The kernel `K_{εη}(w, z; g)` of the representation `T_χ(g)`, `χ = (σ, ω)`, of the triangular
group on the signed Mellin transforms, for signs `ε, η = ±1`:
`(2πi)⁻¹ ∫ x^{w - 1} e^{ωτ + σ(dεx + b)} |e^τ εx + a|^{-z} dx`, the integral running over the
`x > 0` with `η(e^τ εx + a) > 0`. The multiplier is `triangularCocycle σ ω g (εx)`. -/
def triangularKernel (σ ω : ℂ) (ε η : ℤˣ) (w z : ℂ) (g : TriangularGroup) : ℂ :=
  (∫ x in {x : ℝ | 0 < x ∧ 0 < η * (Real.exp g.τ * (ε * x) + g.a)},
    (x : ℂ) ^ (w - 1) * triangularCocycle σ ω g (ε * x) *
      ((|Real.exp g.τ * (ε * x) + g.a| : ℝ) : ℂ) ^ (-z)) / (2 * π * I)

/-- The defining formula of `TauCeti.triangularKernel`. -/
theorem triangularKernel_def (σ ω : ℂ) (ε η : ℤˣ) (w z : ℂ) (g : TriangularGroup) :
    triangularKernel σ ω ε η w z g =
      (∫ x in {x : ℝ | 0 < x ∧ 0 < η * (Real.exp g.τ * (ε * x) + g.a)},
        (x : ℂ) ^ (w - 1) * triangularCocycle σ ω g (ε * x) *
          ((|Real.exp g.τ * (ε * x) + g.a| : ℝ) : ℂ) ^ (-z)) / (2 * π * I) := (rfl)

/-- The kernels with opposite sign indices vanish when `ε a ≥ 0`: then `e^τ εx + a` has the sign
`ε` (or vanishes) for every `x > 0`, so the domain of integration of `K_{ε,-ε}(g)` is empty. -/
theorem triangularKernel_neg_eq_zero (σ ω : ℂ) (ε : ℤˣ) (w z : ℂ) {g : TriangularGroup}
    (h : 0 ≤ (ε : ℝ) * g.a) : triangularKernel σ ω ε (-ε) w z g = 0 := by
  have hS : {x : ℝ | 0 < x ∧ 0 < ((-ε : ℤˣ) : ℝ) * (Real.exp g.τ * (ε * x) + g.a)} = ∅ := by
    refine eq_empty_of_forall_notMem fun x ⟨hx, hpos⟩ ↦ ?_
    have he := Real.exp_pos g.τ
    rcases Int.units_eq_one_or ε with rfl | rfl <;>
      simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one] at h hpos <;>
      nlinarith
  rw [triangularKernel_def, hS, Measure.restrict_empty, integral_zero_measure, zero_div]

/-- **Power kernel `K_{++}` of `g_+(t)`**: for `t > 0` and `0 < Re w < Re z`,
`K_{++}(w, z; g_+(t)) = Γ(z - w) Γ(w) t^{w - z} / (2πi Γ(z))`. -/
theorem triangularKernel_one_one_translationElement (σ ω : ℂ) {w z : ℂ} {t : ℝ} (ht : 0 < t)
    (hw : 0 < w.re) (hwz : w.re < z.re) :
    triangularKernel σ ω 1 1 w z (translationElement t) =
      Gamma (z - w) * Gamma w * (t : ℂ) ^ (w - z) / (2 * π * I * Gamma z) := by
  have hS : {x : ℝ | 0 < x ∧ 0 < ((1 : ℤˣ) : ℝ) *
      (Real.exp (translationElement t).τ * ((1 : ℤˣ) * x) + (translationElement t).a)} =
      Ioi 0 := by
    ext x
    simp only [translationElement_τ, translationElement_a, Real.exp_zero, Units.val_one,
      Int.cast_one, one_mul, mem_ofPred_eq, mem_Ioi, and_iff_left_iff_imp]
    intro hx
    linarith
  rw [triangularKernel_def, hS, setIntegral_congr_fun measurableSet_Ioi
      (g := fun x : ℝ ↦ (x : ℂ) ^ (w - 1) * ((t + x : ℝ) : ℂ) ^ (-(w + (z - w)))) ?_,
    integral_cpow_mul_add_cpow hw (by simpa using hwz) ht, neg_sub, add_sub_cancel]
  · field_simp
  · intro x hx
    simp only [mem_Ioi] at hx
    have habs : |Real.exp (translationElement t).τ * (((1 : ℤˣ) : ℝ) * x) +
        (translationElement t).a| = t + x := by
      simp only [translationElement_τ, translationElement_a, Real.exp_zero, Units.val_one,
        Int.cast_one, one_mul]
      rw [abs_of_pos (by linarith), add_comm]
    beta_reduce
    rw [habs]
    simp [triangularCocycle_def]

/-- **Power kernel `K_{-+}` of `g_+(t)`**: for `t > 0`, `Re w > 0` and `Re z < 1`,
`K_{-+}(w, z; g_+(t)) = Γ(w) Γ(1 - z) t^{w - z} / (2πi Γ(w - z + 1))`. -/
theorem triangularKernel_neg_one_one_translationElement (σ ω : ℂ) {w z : ℂ} {t : ℝ}
    (ht : 0 < t) (hw : 0 < w.re) (hz : z.re < 1) :
    triangularKernel σ ω (-1) 1 w z (translationElement t) =
      Gamma w * Gamma (1 - z) * (t : ℂ) ^ (w - z) / (2 * π * I * Gamma (w - z + 1)) := by
  have hS : {x : ℝ | 0 < x ∧ 0 < ((1 : ℤˣ) : ℝ) *
      (Real.exp (translationElement t).τ * (((-1 : ℤˣ) : ℝ) * x) + (translationElement t).a)} =
      Ioo 0 t := by
    ext x
    simp only [translationElement_τ, translationElement_a, Real.exp_zero, Units.val_neg,
      Units.val_one, Int.cast_neg, Int.cast_one, one_mul, neg_one_mul, mem_ofPred_eq, mem_Ioo]
    constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith
  have hz' : 0 < (1 - z).re := by simp only [sub_re, one_re]; linarith
  rw [triangularKernel_def, hS, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le ht.le,
    intervalIntegral.integral_congr
      (g := fun x : ℝ ↦ (x : ℂ) ^ (w - 1) * ((t : ℂ) - x) ^ (1 - z - 1)),
    betaIntegral_scaled w (1 - z) ht, betaIntegral_eq_Gamma_mul_div w (1 - z) hw hz']
  · rw [show w + (1 - z) - 1 = w - z by ring, show w + (1 - z) = w - z + 1 by ring]
    field_simp
  · intro x hx
    rw [uIcc_of_le ht.le, mem_Icc] at hx
    have habs : |Real.exp (translationElement t).τ * (((-1 : ℤˣ) : ℝ) * x) +
        (translationElement t).a| = t - x := by
      simp only [translationElement_τ, translationElement_a, Real.exp_zero, Units.val_neg,
        Units.val_one, Int.cast_neg, Int.cast_one, one_mul, neg_one_mul]
      rw [abs_of_nonneg (by linarith), neg_add_eq_sub]
    beta_reduce
    rw [habs]
    simp [triangularCocycle_def]

/-- **Power kernel `K_{--}` of `g_+(t)`**: for `t > 0` and `Re w < Re z < 1`,
`K_{--}(w, z; g_+(t)) = Γ(1 - z) Γ(z - w) t^{w - z} / (2πi Γ(1 - w))`. -/
theorem triangularKernel_neg_one_neg_one_translationElement (σ ω : ℂ) {w z : ℂ} {t : ℝ}
    (ht : 0 < t) (hwz : w.re < z.re) (hz : z.re < 1) :
    triangularKernel σ ω (-1) (-1) w z (translationElement t) =
      Gamma (1 - z) * Gamma (z - w) * (t : ℂ) ^ (w - z) / (2 * π * I * Gamma (1 - w)) := by
  have hS : {x : ℝ | 0 < x ∧ 0 < ((-1 : ℤˣ) : ℝ) *
      (Real.exp (translationElement t).τ * (((-1 : ℤˣ) : ℝ) * x) + (translationElement t).a)} =
      Ioi t := by
    ext x
    simp only [translationElement_τ, translationElement_a, Real.exp_zero, Units.val_neg,
      Units.val_one, Int.cast_neg, Int.cast_one, one_mul, neg_one_mul, mem_ofPred_eq, mem_Ioi]
    constructor
    · rintro ⟨-, h⟩
      linarith
    · intro h
      constructor <;> linarith
  -- shift the half-line `(t, ∞)` to `(0, ∞)` by `x = y + t`
  have hshift (f : ℝ → ℂ) : ∫ x in Ioi t, f x = ∫ y in Ioi 0, f (y + t) := by
    have h := (measurePreserving_add_right (volume : Measure ℝ) t).setIntegral_preimage_emb
      (measurableEmbedding_addRight t) f (Ioi t)
    rwa [preimage_add_const_Ioi, sub_self, eq_comm] at h
  have hz' : 0 < (1 - z).re := by simp only [sub_re, one_re]; linarith
  rw [triangularKernel_def, hS, hshift, setIntegral_congr_fun measurableSet_Ioi
      (g := fun y : ℝ ↦ (y : ℂ) ^ (1 - z - 1) * ((t + y : ℝ) : ℂ) ^ (-(1 - z + (z - w)))) ?_,
    integral_cpow_mul_add_cpow hz' (by simpa using hwz) ht, neg_sub,
    show 1 - z + (z - w) = 1 - w by ring]
  · field_simp
  · intro y hy
    simp only [mem_Ioi] at hy
    have habs : |Real.exp (translationElement t).τ * (((-1 : ℤˣ) : ℝ) * (y + t)) +
        (translationElement t).a| = y := by
      simp only [translationElement_τ, translationElement_a, Real.exp_zero, Units.val_neg,
        Units.val_one, Int.cast_neg, Int.cast_one, one_mul, neg_one_mul]
      rw [show -(y + t) + t = -y by ring, abs_neg, abs_of_pos hy]
    beta_reduce
    rw [habs, show 1 - z - 1 = -z by ring, show -(1 - z + (z - w)) = w - 1 by ring, add_comm t y]
    simp only [triangularCocycle_def, translationElement_τ, translationElement_b,
      translationElement_d, ofReal_zero, zero_mul, mul_zero, zero_add, exp_zero, mul_one]
    ring

/-- **Power kernel `K_{++}` of `g_-(t)`**: for `Re(σt) < 0` and `Re z < Re w`,
`K_{++}(w, z; g_-(t)) = Γ(w - z) (-σt)^{z - w} / (2πi)`. -/
theorem triangularKernel_one_one_modulationElement {σ : ℂ} (ω : ℂ) {w z : ℂ} {t : ℝ}
    (hσt : (σ * t).re < 0) (hzw : z.re < w.re) :
    triangularKernel σ ω 1 1 w z (modulationElement t) =
      Gamma (w - z) * (-σ * t) ^ (z - w) / (2 * π * I) := by
  have hS : {x : ℝ | 0 < x ∧ 0 < ((1 : ℤˣ) : ℝ) *
      (Real.exp (modulationElement t).τ * ((1 : ℤˣ) * x) + (modulationElement t).a)} =
      Ioi 0 := by
    ext x
    simp
  have hwz : 0 < (w - z).re := by simp only [sub_re]; linarith
  have hσ : 0 < (-σ * t).re := by simpa [neg_mul] using hσt
  rw [triangularKernel_def, hS, setIntegral_congr_fun measurableSet_Ioi
      (g := fun x : ℝ ↦ (x : ℂ) ^ (w - z - 1) * exp (-((-σ * t) * x))) ?_,
    integral_cpow_mul_exp_neg_mul_Ioi_of_re_pos hwz hσ, neg_sub]
  · intro x hx
    simp only [mem_Ioi] at hx
    have hx0 : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr hx.ne'
    simp only [triangularCocycle_def, modulationElement_τ, modulationElement_a,
      modulationElement_b, modulationElement_d, Real.exp_zero, Units.val_one, Int.cast_one,
      one_mul, add_zero, abs_of_pos hx, ofReal_zero, mul_zero, zero_add]
    rw [show w - z - 1 = (w - 1) + -z by ring, cpow_add _ _ hx0]
    ring_nf

end TauCeti
