/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import TauCeti.GroupTheory.SpecificGroups.Triangular
import TauCeti.Analysis.SpecialFunctions.Beta.Complex
import TauCeti.Analysis.SpecialFunctions.Gamma.IntegralComplexRate

/-!
# The signed Mellin kernels of the triangular group and their power values

The triangular group `TauCeti.TriangularGroup` of the matrices
`[[1, a, b], [0, e^τ, d], [0, 0, 1]]` acts on functions on `ℝ` through the operators
`(T_χ(g) f)(x) = e^{ωτ + σ(dx + b)} f(e^τ x + a)`, `χ = (σ, ω)`. In the realization by the signed
Mellin transforms `F_±(λ) = ∫_0^∞ x^{λ-1} f(±x) dx`, the operator `T_χ(g)` is given by the matrix
kernel

  `K_{εη}(λ, μ; χ, g) = e^{ωτ + σb} / (2πi) · ∫ x^{λ-1} e^{σdεx} |e^τ εx + a|^{-μ} dx`,

the integral running over the `x > 0` with `η(e^τ εx + a) > 0`, for signs `ε, η = ±1`
(Vilenkin–Klimyk, Vol. 1, §5.1.3 (4)–(5), p. 210). This file defines the kernel and evaluates it
on the one-parameter subgroups of translations `g₊(t) = (t, 0, 0, 0)` and modulations
`g₋(t) = (0, 0, t, 0)`, where the integrals are Beta and Gamma integrals (Vilenkin–Klimyk, Vol. 1,
§5.1.4 (1)–(6), pp. 211–212; Klimyk–Vilenkin, Chapter 4, §1.4 (14)–(17), p. 206).

The integral is a Bochner integral, so outside the stated ranges of `λ` and `μ`, where the
integrand is not integrable, the kernel takes the junk value `0`.

## Main definitions

* `TauCeti.triangularKernel σ ω ε η λ μ g`: the kernel `K_{εη}(λ, μ; χ, g)`.

## Main results

* `TauCeti.triangularKernel_one_neg_one_of_nonneg`,
  `TauCeti.triangularKernel_neg_one_one_of_nonpos`: `K_{+-}(g) = 0` for `a ≥ 0` and
  `K_{-+}(g) = 0` for `a ≤ 0`, since the domain of integration is empty.
* `TauCeti.triangularKernel_translationElement`: for `t > 0`,
  `K_{++}(g₊(t)) = Γ(μ - λ) Γ(λ) t^{λ-μ} / (2πi Γ(μ))` for `0 < Re λ < Re μ`,
  `K_{-+}(g₊(t)) = Γ(λ) Γ(1 - μ) t^{λ-μ} / (2πi Γ(λ - μ + 1))` for `Re λ > 0`, `Re μ < 1`,
  `K_{--}(g₊(t)) = Γ(1 - μ) Γ(μ - λ) t^{λ-μ} / (2πi Γ(1 - λ))` for `Re λ < Re μ < 1`, and
  `K_{+-}(g₊(t)) = 0`.
* `TauCeti.triangularKernel_modulationElement`: for `Re(σt) < 0` and `Re μ < Re λ`,
  `K_{++}(g₋(t)) = Γ(λ - μ) (-σt)^{μ-λ} / (2πi)`, and `K_{+-}(g₋(t)) = K_{-+}(g₋(t)) = 0`.

Klimyk–Vilenkin's (15)–(16) omit the factor `1/(2πi)` that their (14) and (17) carry; the
kernels here carry it throughout. The proofs are adapted from B. Braams, `lean-SFVK`, file
`SFVK/AffineHeisenberg/TriangularKernels.lean`, <https://github.com/bjbraams/lean-SFVK>.

## References

* N. Ja. Vilenkin and A. U. Klimyk, *Representation of Lie Groups and Special Functions*, Vol. 1,
  Kluwer, 1991, §§5.1.3–5.1.4.
* A. U. Klimyk and N. Ja. Vilenkin, *Representations of Lie groups and special functions*, in
  *Representation Theory and Noncommutative Harmonic Analysis II*, Encyclopaedia of Mathematical
  Sciences 59, Springer, 1995, Chapter 4, §1.4.
-/

public section

noncomputable section

open MeasureTheory Set Complex
open scoped Real

namespace TauCeti

open TriangularGroup

/-- The matrix kernel `K_{εη}(λ, μ; χ, g)` of the triangular group in the signed Mellin
realization: `e^{ωτ + σb} / (2πi)` times the integral of `x^{λ-1} e^{σdεx} |e^τ εx + a|^{-μ}`
over the `x > 0` with `η(e^τ εx + a) > 0`. Where the integrand is not integrable, the integral,
and hence the kernel, is `0`. -/
def triangularKernel (σ ω : ℂ) (ε η : ℤˣ) (lam μ : ℂ) (g : TriangularGroup) : ℂ :=
  exp (ω * g.τ + σ * g.b) / (2 * π * I) *
    ∫ x in Ioi (0 : ℝ) ∩ {x | 0 < ((η : ℤ) : ℝ) * (Real.exp g.τ * ((ε : ℤ) : ℝ) * x + g.a)},
      (x : ℂ) ^ (lam - 1) * exp (σ * g.d * ((ε : ℤ) : ℂ) * x) *
        ((|Real.exp g.τ * ((ε : ℤ) : ℝ) * x + g.a| : ℝ) : ℂ) ^ (-μ)

/-- The defining formula of `triangularKernel`. -/
theorem triangularKernel_def (σ ω : ℂ) (ε η : ℤˣ) (lam μ : ℂ) (g : TriangularGroup) :
    triangularKernel σ ω ε η lam μ g =
      exp (ω * g.τ + σ * g.b) / (2 * π * I) *
        ∫ x in Ioi (0 : ℝ) ∩ {x | 0 < ((η : ℤ) : ℝ) * (Real.exp g.τ * ((ε : ℤ) : ℝ) * x + g.a)},
          (x : ℂ) ^ (lam - 1) * exp (σ * g.d * ((ε : ℤ) : ℂ) * x) *
            ((|Real.exp g.τ * ((ε : ℤ) : ℝ) * x + g.a| : ℝ) : ℂ) ^ (-μ) := by
  rw [triangularKernel]

/-- The kernel vanishes when its domain of integration is empty. -/
private theorem triangularKernel_of_eq_empty (σ ω : ℂ) {ε η : ℤˣ} (lam μ : ℂ)
    {g : TriangularGroup}
    (h : Ioi (0 : ℝ) ∩ {x | 0 < ((η : ℤ) : ℝ) * (Real.exp g.τ * ((ε : ℤ) : ℝ) * x + g.a)} = ∅) :
    triangularKernel σ ω ε η lam μ g = 0 := by
  rw [triangularKernel_def, h, Measure.restrict_empty, integral_zero_measure, mul_zero]

/-- `K_{+-}(g) = 0` when `a ≥ 0`: no `x > 0` has `e^τ x + a < 0`. -/
theorem triangularKernel_one_neg_one_of_nonneg (σ ω lam μ : ℂ) {g : TriangularGroup}
    (hg : 0 ≤ g.a) : triangularKernel σ ω 1 (-1) lam μ g = 0 := by
  refine triangularKernel_of_eq_empty σ ω lam μ (eq_empty_of_forall_notMem fun x hx ↦ ?_)
  have hpos : 0 < Real.exp g.τ * x := mul_pos (Real.exp_pos _) hx.1
  have h := hx.2
  simp only [mem_ofPred_eq, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one,
    mul_one] at h
  linarith

/-- `K_{-+}(g) = 0` when `a ≤ 0`: no `x > 0` has `-e^τ x + a > 0`. -/
theorem triangularKernel_neg_one_one_of_nonpos (σ ω lam μ : ℂ) {g : TriangularGroup}
    (hg : g.a ≤ 0) : triangularKernel σ ω (-1) 1 lam μ g = 0 := by
  refine triangularKernel_of_eq_empty σ ω lam μ (eq_empty_of_forall_notMem fun x hx ↦ ?_)
  have hpos : 0 < Real.exp g.τ * x := mul_pos (Real.exp_pos _) hx.1
  have h := hx.2
  simp only [mem_ofPred_eq, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one,
    mul_neg, mul_one, one_mul] at h
  linarith

/-- On a translation `g₊(t)` the kernel is `1/(2πi)` times the integral of
`x^{λ-1} |εx + t|^{-μ}` over the `x > 0` with `η(εx + t) > 0`. -/
private theorem triangularKernel_translationElement_eq (σ ω : ℂ) (ε η : ℤˣ) (lam μ : ℂ)
    (t : ℝ) :
    triangularKernel σ ω ε η lam μ (translationElement t) =
      (∫ x in Ioi (0 : ℝ) ∩ {x | 0 < ((η : ℤ) : ℝ) * (((ε : ℤ) : ℝ) * x + t)},
        (x : ℂ) ^ (lam - 1) * ((|((ε : ℤ) : ℝ) * x + t| : ℝ) : ℂ) ^ (-μ)) / (2 * π * I) := by
  simp only [triangularKernel_def, translationElement_a, translationElement_b,
    translationElement_d, translationElement_τ, Real.exp_zero, one_mul, ofReal_zero, mul_zero,
    zero_mul, add_zero, Complex.exp_zero, mul_one]
  ring

/-- §5.1.4 (1): `K_{++}(g₊(t))` is a Beta integral of the second kind. -/
private theorem triangularKernel_one_one_translationElement (σ ω lam μ : ℂ) {t : ℝ}
    (ht : 0 < t) (hlm : lam.re < μ.re) (hlam : 0 < lam.re) :
    triangularKernel σ ω 1 1 lam μ (translationElement t) =
      Gamma (μ - lam) * Gamma lam / (2 * π * I * Gamma μ) * (t : ℂ) ^ (lam - μ) := by
  have hset : Ioi (0 : ℝ) ∩ {x | 0 < ((1 : ℤˣ) : ℤ) * (((1 : ℤˣ) : ℤ) * x + t)} = Ioi 0 := by
    refine inter_eq_left.2 fun x hx ↦ ?_
    simp only [mem_ofPred_eq, Units.val_one, Int.cast_one, one_mul]
    linarith [mem_Ioi.1 hx]
  rw [triangularKernel_translationElement_eq, hset,
    setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ by
      rw [Units.val_one, Int.cast_one, one_mul, abs_of_pos (by linarith [mem_Ioi.1 hx]),
        add_comm, show -μ = -(lam + (μ - lam)) by ring],
    integral_cpow_mul_add_cpow hlam (by simpa using hlm) ht,
    show lam + (μ - lam) = μ by ring, neg_sub]
  ring

/-- §5.1.4 (2): `K_{-+}(g₊(t))` is a Beta integral over `(0, t)`. -/
private theorem triangularKernel_neg_one_one_translationElement (σ ω lam μ : ℂ) {t : ℝ}
    (ht : 0 < t) (hlam : 0 < lam.re) (hμ : μ.re < 1) :
    triangularKernel σ ω (-1) 1 lam μ (translationElement t) =
      Gamma lam * Gamma (1 - μ) / (2 * π * I * Gamma (lam - μ + 1)) * (t : ℂ) ^ (lam - μ) := by
  have hset : Ioi (0 : ℝ) ∩ {x | 0 < ((1 : ℤˣ) : ℤ) * (((-1 : ℤˣ) : ℤ) * x + t)} = Ioo 0 t := by
    ext x
    simp only [mem_inter_iff, mem_Ioi, mem_ofPred_eq, mem_Ioo, Units.val_one, Units.val_neg,
      Int.cast_one, Int.cast_neg, one_mul, neg_one_mul]
    constructor <;> rintro ⟨h₁, h₂⟩ <;> exact ⟨h₁, by linarith⟩
  have hB := betaIntegral_scaled lam (1 - μ) ht
  rw [intervalIntegral.integral_of_le ht.le, integral_Ioc_eq_integral_Ioo,
    betaIntegral_eq_Gamma_mul_div _ _ hlam (by simpa using hμ),
    show 1 - μ - 1 = -μ by ring, show lam + (1 - μ) - 1 = lam - μ by ring,
    show lam + (1 - μ) = lam - μ + 1 by ring] at hB
  rw [triangularKernel_translationElement_eq, hset,
    setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ by
      rw [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_mul,
        neg_add_eq_sub, abs_of_pos (sub_pos.2 hx.2), ofReal_sub],
    hB]
  ring

/-- §5.1.4 (3): `K_{--}(g₊(t))` is a Beta integral over `(t, ∞)`. -/
private theorem triangularKernel_neg_one_neg_one_translationElement (σ ω lam μ : ℂ) {t : ℝ}
    (ht : 0 < t) (hlm : lam.re < μ.re) (hμ : μ.re < 1) :
    triangularKernel σ ω (-1) (-1) lam μ (translationElement t) =
      Gamma (1 - μ) * Gamma (μ - lam) / (2 * π * I * Gamma (1 - lam)) *
        (t : ℂ) ^ (lam - μ) := by
  have hset : Ioi (0 : ℝ) ∩ {x | 0 < ((-1 : ℤˣ) : ℤ) * (((-1 : ℤˣ) : ℤ) * x + t)} = Ioi t := by
    ext x
    simp only [mem_inter_iff, mem_Ioi, mem_ofPred_eq, Units.val_neg, Units.val_one,
      Int.cast_neg, Int.cast_one, neg_one_mul]
    constructor
    · rintro ⟨-, hx⟩
      linarith
    · intro hx
      exact ⟨by linarith, by linarith⟩
  -- the translation `x = y + t` moves the domain `(t, ∞)` to `(0, ∞)`
  have htr := (measurePreserving_add_right volume t).setIntegral_preimage_emb
    (MeasurableEquiv.addRight t).measurableEmbedding
    (fun x : ℝ ↦ (x : ℂ) ^ (lam - 1) *
      ((|((-1 : ℤˣ) : ℤ) * x + t| : ℝ) : ℂ) ^ (-μ)) (Ioi t)
  rw [preimage_add_const_Ioi, sub_self] at htr
  rw [triangularKernel_translationElement_eq, hset, ← htr,
    setIntegral_congr_fun measurableSet_Ioi fun y hy ↦ by
      rw [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_mul,
        show -(y + t) + t = -y by ring, abs_neg, abs_of_pos (mem_Ioi.1 hy), mul_comm,
        add_comm y t, show -μ = 1 - μ - 1 by ring,
        show lam - 1 = -(1 - μ + (μ - lam)) by ring],
    integral_cpow_mul_add_cpow (by simpa using hμ) (by simpa using hlm) ht,
    show 1 - μ + (μ - lam) = 1 - lam by ring, neg_sub]
  ring

/-- **Kernels of the translations** `g₊(t)`, `t > 0` (Vilenkin–Klimyk, Vol. 1, §5.1.4 (1)–(3),
p. 211): `K_{++} = Γ(μ - λ) Γ(λ) t^{λ-μ} / (2πi Γ(μ))` for `0 < Re λ < Re μ`;
`K_{-+} = Γ(λ) Γ(1 - μ) t^{λ-μ} / (2πi Γ(λ - μ + 1))` for `Re λ > 0`, `Re μ < 1`;
`K_{--} = Γ(1 - μ) Γ(μ - λ) t^{λ-μ} / (2πi Γ(1 - λ))` for `Re λ < Re μ < 1`; and `K_{+-} = 0`. -/
theorem triangularKernel_translationElement (σ ω lam μ : ℂ) (t : ℝ) (ht : 0 < t) :
    (lam.re < μ.re → 0 < lam.re →
      triangularKernel σ ω 1 1 lam μ (translationElement t) =
        Gamma (μ - lam) * Gamma lam / (2 * π * I * Gamma μ) * (t : ℂ) ^ (lam - μ)) ∧
    (0 < lam.re → μ.re < 1 →
      triangularKernel σ ω (-1) 1 lam μ (translationElement t) =
        Gamma lam * Gamma (1 - μ) / (2 * π * I * Gamma (lam - μ + 1)) *
          (t : ℂ) ^ (lam - μ)) ∧
    (lam.re < μ.re → μ.re < 1 →
      triangularKernel σ ω (-1) (-1) lam μ (translationElement t) =
        Gamma (1 - μ) * Gamma (μ - lam) / (2 * π * I * Gamma (1 - lam)) *
          (t : ℂ) ^ (lam - μ)) ∧
    triangularKernel σ ω 1 (-1) lam μ (translationElement t) = 0 :=
  ⟨triangularKernel_one_one_translationElement σ ω lam μ ht,
    triangularKernel_neg_one_one_translationElement σ ω lam μ ht,
    triangularKernel_neg_one_neg_one_translationElement σ ω lam μ ht,
    triangularKernel_one_neg_one_of_nonneg σ ω lam μ (by simpa using ht.le)⟩

/-- **Kernels of the modulations** `g₋(t)` (Vilenkin–Klimyk, Vol. 1, §5.1.4 (4)–(6), p. 212):
for `Re(σt) < 0` and `Re μ < Re λ`, `K_{++}(g₋(t)) = Γ(λ - μ) (-σt)^{μ-λ} / (2πi)`, a Gamma
integral, and `K_{+-}(g₋(t)) = K_{-+}(g₋(t)) = 0`. -/
theorem triangularKernel_modulationElement (σ ω lam μ : ℂ) (t : ℝ) (hσt : (σ * t).re < 0)
    (hlm : μ.re < lam.re) :
    triangularKernel σ ω 1 1 lam μ (modulationElement t) =
      Gamma (lam - μ) * (-σ * t) ^ (μ - lam) / (2 * π * I) ∧
    triangularKernel σ ω 1 (-1) lam μ (modulationElement t) = 0 ∧
    triangularKernel σ ω (-1) 1 lam μ (modulationElement t) = 0 := by
  refine ⟨?_, triangularKernel_one_neg_one_of_nonneg σ ω lam μ (by simp),
    triangularKernel_neg_one_one_of_nonpos σ ω lam μ (by simp)⟩
  have hset : Ioi (0 : ℝ) ∩ {x | 0 < ((1 : ℤˣ) : ℤ) * (Real.exp (modulationElement t).τ *
      ((1 : ℤˣ) : ℤ) * x + (modulationElement t).a)} = Ioi 0 := by
    refine inter_eq_left.2 fun x hx ↦ ?_
    simpa using hx
  rw [triangularKernel_def, hset, setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ by
      have hx0 : (x : ℂ) ≠ 0 := ofReal_ne_zero.2 (ne_of_gt hx)
      simp only [modulationElement_a, modulationElement_d, modulationElement_τ, Real.exp_zero,
        Units.val_one, Int.cast_one, one_mul, mul_one, add_zero, abs_of_pos (mem_Ioi.1 hx)]
      rw [mul_right_comm, ← cpow_add _ _ hx0, show lam - 1 + -μ = lam - μ - 1 by ring,
        show σ * (t : ℂ) * x = -(-σ * t * x) by ring],
    integral_cpow_mul_exp_neg_mul_Ioi_of_re_pos (by simpa using hlm)
      (by simpa [neg_mul] using hσt)]
  simp only [modulationElement_b, modulationElement_τ, ofReal_zero, mul_zero, add_zero,
    Complex.exp_zero, neg_sub]
  ring

end TauCeti
