/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Bessel.K.Basic
public import TauCeti.RepresentationTheory.HyperbolicMotionGroup.HyperbolaModel
import TauCeti.Analysis.SpecialFunctions.Bessel.K.Schlafli
import TauCeti.Analysis.SpecialFunctions.MacdonaldIntegral

/-!
# The Macdonald kernel of the hyperbola model

In the Laplace realization of the hyperbola model `T_R` of `ISO(1,1)`, a function `Φ` of the
parameter `θ` of the hyperbola is replaced by its two-sided Laplace transform
`F(λ) = ∫ Φ(θ) e^{λθ} dθ`. Boosts then act diagonally
(`TauCeti.ISO11.fourierLaplace_hyperbolaAction_boost`). The translation `g = ((r, 0), 0)`
multiplies `Φ` by `e^{-R r cosh θ}`; for `Re (R r) > 0` this becomes an integral operator in the
Laplace variable. Inverting the transform on the vertical line `Re μ = a`,

`F_g(λ) = (2π)⁻¹ ∫ (∫ e^{-R r cosh θ + (λ - a - it)θ} dθ) F(a + it) dt`,

and by Schläfli's integral the inner integral is `2 K_{λ - a - it}(R r)`, so the kernel is the
Macdonald function, `(1 / πi) K_{λ - μ}(R r) dμ` on the line `μ = a + it`. Composing with boosts
gives the kernel `e^{λψ} (1 / πi) K_{λ - μ}(R r) e^{μ(s - ψ)}` of the element
`(0, ψ)((r, 0), 0)(0, s - ψ)`.

The theorems hold for every `Φ` whose transform converges absolutely at `a`, with no continuity of
`Φ` and no integrability of `F` along the line `Re μ = a`: the inversion is applied to the function
`e^{-R r cosh θ}`, whose transform `2 K_μ(R r)` is integrable along vertical lines, and not to `Φ`.

## Main results

* `TauCeti.ISO11.fourierLaplace_hyperbolaAction_translation_of_integrable`: the translation
  `((r, 0), 0)` as an integral operator on the transform.
* `TauCeti.ISO11.fourierLaplace_hyperbolaAction_translation`: the same for continuous `Φ` with
  compact support.
* `TauCeti.ISO11.fourierLaplace_hyperbolaAction_translation_eq_integral_besselK`: the kernel is
  `π⁻¹ K_{λ - a - it}(R r) dt`.
* `TauCeti.ISO11.fourierLaplace_hyperbolaAction_boost_mul_translation_mul_boost`: the kernel of
  `(0, ψ)((r, 0), 0)(0, s - ψ)`.

## References

* N. Ja. Vilenkin and A. U. Klimyk, *Representation of Lie Groups and Special Functions*, Vol. 1,
  Kluwer, 1991, §4.2.4 (2)–(8), pp. 175–176.
* A. U. Klimyk and N. Ja. Vilenkin, *Representations of Lie Groups and Special Functions*, in
  A. A. Kirillov (ed.), *Representation Theory and Noncommutative Harmonic Analysis II*,
  Encyclopaedia of Mathematical Sciences 59, Springer, 1995, Part II, Ch. 1, §2.9 (33)–(35),
  p. 167.
* NIST *Digital Library of Mathematical Functions*, 10.32.9, <https://dlmf.nist.gov/10.32.E9>.

The statement of the translation formula is that of B. Braams, `lean-SFVK`
(<https://github.com/bjbraams/lean-SFVK>), `SFVK/MotionGroups/Hyperbola.lean`
(`fourierLaplace_hyperbolaAction_translation`). Here it is proved by inverting the two-sided Laplace
transform of `e^{-R r cosh θ}`, which Schläfli's integral identifies as `2 K_μ(R r)`, and
exchanging the integrals.
-/

public section

open Complex MeasureTheory
open scoped Real

namespace TauCeti.ISO11

/-- The line `μ = λ - (a + it)` is the vertical line `Re μ = Re λ - a`, traversed downwards. -/
private theorem sub_add_mul_I_eq (lam : ℂ) (a t : ℝ) :
    lam - (a + t * I) = (lam.re - a : ℝ) + (lam.im - t : ℝ) * I := by
  conv_lhs => rw [← re_add_im lam]
  push_cast
  ring

/-- The two-sided Laplace transform of `e^{-z cosh θ}`, which is `2 K_μ(z)`, is integrable along
vertical lines. -/
private theorem integrable_fourierLaplace_exp_neg_mul_cosh {z : ℂ} (hz : 0 < z.re) (b : ℝ) :
    Integrable fun u : ℝ ↦ fourierLaplace (fun θ ↦ cexp (-z * Real.cosh θ)) (b + u * I) := by
  have hK (μ : ℂ) : fourierLaplace (fun θ ↦ cexp (-z * Real.cosh θ)) μ = 2 * besselK μ z := by
    simp only [two_mul_besselK_eq_integral μ hz, fourierLaplace_def, Complex.exp_add]
  simp only [hK]
  exact (verticalIntegrable_besselK hz b).const_mul 2

/-- The function `e^{-z cosh θ}` is recovered from its two-sided Laplace transform on the line
`μ = λ - (a + it)`. -/
private theorem fourierLaplace_exp_neg_mul_cosh_inversion {z : ℂ} (hz : 0 < z.re) (lam : ℂ)
    (a θ : ℝ) :
    (2 * π)⁻¹ * ∫ t : ℝ, fourierLaplace (fun θ ↦ cexp (-z * Real.cosh θ)) (lam - (a + t * I)) *
      cexp (-(lam - (a + t * I)) * θ) = cexp (-z * Real.cosh θ) := by
  simp only [sub_add_mul_I_eq]
  rw [integral_sub_left_eq_self (fun u : ℝ ↦
    fourierLaplace (fun θ ↦ cexp (-z * Real.cosh θ)) ((lam.re - a : ℝ) + u * I) *
      cexp (-((lam.re - a : ℝ) + u * I) * θ)) volume lam.im]
  refine fourierLaplace_inversion (Φ := fun θ ↦ cexp (-z * Real.cosh θ)) (by fun_prop)
    ((integrable_exp_mul_mul_exp_neg_mul_cosh hz (lam.re - a : ℝ)).congr (.of_forall fun θ ↦ ?_))
    (integrable_fourierLaplace_exp_neg_mul_cosh hz _)
  simp only [neg_mul]
  exact mul_comm _ _

/-- **Translations act by an integral kernel** in the Laplace realization: for `Re R · r > 0` and
every `Φ` whose transform converges absolutely at `a`,
`F_g(λ) = (2π)⁻¹ ∫ (∫ e^{-R r cosh θ + (λ - a - it)θ} dθ) F(a + it) dt` for `g = ((r, 0), 0)`. -/
theorem fourierLaplace_hyperbolaAction_translation_of_integrable {R : ℂ} {r : ℝ}
    (hRr : 0 < R.re * r) {a : ℝ} {Φ : ℝ → ℂ}
    (hi : Integrable fun θ : ℝ ↦ Φ θ * cexp (a * θ)) (lam : ℂ) :
    fourierLaplace (hyperbolaAction R ⟨(r, 0), 0⟩ Φ) lam =
      (2 * π)⁻¹ * ∫ t : ℝ,
        (∫ θ : ℝ, cexp (-R * r * Real.cosh θ + (lam - (a + t * I)) * θ)) *
          fourierLaplace Φ (a + t * I) := by
  have hre : 0 < (R * r).re := by rwa [re_mul_ofReal]
  -- the multiplier `Ψ` of the translation, whose transform is the inner integral
  set Ψ : ℝ → ℂ := fun θ ↦ cexp (-(R * r) * Real.cosh θ) with hΨ
  have hΨF (μ : ℂ) : ∫ θ : ℝ, cexp (-R * r * Real.cosh θ + μ * θ) = fourierLaplace Ψ μ := by
    simp only [fourierLaplace_def, hΨ, Complex.exp_add, neg_mul]
  -- the integrand of the double integral, integrable on the plane: up to a factor of modulus `1`
  -- it is a product of integrable functions of `θ` and `t`
  set K : ℝ → ℝ → ℂ := fun θ t ↦
    fourierLaplace Ψ (lam - (a + t * I)) * (Φ θ * cexp ((a + t * I) * θ)) with hK
  have hKint : Integrable (Function.uncurry K) (volume.prod volume) := by
    have hG : Integrable fun t : ℝ ↦ fourierLaplace Ψ (lam - (a + t * I)) := by
      simp only [sub_add_mul_I_eq]
      exact (integrable_fourierLaplace_exp_neg_mul_cosh hre _).comp_sub_left lam.im
    refine ((hi.mul_prod hG).bdd_mul (c := 1) (f := fun p : ℝ × ℝ ↦ cexp (p.2 * p.1 * I))
      (Continuous.aestronglyMeasurable (by fun_prop)) (.of_forall fun p ↦ ?_)).congr
      (.of_forall fun p ↦ ?_)
    · rw [← ofReal_mul, norm_exp_ofReal_mul_I]
    · simp only [Function.uncurry, hK, add_mul, Complex.exp_add]
      ring_nf
  have hpt (θ : ℝ) : hyperbolaAction R ⟨(r, 0), 0⟩ Φ θ * cexp (lam * θ) =
      (2 * π)⁻¹ * ∫ t : ℝ, K θ t := by
    have hKθ (t : ℝ) : K θ t = fourierLaplace Ψ (lam - (a + t * I)) *
        cexp (-(lam - (a + t * I)) * θ) * (Φ θ * cexp (lam * θ)) := by
      simp only [hK]
      rw [show (a + t * I) * (θ : ℂ) = -(lam - (a + t * I)) * θ + lam * θ by ring, Complex.exp_add]
      ring
    simp only [hKθ]
    rw [integral_mul_const, ← mul_assoc, fourierLaplace_exp_neg_mul_cosh_inversion hre,
      hyperbolaAction_apply, hyperbolaMultiplier_def]
    simp only [zero_mul, sub_zero, ofReal_mul, neg_mul, ← mul_assoc]
  rw [fourierLaplace_def, integral_congr_ae (.of_forall hpt), integral_const_mul,
    integral_integral_swap hKint]
  simp only [hK, hΨF, integral_const_mul, ← fourierLaplace_def]

/-- **Translations act by an integral kernel** in the Laplace realization, for continuous `Φ` with
compact support: for `Re R · r > 0` and real `a`,
`F_g(λ) = (2π)⁻¹ ∫ (∫ e^{-R r cosh θ + (λ - a - it)θ} dθ) F(a + it) dt` for `g = ((r, 0), 0)`. -/
theorem fourierLaplace_hyperbolaAction_translation {R : ℂ} {r : ℝ} (hRr : 0 < R.re * r) (a : ℝ)
    {Φ : ℝ → ℂ} (hΦ : Continuous Φ) (hc : HasCompactSupport Φ) (lam : ℂ) :
    fourierLaplace (hyperbolaAction R ⟨(r, 0), 0⟩ Φ) lam =
      (2 * π)⁻¹ * ∫ t : ℝ,
        (∫ θ : ℝ, cexp (-R * r * Real.cosh θ + (lam - (a + t * I)) * θ)) *
          fourierLaplace Φ (a + t * I) :=
  fourierLaplace_hyperbolaAction_translation_of_integrable hRr
    ((hΦ.mul (by fun_prop)).integrable_of_hasCompactSupport hc.mul_right) lam

/-- **Translations act by the Macdonald kernel** in the Laplace realization: under the hypotheses
of `TauCeti.ISO11.fourierLaplace_hyperbolaAction_translation_of_integrable`,
`F_g(λ) = π⁻¹ ∫ K_{λ - a - it}(R r) F(a + it) dt` for `g = ((r, 0), 0)`, that is the kernel
`(1 / πi) K_{λ - μ}(R r) dμ` on the line `μ = a + it`. -/
theorem fourierLaplace_hyperbolaAction_translation_eq_integral_besselK {R : ℂ} {r : ℝ}
    (hRr : 0 < R.re * r) {a : ℝ} {Φ : ℝ → ℂ}
    (hi : Integrable fun θ : ℝ ↦ Φ θ * cexp (a * θ)) (lam : ℂ) :
    fourierLaplace (hyperbolaAction R ⟨(r, 0), 0⟩ Φ) lam =
      π⁻¹ * ∫ t : ℝ, besselK (lam - (a + t * I)) (R * r) * fourierLaplace Φ (a + t * I) := by
  have hre : 0 < (R * r).re := by rwa [re_mul_ofReal]
  have hinner (t : ℝ) : ∫ θ : ℝ, cexp (-R * r * Real.cosh θ + (lam - (a + t * I)) * θ) =
      2 * besselK (lam - (a + t * I)) (R * r) := by
    rw [two_mul_besselK_eq_integral _ hre]
    simp only [neg_mul]
  simp_rw [fourierLaplace_hyperbolaAction_translation_of_integrable hRr hi, hinner,
    mul_assoc, integral_const_mul, ← mul_assoc]
  congr 1
  push_cast
  ring

/-- **The kernel of `(0, ψ)((r, 0), 0)(0, s - ψ)`** in the Laplace realization: under the
hypotheses of `TauCeti.ISO11.fourierLaplace_hyperbolaAction_translation_of_integrable`, this
element (which lies in the semigroup `|a₂| < a₁` when `r > 0`) acts by
`F_g(λ) = π⁻¹ ∫ e^{λψ} K_{λ - a - it}(R r) e^{(a + it)(s - ψ)} F(a + it) dt`, the kernel
`e^{λψ} (1 / πi) K_{λ - μ}(R r) e^{μ(s - ψ)} dμ` on the line `μ = a + it`. -/
theorem fourierLaplace_hyperbolaAction_boost_mul_translation_mul_boost {R : ℂ} {r : ℝ}
    (hRr : 0 < R.re * r) {a : ℝ} {Φ : ℝ → ℂ}
    (hi : Integrable fun θ : ℝ ↦ Φ θ * cexp (a * θ)) (ψ s : ℝ) (lam : ℂ) :
    fourierLaplace (hyperbolaAction R (⟨0, ψ⟩ * ⟨(r, 0), 0⟩ * ⟨0, s - ψ⟩) Φ) lam =
      π⁻¹ * ∫ t : ℝ, cexp (lam * ψ) * besselK (lam - (a + t * I)) (R * r) *
        cexp ((a + t * I) * (s - ψ)) * fourierLaplace Φ (a + t * I) := by
  set c := s - ψ
  -- the boost `(0, c)` shifts `Φ` by `c`, which preserves the convergence at `a`
  have hshift : hyperbolaAction R ⟨0, c⟩ Φ = fun θ ↦ Φ (θ - c) :=
    funext (hyperbolaAction_boost R c Φ)
  have hic : Integrable fun θ : ℝ ↦ hyperbolaAction R ⟨0, c⟩ Φ θ * cexp (a * θ) := by
    refine ((hi.comp_sub_right c).const_mul (cexp (a * c))).congr (.of_forall fun θ ↦ ?_)
    simp only [hshift]
    rw [mul_left_comm, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  rw [hyperbolaAction_mul, hyperbolaAction_mul, fourierLaplace_hyperbolaAction_boost,
    fourierLaplace_hyperbolaAction_translation_eq_integral_besselK hRr hic, mul_left_comm,
    ← integral_const_mul]
  simp_rw [fourierLaplace_hyperbolaAction_boost]
  congr 1
  refine integral_congr_ae (.of_forall fun t ↦ ?_)
  simp only [c]
  push_cast
  ring

end TauCeti.ISO11
