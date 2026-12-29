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

The theorems are stated for continuous `Φ` whose transform converges absolutely at `a` and is
integrable along the line `Re μ = a`; by `TauCeti.integrable_fourierLaplace_add_mul_I` every
smooth `Φ` with compact support qualifies.

## Main results

* `TauCeti.ISO11.fourierLaplace_hyperbolaAction_translation_of_integrable`: the translation
  `((r, 0), 0)` as an integral operator on the transform.
* `TauCeti.ISO11.fourierLaplace_hyperbolaAction_translation`: the same for smooth `Φ` with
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
transform and exchanging the integrals; Schläfli's integral then identifies the inner integral as
`2 K_{λ - a - it}(R r)`.
-/

public section

open Complex MeasureTheory
open scoped Real ContDiff

namespace TauCeti.ISO11

/-- **Translations act by an integral kernel** in the Laplace realization: for `Re R · r > 0`,
continuous `Φ` whose transform converges absolutely at `a` and is integrable along the line
`Re μ = a`,
`F_g(λ) = (2π)⁻¹ ∫ (∫ e^{-R r cosh θ + (λ - a - it)θ} dθ) F(a + it) dt` for `g = ((r, 0), 0)`. -/
theorem fourierLaplace_hyperbolaAction_translation_of_integrable {R : ℂ} {r : ℝ}
    (hRr : 0 < R.re * r) {a : ℝ} {Φ : ℝ → ℂ} (hΦ : Continuous Φ)
    (hi : Integrable fun θ : ℝ ↦ Φ θ * cexp (a * θ))
    (hF : Integrable fun t : ℝ ↦ fourierLaplace Φ (a + t * I)) (lam : ℂ) :
    fourierLaplace (hyperbolaAction R ⟨(r, 0), 0⟩ Φ) lam =
      (2 * π)⁻¹ * ∫ t : ℝ,
        (∫ θ : ℝ, cexp (-R * r * Real.cosh θ + (lam - (a + t * I)) * θ)) *
          fourierLaplace Φ (a + t * I) := by
  -- the integrand of the double integral, integrable on the plane: its modulus is
  -- `e^{(Re λ - a)θ} e^{-Re R · r cosh θ} |F(a + it)|`
  set K : ℝ → ℝ → ℂ := fun θ t ↦
    cexp (-R * r * Real.cosh θ + (lam - (a + t * I)) * θ) * fourierLaplace Φ (a + t * I)
    with hK
  have hKint : Integrable (Function.uncurry K) (volume.prod volume) := by
    refine ((Real.integrable_exp_mul_mul_exp_neg_mul_cosh (lam.re - a) hRr).mul_prod
      hF.norm).mono' ?_ (.of_forall fun p ↦ le_of_eq ?_)
    · exact (Continuous.aestronglyMeasurable (by fun_prop)).mul hF.aestronglyMeasurable.comp_snd
    · simp only [Function.uncurry, hK, norm_mul, Complex.norm_exp, ← Real.exp_add]
      congr 2
      simp only [add_re, mul_re, neg_re, neg_im, ofReal_re, ofReal_im, sub_re, sub_im, add_im,
        mul_im, I_re, I_im, Real.cosh_eq]
      ring
  -- the inner integral is `e^{-R r cosh θ + λθ}` times the inversion integral of `Φ` on the line
  -- `Re μ = a`
  have hKθ (θ : ℝ) : ∫ t : ℝ, K θ t = cexp (-R * r * Real.cosh θ + lam * θ) *
      ∫ t : ℝ, fourierLaplace Φ (a + t * I) * cexp (-(a + t * I) * θ) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (.of_forall fun t ↦ ?_)
    simp only [hK]
    rw [show -R * r * Real.cosh θ + (lam - (a + t * I)) * θ =
      -R * r * Real.cosh θ + lam * θ + -(a + t * I) * θ by ring, Complex.exp_add]
    ring
  have hpt (θ : ℝ) : hyperbolaAction R ⟨(r, 0), 0⟩ Φ θ * cexp (lam * θ) =
      (2 * π)⁻¹ * ∫ t : ℝ, K θ t := by
    rw [hKθ, mul_left_comm, fourierLaplace_inversion hΦ.continuousAt hi hF, hyperbolaAction_apply,
      hyperbolaMultiplier_def, Complex.exp_add]
    simp only [zero_mul, sub_zero, ofReal_mul, ← mul_assoc]
    ring
  rw [fourierLaplace_def, integral_congr_ae (.of_forall hpt), integral_const_mul,
    integral_integral_swap hKint]
  exact congrArg _ (integral_congr_ae (.of_forall fun t ↦ integral_mul_const _ _))

/-- **Translations act by an integral kernel** in the Laplace realization, for smooth `Φ` with
compact support: for `Re R · r > 0` and real `a`,
`F_g(λ) = (2π)⁻¹ ∫ (∫ e^{-R r cosh θ + (λ - a - it)θ} dθ) F(a + it) dt` for `g = ((r, 0), 0)`. -/
theorem fourierLaplace_hyperbolaAction_translation {R : ℂ} {r : ℝ} (hRr : 0 < R.re * r) (a : ℝ)
    {Φ : ℝ → ℂ} (hΦ : ContDiff ℝ ∞ Φ) (hc : HasCompactSupport Φ) (lam : ℂ) :
    fourierLaplace (hyperbolaAction R ⟨(r, 0), 0⟩ Φ) lam =
      (2 * π)⁻¹ * ∫ t : ℝ,
        (∫ θ : ℝ, cexp (-R * r * Real.cosh θ + (lam - (a + t * I)) * θ)) *
          fourierLaplace Φ (a + t * I) :=
  fourierLaplace_hyperbolaAction_translation_of_integrable hRr hΦ.continuous
    ((hΦ.continuous.mul (by fun_prop)).integrable_of_hasCompactSupport hc.mul_right)
    (integrable_fourierLaplace_add_mul_I hΦ hc a) lam

/-- **Translations act by the Macdonald kernel** in the Laplace realization: under the hypotheses
of `TauCeti.ISO11.fourierLaplace_hyperbolaAction_translation_of_integrable`,
`F_g(λ) = π⁻¹ ∫ K_{λ - a - it}(R r) F(a + it) dt` for `g = ((r, 0), 0)`, that is the kernel
`(1 / πi) K_{λ - μ}(R r) dμ` on the line `μ = a + it`. -/
theorem fourierLaplace_hyperbolaAction_translation_eq_integral_besselK {R : ℂ} {r : ℝ}
    (hRr : 0 < R.re * r) {a : ℝ} {Φ : ℝ → ℂ} (hΦ : Continuous Φ)
    (hi : Integrable fun θ : ℝ ↦ Φ θ * cexp (a * θ))
    (hF : Integrable fun t : ℝ ↦ fourierLaplace Φ (a + t * I)) (lam : ℂ) :
    fourierLaplace (hyperbolaAction R ⟨(r, 0), 0⟩ Φ) lam =
      π⁻¹ * ∫ t : ℝ, besselK (lam - (a + t * I)) (R * r) * fourierLaplace Φ (a + t * I) := by
  have hre : 0 < (R * r).re := by rwa [re_mul_ofReal]
  have hinner (t : ℝ) : ∫ θ : ℝ, cexp (-R * r * Real.cosh θ + (lam - (a + t * I)) * θ) =
      2 * besselK (lam - (a + t * I)) (R * r) := by
    rw [two_mul_besselK_eq_integral _ hre]
    simp only [neg_mul]
  simp_rw [fourierLaplace_hyperbolaAction_translation_of_integrable hRr hΦ hi hF, hinner,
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
    (hRr : 0 < R.re * r) {a : ℝ} {Φ : ℝ → ℂ} (hΦ : Continuous Φ)
    (hi : Integrable fun θ : ℝ ↦ Φ θ * cexp (a * θ))
    (hF : Integrable fun t : ℝ ↦ fourierLaplace Φ (a + t * I)) (ψ s : ℝ) (lam : ℂ) :
    fourierLaplace (hyperbolaAction R (⟨0, ψ⟩ * ⟨(r, 0), 0⟩ * ⟨0, s - ψ⟩) Φ) lam =
      π⁻¹ * ∫ t : ℝ, cexp (lam * ψ) * besselK (lam - (a + t * I)) (R * r) *
        cexp ((a + t * I) * (s - ψ)) * fourierLaplace Φ (a + t * I) := by
  set c := s - ψ
  -- the boost `(0, c)` shifts `Φ` by `c`, which preserves the three hypotheses
  have hshift : hyperbolaAction R ⟨0, c⟩ Φ = fun θ ↦ Φ (θ - c) :=
    funext (hyperbolaAction_boost R c Φ)
  have hΦc : Continuous (hyperbolaAction R ⟨0, c⟩ Φ) := by
    rw [hshift]
    exact hΦ.comp (continuous_sub_right c)
  have hic : Integrable fun θ : ℝ ↦ hyperbolaAction R ⟨0, c⟩ Φ θ * cexp (a * θ) := by
    refine ((hi.comp_sub_right c).const_mul (cexp (a * c))).congr (.of_forall fun θ ↦ ?_)
    simp only [hshift]
    rw [mul_left_comm, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  have hFc : Integrable fun t : ℝ ↦ fourierLaplace (hyperbolaAction R ⟨0, c⟩ Φ) (a + t * I) := by
    simp_rw [fourierLaplace_hyperbolaAction_boost]
    refine (hF.norm.const_mul (Real.exp (a * c))).mono'
      ((Continuous.aestronglyMeasurable (by fun_prop)).mul hF.aestronglyMeasurable)
      (.of_forall fun t ↦ le_of_eq ?_)
    rw [norm_mul, Complex.norm_exp]
    congr 2
    simp
  rw [hyperbolaAction_mul, hyperbolaAction_mul, fourierLaplace_hyperbolaAction_boost,
    fourierLaplace_hyperbolaAction_translation_eq_integral_besselK hRr hΦc hic hFc, mul_left_comm,
    ← integral_const_mul]
  simp_rw [fourierLaplace_hyperbolaAction_boost]
  congr 1
  refine integral_congr_ae (.of_forall fun t ↦ ?_)
  simp only [c]
  push_cast
  ring

end TauCeti.ISO11
