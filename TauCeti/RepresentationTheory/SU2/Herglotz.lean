/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.SU2.SphericalHarmonic
public import TauCeti.Analysis.InnerProductSpace.Sphere.SphericalCoordinates
import TauCeti.RepresentationTheory.SU2.WignerSmallD.ODE
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.RCLike.Lemmas

/-!
# Herglotz's generating function for spherical harmonics

The exponential of a suitable linear function on the sphere is the sum over the degrees of
finite linear combinations of spherical harmonics. The coefficients follow from the generating
function for the middle column of the Wigner small-d matrix.

## Main results

* `TauCeti.SU2.hasSum_herglotz`: Herglotz's generating function.

## References

* NIST *Digital Library of Mathematical Functions*, 14.30.8_5,
  <https://dlmf.nist.gov/14.30.E8_5>.
-/

public section

noncomputable section

open Complex Finset
open scoped Real

namespace TauCeti.SU2

private theorem herglotz_summand (n i : ℕ) (θ φ : ℝ) (μ : ℂ) (hμ : μ ≠ 0) :
    (Real.sqrt (4 * π) : ℂ) *
      (μ ^ ((i : ℤ) - n) * sphericalHarmonic n i (spherePoint θ φ)) /
        (Real.sqrt ((2 * n + 1) * (i.factorial : ℝ) * ((2 * n - i).factorial : ℝ)) : ℂ) =
      ((-μ * exp (φ * I)) ^ i / (-μ * exp (φ * I)) ^ n) * wignerSmallD (2 * n) i n θ /
        (Real.sqrt (i.factorial * (2 * n - i).factorial) : ℂ) := by
  let e := exp ((φ : ℂ) * I)
  let w := -μ * e
  have he : e ≠ 0 := Complex.exp_ne_zero _
  have hp : (0 : ℝ) < 4 * π := by positivity
  have hnorm : (Real.sqrt (4 * π) : ℂ) * Real.sqrt ((2 * n + 1) / (4 * π)) =
      (Real.sqrt (2 * n + 1) : ℂ) := by
    rw [← Complex.ofReal_mul, ← Real.sqrt_mul hp.le]
    congr 2
    field_simp
  have hphase : μ ^ ((i : ℤ) - n) * (-1 : ℂ) ^ (i + n) *
      exp (I * (((i : ℂ) - n) * φ)) = w ^ i / w ^ n := by
    rw [show I * (((i : ℂ) - n) * φ) = (((i : ℤ) - n : ℤ) : ℂ) * (φ * I) by
      push_cast
      ring, Complex.exp_intCast_mul]
    -- Fold the exponential into `e` to apply the subtraction rule for powers using `he`.
    change μ ^ ((i : ℤ) - n) * (-1 : ℂ) ^ (i + n) * e ^ ((i : ℤ) - n) = w ^ i / w ^ n
    rw [show w = (-1 : ℂ) * μ * e by simp [w], zpow_sub₀ hμ, zpow_sub₀ he]
    simp only [zpow_natCast, mul_pow]
    have hsign : (-1 : ℂ) ^ i / (-1 : ℂ) ^ n = (-1 : ℂ) ^ (i + n) := by
      rw [div_eq_mul_inv, ← inv_pow, show (-1 : ℂ)⁻¹ = -1 by norm_num, pow_add]
    rw [mul_div_mul_comm, mul_div_mul_comm, hsign]
    ring
  have hn : (Real.sqrt (2 * n + 1) : ℂ) ≠ 0 := by
    exact_mod_cast (ne_of_gt (show 0 < Real.sqrt (2 * n + 1 : ℝ) by positivity))
  rw [sphericalHarmonic_spherePoint, mul_assoc (2 * (n : ℝ) + 1),
    Real.sqrt_mul (by positivity : 0 ≤ (2 * n + 1 : ℝ)), Complex.ofReal_mul]
  calc
    _ = ((Real.sqrt (4 * π) : ℂ) * Real.sqrt ((2 * n + 1) / (4 * π))) *
        (μ ^ ((i : ℤ) - n) * (-1 : ℂ) ^ (i + n) * exp (I * (((i : ℂ) - n) * φ)) *
          wignerSmallD (2 * n) i n θ) /
        ((Real.sqrt (2 * n + 1) : ℂ) * Real.sqrt (i.factorial * (2 * n - i).factorial)) := by
          ring
    _ = _ := by
      rw [hnorm, hphase]
      exact mul_div_mul_left _ _ hn

private theorem herglotz_inner (n : ℕ) (t r θ φ : ℝ) (μ : ℂ) (hμ : μ ≠ 0) :
    (Real.sqrt (4 * π) : ℂ) *
        ∑ i ∈ Finset.range (2 * n + 1),
          ((t : ℂ) ^ n * (r : ℂ) ^ n * μ ^ ((i : ℤ) - n) *
              sphericalHarmonic n i (spherePoint θ φ)) /
            (Real.sqrt ((2 * n + 1) * (i.factorial : ℝ) *
              ((2 * n - i).factorial : ℝ)) : ℂ) =
      (n.factorial : ℂ)⁻¹ *
        ((t : ℂ) * r * ((Real.cos θ : ℂ) + (-(μ * Real.sin θ * exp (φ * I))) / 2 +
          (μ⁻¹ * Real.sin θ * exp (-(φ * I))) / 2)) ^ n := by
  let w : ℂ := -μ * exp (φ * I)
  have he : exp ((φ : ℂ) * I) ≠ 0 := Complex.exp_ne_zero _
  have hc : (Real.cos θ : ℂ) =
      (Real.cos (θ / 2) : ℂ) ^ 2 - (Real.sin (θ / 2) : ℂ) ^ 2 := by
    exact_mod_cast (show Real.cos θ = _ by
      rw [← Real.cos_two_mul', show 2 * (θ / 2) = θ by ring])
  have hs : (Real.sin θ : ℂ) =
      2 * (Real.sin (θ / 2) : ℂ) * Real.cos (θ / 2) := by
    exact_mod_cast (show Real.sin θ = _ by
      rw [← Real.sin_two_mul, show 2 * (θ / 2) = θ by ring])
  have hbase : (w * Real.cos (θ / 2) - Real.sin (θ / 2)) *
      (w * Real.sin (θ / 2) + Real.cos (θ / 2)) / w =
        (Real.cos θ : ℂ) + (-(μ * Real.sin θ * exp (φ * I))) / 2 +
          (μ⁻¹ * Real.sin θ * exp (-(φ * I))) / 2 := by
    rw [hc, hs, Complex.exp_neg]
    simp only [w]
    field_simp [hμ, he]
    ring
  have hg := wignerSmallD_generatingFunction (2 * n) n (by omega) θ w
  rw [show 2 * n - n = n by omega,
    Real.sqrt_mul_self (by positivity : 0 ≤ (n.factorial : ℝ)), Complex.ofReal_natCast] at hg
  calc
    _ = ((t : ℂ) * r / w) ^ n * ∑ i ∈ range (2 * n + 1),
        w ^ i * (wignerSmallD (2 * n) i n θ : ℂ) /
          (Real.sqrt (i.factorial * (2 * n - i).factorial) : ℂ) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      calc
        _ = ((t : ℂ) * r) ^ n * ((Real.sqrt (4 * π) : ℂ) *
            (μ ^ ((i : ℤ) - n) * sphericalHarmonic n i (spherePoint θ φ)) /
            (Real.sqrt ((2 * n + 1) * (i.factorial : ℝ) *
              ((2 * n - i).factorial : ℝ)) : ℂ)) := by rw [mul_pow]; ring
        _ = _ := by rw [herglotz_summand n i θ φ μ hμ, div_pow]; ring
    _ = _ := by
      rw [← hg, ← hbase]
      simp only [mul_pow, div_eq_mul_inv]
      ring

private theorem herglotz_exponent (r θ φ : ℝ) (μ : ℂ) :
    (1 / (2 * μ) - μ / 2) * (r * Real.sin θ * Real.cos φ) +
        (-I / (2 * μ) - I * μ / 2) * (r * Real.sin θ * Real.sin φ) +
        (r * Real.cos θ) =
      (r : ℂ) * ((Real.cos θ : ℂ) + (-(μ * Real.sin θ * exp (φ * I))) / 2 +
        (μ⁻¹ * Real.sin θ * exp (-(φ * I))) / 2) := by
  rw [show -((φ : ℂ) * I) = ((-φ : ℝ) : ℂ) * I by push_cast; ring,
    Complex.exp_mul_I, Complex.exp_mul_I]
  push_cast
  rw [Complex.cos_neg, Complex.sin_neg]
  rcases eq_or_ne μ 0 with rfl | hμ
  · simp
  · field_simp
    ring

/-- **Herglotz's generating function** (DLMF 14.30.8_5). Let `t`, `r`, `θ`, `φ` be real and
let `μ ≠ 0` be complex. Write `x = spherePoint θ φ`, let `a` be the vector
`(1 / (2μ) - μ / 2, -i / (2μ) - iμ / 2, 1)`, and write `Yₙᵐ` for `sphericalHarmonic n i`,
where `m = i - n`. Then
`exp(t (a ⬝ (r x))) = √(4π) ∑ₙ tⁿ rⁿ ∑_{m = i - n} μᵐ Yₙᵐ(x) / √((2n + 1) (n + m)! (n - m)!)`,
where the inner sum runs over `-n ≤ m ≤ n`, so that `n + m = i` and `n - m = 2n - i`.
The harmonic is evaluated at `spherePoint θ φ`, whose first two coordinates use the signed
value `sin θ`. Therefore the identity holds for every real `θ`, rather than only for
`0 ≤ θ ≤ π` as in the DLMF formula. -/
theorem hasSum_herglotz (t r θ φ : ℝ) {μ : ℂ} (hμ : μ ≠ 0) :
    HasSum
      (fun n : ℕ => (Real.sqrt (4 * π) : ℂ) *
        ∑ i ∈ Finset.range (2 * n + 1),
          ((t : ℂ) ^ n * (r : ℂ) ^ n * μ ^ ((i : ℤ) - n) *
              sphericalHarmonic n i (spherePoint θ φ)) /
            (Real.sqrt ((2 * n + 1) * (i.factorial : ℝ) *
              ((2 * n - i).factorial : ℝ)) : ℂ))
      (Complex.exp ((t : ℂ) *
        ((1 / (2 * μ) - μ / 2) * (r * Real.sin θ * Real.cos φ) +
         (-I / (2 * μ) - I * μ / 2) * (r * Real.sin θ * Real.sin φ) +
         (r * Real.cos θ)))) := by
  have hs := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ)
    ((t : ℂ) * r * ((Real.cos θ : ℂ) + (-(μ * Real.sin θ * exp (φ * I))) / 2 +
      (μ⁻¹ * Real.sin θ * exp (-(φ * I))) / 2))
  rw [← Complex.exp_eq_exp_ℂ] at hs
  rw [herglotz_exponent r θ φ μ, ← mul_assoc]
  refine hs.congr_fun fun n => ?_
  rw [herglotz_inner n t r θ φ μ hμ, smul_eq_mul]

end TauCeti.SU2
