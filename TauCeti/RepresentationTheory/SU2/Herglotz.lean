/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.SU2.SphericalHarmonic.Basic
import TauCeti.Analysis.InnerProductSpace.Sphere.SphericalCoordinates
import TauCeti.RepresentationTheory.SU2.WignerSmallD.ODE
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Herglotz's generating function for spherical harmonics

The exponential of a suitable linear function on the sphere is the sum over the degrees of
finite linear combinations of spherical harmonics. The term of degree `n` in the
exponential series gives a combination of harmonics of degree `n`. Its coefficients follow
from `sphericalHarmonic_spherePoint` and the middle-column case of
`wignerSmallD_generatingFunction`.

## Main results

* `TauCeti.SU2.sum_zpow_mul_sphericalHarmonic`: the weighted sum of spherical harmonics
  of a fixed degree at a unit vector.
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

private theorem zpow_mul_sphericalHarmonic_spherePoint_eq_wignerSmallD
    (n i : ℕ) (θ φ : ℝ) (μ : ℂ) (hμ : μ ≠ 0) :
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

/-- At a unit vector `x` and for a nonzero complex parameter `μ`, the weighted sum of
degree-`n` spherical harmonics equals the `n`th power of the displayed linear form divided by `n!`.
The weight of index `i` is `√(4π) * μ^(i-n) / √((2n+1) i! (2n-i)!)`. -/
theorem sum_zpow_mul_sphericalHarmonic (n : ℕ) {x : EuclideanSpace ℝ (Fin 3)}
    (hx : ‖x‖ = 1) {μ : ℂ} (hμ : μ ≠ 0) :
    (Real.sqrt (4 * π) : ℂ) *
        ∑ i ∈ Finset.range (2 * n + 1),
          (μ ^ ((i : ℤ) - n) * sphericalHarmonic n i x) /
            (Real.sqrt ((2 * n + 1) * (i.factorial : ℝ) *
              ((2 * n - i).factorial : ℝ)) : ℂ) =
      (n.factorial : ℂ)⁻¹ *
        ((1 / (2 * μ) - μ / 2) * x 0 + (-I / (2 * μ) - I * μ / 2) * x 1 + x 2) ^ n := by
  obtain ⟨θ, -, φ, rfl⟩ := exists_spherePoint_eq hx
  have hlinear :
      (1 / (2 * μ) - μ / 2) * spherePoint θ φ 0 +
          (-I / (2 * μ) - I * μ / 2) * spherePoint θ φ 1 + spherePoint θ φ 2 =
        (Real.cos θ : ℂ) + (-(μ * Real.sin θ * exp (φ * I))) / 2 +
          (μ⁻¹ * Real.sin θ * exp (-(φ * I))) / 2 := by
    rw [spherePoint_apply_two]
    calc
      _ = (Real.cos θ : ℂ) -
          μ * ((spherePoint θ φ 0 : ℂ) + I * spherePoint θ φ 1) / 2 +
          μ⁻¹ * ((spherePoint θ φ 0 : ℂ) - I * spherePoint θ φ 1) / 2 := by
        field_simp [hμ]
        ring
      _ = _ := by
        rw [spherePoint_zero_add_I_mul_one, spherePoint_zero_sub_I_mul_one]
        ring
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
    _ = (w ^ n)⁻¹ * ∑ i ∈ range (2 * n + 1),
        w ^ i * (wignerSmallD (2 * n) i n θ : ℂ) /
          (Real.sqrt (i.factorial * (2 * n - i).factorial) : ℂ) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← mul_div_assoc, zpow_mul_sphericalHarmonic_spherePoint_eq_wignerSmallD n i θ φ μ hμ]
      simp only [div_eq_mul_inv, w]
      ring
    _ = _ := by
      rw [← hg, hlinear, ← hbase]
      simp only [mul_pow, div_eq_mul_inv, inv_pow]
      ring

/-- **Herglotz's generating function** (DLMF 14.30.8_5) at a unit vector `x`, with
real radius `r`, complex series parameter `t` and nonzero complex parameter `μ`.
Write `a` for the vector `(1 / (2μ) - μ / 2, -i / (2μ) - iμ / 2, 1)` and
`Yₙᵐ` for `sphericalHarmonic n i` with `m = i - n`. Then
`exp(t (a ⬝ (r x))) = √(4π) ∑ₙ tⁿ rⁿ ∑_{m = i - n} μᵐ Yₙᵐ(x) / √((2n + 1) (n + m)! (n - m)!)`,
where the inner sum runs over `-n ≤ m ≤ n`, so that `n + m = i` and `n - m = 2n - i`.
The spherical-coordinate form follows by taking `x = spherePoint θ φ` and using
`norm_spherePoint θ φ`. -/
theorem hasSum_herglotz (t : ℂ) (r : ℝ) {x : EuclideanSpace ℝ (Fin 3)} (hx : ‖x‖ = 1)
    {μ : ℂ} (hμ : μ ≠ 0) :
    HasSum
      (fun n : ℕ => (Real.sqrt (4 * π) : ℂ) *
        ∑ i ∈ Finset.range (2 * n + 1),
          (t ^ n * (r : ℂ) ^ n * μ ^ ((i : ℤ) - n) * sphericalHarmonic n i x) /
            (Real.sqrt ((2 * n + 1) * (i.factorial : ℝ) *
              ((2 * n - i).factorial : ℝ)) : ℂ))
      (Complex.exp (t * (r *
        ((1 / (2 * μ) - μ / 2) * x 0 + (-I / (2 * μ) - I * μ / 2) * x 1 + x 2)))) := by
  have hs := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ)
    (t * (r * ((1 / (2 * μ) - μ / 2) * x 0 + (-I / (2 * μ) - I * μ / 2) * x 1 + x 2)))
  rw [← Complex.exp_eq_exp_ℂ] at hs
  refine hs.congr_fun fun n => ?_
  rw [smul_eq_mul, mul_pow, mul_pow]
  symm
  calc
    _ = (t ^ n * (r : ℂ) ^ n) *
        ((Real.sqrt (4 * π) : ℂ) * ∑ i ∈ range (2 * n + 1),
          (μ ^ ((i : ℤ) - n) * sphericalHarmonic n i x) /
            (Real.sqrt ((2 * n + 1) * (i.factorial : ℝ) *
              ((2 * n - i).factorial : ℝ)) : ℂ)) := by
      rw [sum_zpow_mul_sphericalHarmonic n hx hμ]
      ac_rfl
    _ = _ := by
      rw [mul_left_comm (t ^ n * (r : ℂ) ^ n) (Real.sqrt (4 * π) : ℂ)]
      simp only [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring

end TauCeti.SU2
