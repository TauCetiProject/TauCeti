/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.SU11.MatrixElement.Basic
public import TauCeti.RepresentationTheory.SU2.MatrixElement.Basic
import TauCeti.Analysis.SpecialFunctions.SU11.BoostMatrixElement.IntegralDegree
import TauCeti.RepresentationTheory.SU11.OneParameterMatrixElement

/-!
# Integral and half-integral degree: the matrix elements of `SU(2)`

Let `ℓ = N/2` with `N ∈ ℕ`. For the weights `m' = i - ℓ`, `m = k - ℓ`, `0 ≤ i, k ≤ N`, the matrix
element `D_{m'm}(g)` of the principal series of `SU(1,1)` of degree `ℓ` is, up to a normalization,
the matrix element of the representation of `SU(2)` of spin `ℓ`, continued to `SU(1,1)`: both are
the polynomial `TauCeti.SU2.entrySum N i k` in the entries of the matrix `g`. The factor
`((ℓ+m)! (ℓ-m)! / ((ℓ+m')! (ℓ-m')!))^{1/2}` compares the basis `e^{inθ}` of the circle model with
the orthonormal basis of the polynomial model of `SU(2)`.

On the boosts this expresses `𝔓^ℓ_{m'm}(cosh t)` through Wigner's function `d^ℓ_{m'm}` at the
imaginary angle `it`. Wigner's `d^ℓ_{m'm}(β)` is the value of `entrySum` at the matrix with rows
`(cos (β/2), sin (β/2))` and `(-sin (β/2), cos (β/2))` (`TauCeti.SU2.wignerSmallD_eq_entrySum`), and
this matrix makes sense for every complex `β`.

## Main results

* `TauCeti.SU11.principalSeries_matrixElement_div_two_eq_entrySum`: `D_{m'm}(g)` at degree `N/2` is
  a multiple of `entrySum N i k g`, for every `g` in `SU(1,1)`.
* `TauCeti.SU11.boostMatrixElement_div_two_eq_entrySum`: the same for `𝔓^ℓ_{m'm}(cosh t)`, at the
  matrix of the boost.
* `TauCeti.SU11.boostMatrixElement_div_two_eq_entrySum_imaginary_angle`:
  `𝔓^ℓ_{m'm}(cosh t) = i^{m-m'} ((ℓ+m)! (ℓ-m)! / ((ℓ+m')! (ℓ-m')!))^{1/2} d^ℓ_{m'm}(it)`.

## References

* N. Ja. Vilenkin, A. U. Klimyk, *Representation of Lie Groups and Special Functions*, Vol. 1,
  Kluwer, 1991, §6.5.6 (1)–(4), pp. 320–321.
-/

public section

open Complex ContRepresentation Matrix
open scoped Nat Real

namespace TauCeti.SU11

local instance integralDegreeTwoPiPos : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩

/-- **The boost matrix elements at degree `N/2`.** For the weights `m' = i - N/2`, `m = k - N/2`,
`0 ≤ i, k ≤ N`, `𝔓^{N/2}_{m'm}(cosh t)` is `√(k! (N-k)!) / √(i! (N-i)!)` times the entry polynomial
of the matrix element `(i, k)` of `SU(2)`, at the matrix of the boost `b_t`. For `i > N` both sides
vanish. -/
theorem boostMatrixElement_div_two_eq_entrySum {N k : ℕ} (i : ℕ) (hk : k ≤ N) (t : ℝ) :
    boostMatrixElement ((N : ℂ) / 2) (i - N / 2) (k - N / 2) t =
      ((√(k ! * (N - k)!) / √(i ! * (N - i)!) : ℝ) : ℂ) *
        SU2.entrySum N i k !![cosh (t / 2), sinh (t / 2); sinh (t / 2), cosh (t / 2)] := by
  rcases lt_or_ge N i with hi | hi
  · have hN : (N : ℝ) < i := by exact_mod_cast hi
    have hk' : (k : ℝ) ≤ N := by exact_mod_cast hk
    have h := boostMatrixElement_eq_zero_of_lt N (i - N) (k - N) t
      (by push_cast; exact abs_le.2 ⟨by linarith, by linarith⟩)
      (by push_cast; exact lt_abs.2 (.inl (by linarith)))
    rw [SU2.entrySum_eq_zero_of_lt_left N hi, mul_zero, ← h]
    congr 1 <;> push_cast <;> ring
  have hi0 : √(i ! * (N - i)! : ℝ) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
  have hk0 : √(k ! * (N - k)! : ℝ) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
  have hnorm : ((√(k ! * (N - k)!) / √(i ! * (N - i)!) : ℝ) : ℂ) *
      ((√(i ! * (N - i)!) / √(k ! * (N - k)!) : ℝ) : ℂ) = 1 := by
    rw [← ofReal_mul, div_mul_div_cancel₀ hi0, div_self hk0, ofReal_one]
  have hsum := SU2.entrySum_eq_sum_choose_scaled N hi hk (cosh (t / 2)) (sinh (t / 2)) 1
  simp only [one_mul, one_pow, mul_one] at hsum
  rw [hsum, ← mul_assoc, hnorm, one_mul, boostMatrixElement_div_two_eq_sum hi hk, ofReal_sum]
  push_cast
  rfl

private theorem integralDegree_weight (N j : ℕ) :
    (((j : ℤ) - (N / 2 : ℕ) : ℤ) : ℝ) - (N % 2 : ℕ) / 2 = j - N / 2 := by
  have hN : ((N / 2 : ℕ) : ℝ) + (N % 2 : ℕ) / 2 = N / 2 := by
    have h := congrArg (Nat.cast : ℕ → ℝ) (Nat.div_add_mod N 2)
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at h
    linarith
  rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast, sub_sub, hN]

/-- **The principal series at degree `N/2` and the representations of `SU(2)`.** For the weights
`m' = i - N/2`, `m = k - N/2`, `0 ≤ i, k ≤ N`, the matrix element `D_{m'm}(g)` of
`principalSeries (N/2) (N mod 2)` is `√(k! (N-k)!) / √(i! (N-i)!)` times
`TauCeti.SU2.entrySum N i k` at the matrix of `g`, for every `g` in `SU(1,1)`. The matrix elements
of the representation of `SU(2)` of spin `N/2` are the same polynomials in the entries of the matrix
(`TauCeti.SU2.matrixElement_eq_entrySum`). -/
theorem principalSeries_matrixElement_div_two_eq_entrySum {N k : ℕ} (i : ℕ) (hk : k ≤ N)
    (g : SU11) :
    matrixElement (principalSeries ((N : ℂ) / 2) (Fin.ofNat 2 N))
        (AddCircle.fourierBasis (T := 2 * π)) ((i : ℤ) - (N / 2 : ℕ)) ((k : ℤ) - (N / 2 : ℕ)) g =
      ((√(k ! * (N - k)!) / √(i ! * (N - i)!) : ℝ) : ℂ) *
        SU2.entrySum N i k (g.val : Matrix (Fin 2) (Fin 2) ℂ) := by
  obtain ⟨α, t, γ, -, -, -, rfl⟩ := exists_euler_eq g
  rw [principalSeries_matrixElement_euler_eq, Fin.val_ofNat, integralDegree_weight,
    integralDegree_weight,
    boostMatrixElement_div_two_eq_entrySum i hk]
  rcases lt_or_ge N i with hi | hi
  · simp only [SU2.entrySum_eq_zero_of_lt_left N hi, mul_zero]
  have hg : ((euler α t γ).val : Matrix (Fin 2) (Fin 2) ℂ) =
      diagonal ![exp (α / 2 * I), exp (-(α / 2 * I))] *
        !![cosh (t / 2 : ℂ), sinh (t / 2); sinh (t / 2), cosh (t / 2)] *
          diagonal ![exp (γ / 2 * I), exp (-(γ / 2 * I))] := by
    have hA : (Circle.exp ((α + γ) / 2) : ℂ) = exp (α / 2 * I) * exp (γ / 2 * I) := by
      rw [Circle.coe_exp, ← exp_add]
      push_cast
      ring_nf
    have hB : (Circle.exp ((α - γ) / 2) : ℂ) = exp (α / 2 * I) * exp (-(γ / 2 * I)) := by
      rw [Circle.coe_exp, ← exp_add]
      push_cast
      ring_nf
    rw [coe_eq_matrix, entryA_euler, entryB_euler, hA, hB]
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp [mul_diagonal, diagonal_mul, ← exp_conj, ← cosh_conj, ← sinh_conj, conj_ofNat] <;> ring
  have hphase (j : ℕ) (hj : j ≤ N) (x : ℝ) :
      exp (x / 2 * I) ^ j * exp (-(x / 2 * I)) ^ (N - j) =
        exp ((((j - N / 2 : ℝ) * x : ℝ) : ℂ) * I) := by
    rw [← exp_natCast_mul, ← exp_natCast_mul, ← exp_add]
    congr 1
    push_cast [hj]
    ring
  rw [hg, SU2.entrySum_diagonal_mul_mul_diagonal, hphase i hi, hphase k hk, ofReal_add, add_mul,
    exp_add]
  ring

/-- **The boost matrix elements and Wigner's `d`-functions at imaginary angle.** For `ℓ = N/2` and
the weights `m' = i - ℓ`, `m = k - ℓ`, `0 ≤ i, k ≤ N`,
`𝔓^ℓ_{m'm}(cosh t) = i^{m-m'} ((ℓ+m)! (ℓ-m)! / ((ℓ+m')! (ℓ-m')!))^{1/2} d^ℓ_{m'm}(it)`, where
`d^ℓ_{m'm}(β)` for complex `β` is `TauCeti.SU2.entrySum N i k` at the matrix with rows
`(cos (β/2), sin (β/2))` and `(-sin (β/2), cos (β/2))`; for real `β` this is
`TauCeti.SU2.wignerSmallD N i k β`, by `TauCeti.SU2.wignerSmallD_eq_entrySum`. -/
theorem boostMatrixElement_div_two_eq_entrySum_imaginary_angle {N k : ℕ} (i : ℕ) (hk : k ≤ N)
    (t : ℝ) :
    boostMatrixElement ((N : ℂ) / 2) (i - N / 2) (k - N / 2) t =
      I ^ ((k : ℤ) - i) * ((√(k ! * (N - k)!) / √(i ! * (N - i)!) : ℝ) : ℂ) *
        SU2.entrySum N i k !![cos (t * I / 2), sin (t * I / 2);
          -sin (t * I / 2), cos (t * I / 2)] := by
  have h := principalSeries_matrixElement_div_two_eq_entrySum i hk (boostY t)
  rw [principalSeries_matrixElement_boostY, coe_boostY, Fin.val_ofNat, integralDegree_weight,
    integralDegree_weight, sub_sub_sub_cancel_right] at h
  rw [mul_assoc, ← h, ← mul_assoc, ← zpow_add₀ I_ne_zero, sub_add_sub_cancel, sub_self,
    zpow_zero, one_mul]

end TauCeti.SU11
