/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.SU2.WignerSmallD.Derivative
import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-!
# The derivative and the differential equation of Wigner's small `d`-functions

For Wigner's small `d`-functions `d^j_{m'm}(β)` (`TauCeti.SU2.wignerSmallD`, with `j = d / 2`,
`m' = i - j`, `m = k - j`) this file proves the first-order recurrence in the column index, the
generating function of a column, an algebraic three-term relation in the column index, and the
second-order differential equation in `β`.

The recurrence follows from the group law `d(x) = d(β) d(x - β)` and the derivative at the
identity (`TauCeti.SU2.hasDerivAt_wignerSmallD_zero`). The generating function is the binomial
expansion of Edmonds's explicit sum. Comparing the coefficients of the Euler derivative `w ∂_w`
of the generating function gives the three-term relation. Eliminating the column `k - 1` between
the two relations, in the columns `k` and `k + 1`, gives the differential equation.

## Main results

* `TauCeti.SU2.hasDerivAt_wignerSmallD`: the first-order recurrence
  `d/dβ d_{m'm} = ½ (√((j-m)(j+m+1)) d_{m',m+1} - √((j+m)(j-m+1)) d_{m',m-1})`.
* `TauCeti.SU2.wignerSmallD_generatingFunction`: the generating function of a column,
  `(w cos(β/2) - sin(β/2))^k (w sin(β/2) + cos(β/2))^{d-k} / √(k!(d-k)!)
  = Σ_i w^i d_{ik}(β) / √(i!(d-i)!)`.
* `TauCeti.SU2.magneticWeight_sub_mul_cos_mul_wignerSmallD`: the three-term relation
  `(m' - m cos β) d_{m'm} = (sin β / 2) (√((j-m)(j+m+1)) d_{m',m+1} + √((j+m)(j-m+1)) d_{m',m-1})`.
* `TauCeti.SU2.wignerSmallD_ode`: on `(0, π)`,
  `d'' + cot β d' - (m'² + m² - 2m'm cos β)/sin² β · d = -j(j+1) d`.

## References

* A. R. Edmonds, *Angular Momentum in Quantum Mechanics*, Princeton University Press, 1957,
  (2.5.9), p. 22, and (4.1.14), p. 57.
* N. Ja. Vilenkin and A. U. Klimyk, *Representation of Lie Groups and Special Functions*,
  Vol. 1, Kluwer, 1991, §6.7.2, pp. 334–335, and §6.7.5, p. 341.
-/

public section

open Finset
open scoped Real

namespace TauCeti.SU2

/-- **The first-order recurrence in the column index** [Vilenkin–Klimyk, §6.7.2]. For every
real `β`, every row `i` and every column `k ≤ d`,
`d/dβ d_{m'm} = ½ (√((j-m)(j+m+1)) d_{m',m+1} - √((j+m)(j-m+1)) d_{m',m-1})`; with `m = k - j`
the neighbours are the columns `k + 1` and `k - 1`, and the coefficients vanish at the ends
`k = d` and `k = 0`. -/
theorem hasDerivAt_wignerSmallD (d i k : ℕ) (hk : k ≤ d) (β : ℝ) :
    HasDerivAt (wignerSmallD d i k)
      (1 / 2 * (Real.sqrt ((d - k : ℕ) * (k + 1)) * wignerSmallD d i (k + 1) β -
        Real.sqrt (k * (d - k + 1 : ℕ)) * wignerSmallD d i (k - 1) β)) β := by
  -- by the group law, `d(x) = d(β) d(x - β)`, and `d(x - β)` has the derivative at `x = β`
  -- computed at the identity
  have hf : wignerSmallD d i k = fun x ↦
      ∑ μ ∈ range (d + 1), wignerSmallD d i μ β * wignerSmallD d μ k (x - β) := by
    funext x
    rw [← wignerSmallD_add, add_sub_cancel]
  rw [hf]
  have h := HasDerivAt.fun_sum (u := range (d + 1)) fun μ _ ↦
    ((HasDerivAt.comp_sub_const β β (f := wignerSmallD d μ k)
      (by rw [sub_self]; exact hasDerivAt_wignerSmallD_zero hk)).const_mul
      (wignerSmallD d i μ β))
  refine h.congr_deriv ?_
  -- only the neighbouring columns `μ = k - 1` and `μ = k + 1` contribute
  have hsplit : ∀ μ ∈ range (d + 1), wignerSmallD d i μ β *
      (if μ + 1 = k then -(1 / 2 * Real.sqrt ((k : ℝ) * (d - k + 1 : ℕ)))
        else if μ = k + 1 then 1 / 2 * Real.sqrt ((d - k : ℕ) * ((k : ℝ) + 1)) else 0) =
      (if μ = k + 1 then 1 / 2 * Real.sqrt ((d - k : ℕ) * ((k : ℝ) + 1)) *
          wignerSmallD d i μ β else 0) -
        (if μ + 1 = k then 1 / 2 * Real.sqrt ((k : ℝ) * (d - k + 1 : ℕ)) *
          wignerSmallD d i μ β else 0) := by
    intro μ _
    split_ifs <;> first | omega | ring
  rw [sum_congr rfl hsplit, sum_sub_distrib, sum_ite_eq', mul_sub, mul_comm (1 / 2 : ℝ),
    mul_comm (1 / 2 : ℝ)]
  congr 1
  · split_ifs with h
    · ring
    · rw [show d - k = 0 by simp at h; omega]
      simp
  · rcases k with - | k
    · simp
    · simp only [Nat.add_right_cancel_iff, sum_ite_eq', mem_range, add_tsub_cancel_right]
      rw [ite_eq_left (by omega)]
      ring

/-! ### The generating function -/

/-- The binomial expansion behind the generating function: the coefficient of `w ^ i` in
`(w c - s)^k (w s + c)^{d-k}` is Edmonds's sum for `d_{ik}` without its normalization. -/
private theorem sub_pow_mul_add_pow_eq_sum (d k : ℕ) (hk : k ≤ d) (c s w : ℂ) :
    (w * c - s) ^ k * (w * s + c) ^ (d - k) =
      ∑ i ∈ range (d + 1), w ^ i * ∑ t ∈ range (d - i + 1),
        ((k.choose (d - i - t) * (d - k).choose t : ℕ) : ℂ) * (-1) ^ (d - i - t) *
          c ^ (2 * t + i + k - d) * s ^ (2 * d - i - k - 2 * t) := by
  rw [show w * c - s = -s + w * c by ring, add_pow, add_pow, sum_mul_sum, ← sum_product']
  simp_rw [mul_sum]
  -- the term `(a, b)` of the double binomial expansion is the term `t = d - k - b` of the
  -- coefficient of `w ^ (k - a + b)`; the other terms of the right side vanish
  rw [sum_sigma', eq_comm, ← sum_filter_of_ne (p := fun x ↦ d - x.1 - x.2 ≤ k ∧ x.2 ≤ d - k)]
  · refine sum_nbij' (fun x ↦ (d - x.1 - x.2, d - k - x.2)) (fun x ↦ ⟨k - x.1 + x.2, d - k - x.2⟩)
      ?_ ?_ ?_ ?_ ?_
    · rintro ⟨i, t⟩ hx
      simp only [mem_filter, mem_sigma, mem_range, mem_product] at hx ⊢
      omega
    · rintro ⟨a, b⟩ hx
      simp only [mem_filter, mem_sigma, mem_range, mem_product] at hx ⊢
      omega
    · rintro ⟨i, t⟩ hx
      simp only [mem_filter, mem_sigma, mem_range] at hx
      simp only [Sigma.mk.injEq]
      exact ⟨by omega, heq_of_eq (by omega)⟩
    · rintro ⟨a, b⟩ hx
      simp only [mem_product, mem_range] at hx
      simp only [Prod.mk.injEq]
      omega
    · rintro ⟨i, t⟩ hx
      simp only [mem_filter, mem_sigma, mem_range] at hx
      obtain ⟨a, ha⟩ : ∃ a, a = d - i - t := ⟨_, rfl⟩
      obtain ⟨b, hb⟩ : ∃ b, b = d - k - t := ⟨_, rfl⟩
      have h₀ : i = k - a + b := by omega
      have h₁ : t = d - k - b := by omega
      have h₂ : 2 * t + i + k - d = (k - a) + (d - k - b) := by omega
      have h₃ : 2 * d - i - k - 2 * t = a + b := by omega
      simp only [h₂, h₃, ← ha, ← hb]
      rw [h₀, h₁, Nat.choose_symm (show b ≤ d - k by omega)]
      push_cast
      ring
  · rintro ⟨i, t⟩ hx hne
    simp only [mem_sigma, mem_range] at hx
    refine ⟨?_, ?_⟩
    · by_contra h
      exact hne (by rw [Nat.choose_eq_zero_of_lt (by omega)]; simp)
    · by_contra h
      exact hne (by rw [Nat.choose_eq_zero_of_lt (n := d - k) (by omega)]; simp)

/-- **The generating function for a fixed column** [Edmonds, (4.1.14)] at `x₋ = 1`, `x₊ = w`:
`(w cos(β/2) - sin(β/2))^k (w sin(β/2) + cos(β/2))^{d-k} / √(k!(d-k)!)
= Σ_i w^i d_{ik}(β) / √(i!(d-i)!)`. -/
theorem wignerSmallD_generatingFunction (d k : ℕ) (hk : k ≤ d) (β : ℝ) (w : ℂ) :
    (w * Real.cos (β / 2) - Real.sin (β / 2)) ^ k *
        (w * Real.sin (β / 2) + Real.cos (β / 2)) ^ (d - k) /
        (Real.sqrt (k.factorial * (d - k).factorial) : ℂ) =
      ∑ i ∈ range (d + 1), w ^ i * (wignerSmallD d i k β : ℂ) /
        (Real.sqrt (i.factorial * (d - i).factorial) : ℂ) := by
  rw [sub_pow_mul_add_pow_eq_sum d k hk, sum_div]
  refine sum_congr rfl fun i hi ↦ ?_
  have hi : i ≤ d := Nat.lt_succ_iff.mp (mem_range.mp hi)
  rw [wignerSmallD_def, ite_eq_left ⟨hi, hk⟩, Real.sqrt_div' _ (by positivity)]
  push_cast
  field_simp

/-! ### The algebraic three-term relation -/

open Polynomial in
/-- The generating function of the column `k` of `d^j(β)` as a polynomial. -/
private noncomputable def columnPoly (d k : ℕ) (β : ℝ) : ℂ[X] :=
  ∑ i ∈ range (d + 1), C ((wignerSmallD d i k β : ℂ) /
    (Real.sqrt (i.factorial * (d - i).factorial) : ℂ)) * X ^ i

private theorem eval_columnPoly {d k : ℕ} (hk : k ≤ d) (β : ℝ) (w : ℂ) :
    (columnPoly d k β).eval w = (w * Real.cos (β / 2) - Real.sin (β / 2)) ^ k *
        (w * Real.sin (β / 2) + Real.cos (β / 2)) ^ (d - k) /
        (Real.sqrt (k.factorial * (d - k).factorial) : ℂ) := by
  rw [wignerSmallD_generatingFunction d k hk, columnPoly, Polynomial.eval_finsetSum]
  refine sum_congr rfl fun i _ ↦ ?_
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
  ring

private theorem coeff_columnPoly (d k i : ℕ) (β : ℝ) :
    (columnPoly d k β).coeff i =
      (wignerSmallD d i k β : ℂ) / (Real.sqrt (i.factorial * (d - i).factorial) : ℂ) := by
  simp only [columnPoly, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
  rw [sum_ite_eq]
  split_ifs with hi
  · rfl
  · -- beyond the last row both sides vanish
    rw [wignerSmallD_def, ite_eq_right fun h ↦ hi (mem_range.mpr (by omega))]
    simp

/-- The neighbour `k + 1` in the generating function: `√((d-k)(k+1)) G_{k+1}` is
`(d - k) (w c - s)^{k+1} (w s + c)^{d-k-1} / √(k!(d-k)!)`. -/
private theorem sqrt_mul_eval_columnPoly_succ {d k : ℕ} (hk : k ≤ d) (β : ℝ) (w : ℂ) :
    (Real.sqrt ((d - k : ℕ) * (k + 1)) : ℂ) * (columnPoly d (k + 1) β).eval w =
      ((d - k : ℕ) : ℂ) * (w * Real.cos (β / 2) - Real.sin (β / 2)) ^ (k + 1) *
        (w * Real.sin (β / 2) + Real.cos (β / 2)) ^ (d - k - 1) /
        (Real.sqrt (k.factorial * (d - k).factorial) : ℂ) := by
  obtain ⟨e, he⟩ : ∃ e, e = d - k := ⟨_, rfl⟩
  rcases e with - | e
  · rw [← he]
    simp
  rw [eval_columnPoly (by omega), show d - (k + 1) = e by omega, show d - k - 1 = e by omega,
    ← he]
  have hN : Real.sqrt (k.factorial * (e + 1).factorial) ≠ 0 := by positivity
  have hN' : Real.sqrt ((k + 1).factorial * e.factorial) ≠ 0 := by positivity
  -- `√((e+1)(k+1)) √(k!(e+1)!) = (e+1) √((k+1)! e!)`
  have hsq : Real.sqrt ((e + 1 : ℕ) * (k + 1)) * Real.sqrt (k.factorial * (e + 1).factorial) =
      (e + 1 : ℕ) * Real.sqrt ((k + 1).factorial * e.factorial) := by
    rw [← Real.sqrt_mul (by positivity)]
    conv_rhs => rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (e + 1 : ℕ)),
      ← Real.sqrt_mul (by positivity)]
    congr 1
    push_cast [Nat.factorial_succ]
    ring
  have hN₁ : (Real.sqrt (k.factorial * (e + 1).factorial) : ℂ) ≠ 0 := by exact_mod_cast hN
  have hN₂ : (Real.sqrt ((k + 1).factorial * e.factorial) : ℂ) ≠ 0 := by exact_mod_cast hN'
  generalize w * (Real.cos (β / 2) : ℂ) - Real.sin (β / 2) = x
  generalize w * (Real.sin (β / 2) : ℂ) + Real.cos (β / 2) = y
  field_simp
  have hsq' := congrArg (fun x : ℝ ↦ (x : ℂ)) hsq
  push_cast at hsq' ⊢
  linear_combination x ^ (k + 1) * y ^ e * hsq'

/-- The neighbour `k - 1` in the generating function: `√(k(d-k+1)) G_{k-1}` is
`k (w c - s)^{k-1} (w s + c)^{d-k+1} / √(k!(d-k)!)`. -/
private theorem sqrt_mul_eval_columnPoly_pred {d k : ℕ} (hk : k ≤ d) (β : ℝ) (w : ℂ) :
    (Real.sqrt (k * (d - k + 1 : ℕ)) : ℂ) * (columnPoly d (k - 1) β).eval w =
      (k : ℂ) * (w * Real.cos (β / 2) - Real.sin (β / 2)) ^ (k - 1) *
        (w * Real.sin (β / 2) + Real.cos (β / 2)) ^ (d - k + 1) /
        (Real.sqrt (k.factorial * (d - k).factorial) : ℂ) := by
  rcases k with - | k
  · simp
  obtain ⟨f, hf⟩ : ∃ f, f = d - (k + 1) := ⟨_, rfl⟩
  rw [Nat.add_sub_cancel, eval_columnPoly (by omega), show d - k = f + 1 by omega, ← hf]
  have hN : Real.sqrt ((k + 1).factorial * f.factorial) ≠ 0 := by positivity
  have hN' : Real.sqrt (k.factorial * (f + 1).factorial) ≠ 0 := by positivity
  -- `√((k+1)(f+1)) √((k+1)! f!) = (k+1) √(k! (f+1)!)`
  have hsq : Real.sqrt ((k + 1 : ℕ) * (f + 1 : ℕ)) * Real.sqrt ((k + 1).factorial * f.factorial) =
      (k + 1 : ℕ) * Real.sqrt (k.factorial * (f + 1).factorial) := by
    rw [← Real.sqrt_mul (by positivity)]
    conv_rhs => rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (k + 1 : ℕ)),
      ← Real.sqrt_mul (by positivity)]
    congr 1
    push_cast [Nat.factorial_succ]
    ring
  have hN₁ : (Real.sqrt ((k + 1).factorial * f.factorial) : ℂ) ≠ 0 := by exact_mod_cast hN
  have hN₂ : (Real.sqrt (k.factorial * (f + 1).factorial) : ℂ) ≠ 0 := by exact_mod_cast hN'
  generalize w * (Real.cos (β / 2) : ℂ) - Real.sin (β / 2) = x
  generalize w * (Real.sin (β / 2) : ℂ) + Real.cos (β / 2) = y
  field_simp
  have hsq' := congrArg (fun x : ℝ ↦ (x : ℂ)) hsq
  push_cast at hsq' ⊢
  linear_combination x ^ k * y ^ (f + 1) * hsq'

/-- The Euler operator `w ∂_w` on `(w c - s)^k (w s + c)^n`, written with the neighbouring
products: the derivative identity behind the three-term relation, for `c² + s² = 1`. -/
private theorem euler_identity (k n : ℕ) (c s w : ℂ) (h : c ^ 2 + s ^ 2 = 1) :
    w * (k * (w * c - s) ^ (k - 1) * c * (w * s + c) ^ n +
        (w * c - s) ^ k * (n * (w * s + c) ^ (n - 1) * s)) =
      ((k + n) / 2 + (k - (k + n) / 2) * (c ^ 2 - s ^ 2)) * ((w * c - s) ^ k * (w * s + c) ^ n) +
        c * s * (k * (w * c - s) ^ (k - 1) * (w * s + c) ^ (n + 1) +
          n * (w * c - s) ^ (k + 1) * (w * s + c) ^ (n - 1)) := by
  rcases k with - | k <;> rcases n with - | n <;>
    simp only [Nat.cast_zero, Nat.cast_succ, Nat.add_sub_cancel, zero_tsub]
  · ring
  · linear_combination ((n + 1) / 2 * (w * s + c) ^ n * (c - w * s)) * h
  · linear_combination (-((k + 1) / 2) * (w * c - s) ^ k * (w * c + s)) * h
  · linear_combination ((n + 1) / 2 * (w * c - s) ^ (k + 1) * (w * s + c) ^ n * (c - w * s) -
      (k + 1) / 2 * (w * c - s) ^ k * (w * s + c) ^ (n + 1) * (w * c + s)) * h

open Polynomial in
/-- The three-term relation as an identity of generating polynomials:
`w G_k' = α G_k + c s (√((d-k)(k+1)) G_{k+1} + √(k(d-k+1)) G_{k-1})`. -/
private theorem X_mul_derivative_columnPoly {d k : ℕ} (hk : k ≤ d) (β : ℝ) :
    X * derivative (columnPoly d k β) =
      C ((k + (d - k : ℕ)) / 2 + (k - (k + (d - k : ℕ)) / 2) *
          ((Real.cos (β / 2) : ℂ) ^ 2 - (Real.sin (β / 2) : ℂ) ^ 2)) * columnPoly d k β +
        C ((Real.cos (β / 2) : ℂ) * Real.sin (β / 2)) *
          (C (Real.sqrt ((d - k : ℕ) * (k + 1)) : ℂ) * columnPoly d (k + 1) β +
            C (Real.sqrt (k * (d - k + 1 : ℕ)) : ℂ) * columnPoly d (k - 1) β) := by
  set c : ℂ := (Real.cos (β / 2) : ℂ)
  set s : ℂ := (Real.sin (β / 2) : ℂ)
  have hcs : c ^ 2 + s ^ 2 = 1 := by
    simp only [c, s]
    exact_mod_cast Real.cos_sq_add_sin_sq (β / 2)
  refine Polynomial.funext fun w ↦ ?_
  have hF : HasDerivAt (fun w ↦ (w * c - s) ^ k * (w * s + c) ^ (d - k))
      (k * (w * c - s) ^ (k - 1) * c * (w * s + c) ^ (d - k) +
        (w * c - s) ^ k * ((d - k : ℕ) * (w * s + c) ^ (d - k - 1) * s)) w := by
    have h₁ := (((hasDerivAt_id w).mul_const c).sub_const s).pow k
    have h₂ := (((hasDerivAt_id w).mul_const s).add_const c).pow (d - k)
    refine (h₁.mul h₂).congr_deriv ?_
    simp only [id, one_mul, Pi.pow_apply]
  have hP : (fun w ↦ (columnPoly d k β).eval w) =
      fun w ↦ (w * c - s) ^ k * (w * s + c) ^ (d - k) /
        (Real.sqrt (k.factorial * (d - k).factorial) : ℂ) :=
    funext (eval_columnPoly hk β)
  simp only [eval_mul, eval_add, eval_X, eval_C]
  rw [← Polynomial.deriv, hP, (hF.div_const _).deriv, sqrt_mul_eval_columnPoly_succ hk,
    sqrt_mul_eval_columnPoly_pred hk, eval_columnPoly hk]
  linear_combination (1 / (Real.sqrt (k.factorial * (d - k).factorial) : ℂ)) *
    euler_identity k (d - k) c s w hcs

/-- **The three-term relation in the column index.** For every real `β` and `k ≤ d`,
`(m' - m cos β) d_{m'm} = (sin β / 2) (√((j-m)(j+m+1)) d_{m',m+1} + √((j+m)(j-m+1)) d_{m',m-1})`,
with `m' = i - j` and `m = k - j`. -/
theorem magneticWeight_sub_mul_cos_mul_wignerSmallD (d i k : ℕ) (hk : k ≤ d) (β : ℝ) :
    (magneticWeight d i - magneticWeight d k * Real.cos β) * wignerSmallD d i k β =
      Real.sin β / 2 * (Real.sqrt ((d - k : ℕ) * (k + 1)) * wignerSmallD d i (k + 1) β +
        Real.sqrt (k * (d - k + 1 : ℕ)) * wignerSmallD d i (k - 1) β) := by
  -- compare the coefficients of `w ^ i` in `X_mul_derivative_columnPoly`
  have h := congrArg (fun p : Polynomial ℂ ↦ p.coeff i) (X_mul_derivative_columnPoly hk β)
  have hX : (Polynomial.X * Polynomial.derivative (columnPoly d k β)).coeff i =
      i * (columnPoly d k β).coeff i := by
    rcases i with - | i
    · simp
    · rw [Polynomial.coeff_X_mul, Polynomial.coeff_derivative]
      push_cast
      ring
  simp only [hX, Polynomial.coeff_add, Polynomial.coeff_C_mul, coeff_columnPoly] at h
  have hN : (Real.sqrt (i.factorial * (d - i).factorial) : ℂ) ≠ 0 := by
    exact_mod_cast (show Real.sqrt (i.factorial * (d - i).factorial) ≠ 0 by positivity)
  apply Complex.ofReal_injective
  field_simp at h
  push_cast [magneticWeight_def, Nat.cast_sub hk] at h ⊢
  have hβ : (β : ℂ) = 2 * (β / 2) := by ring
  rw [hβ, Complex.cos_two_mul, Complex.sin_two_mul]
  linear_combination h / 2 + (d / 2 - k : ℂ) * (wignerSmallD d i k β : ℂ) *
    Complex.sin_sq_add_cos_sq (β / 2)

/-! ### The differential equation -/

/-- Away from the zeros of `sin`, the three-term relation expresses the column `k - 1` by the
columns `k` and `k + 1`. -/
private theorem sqrt_mul_wignerSmallD_pred_eq {d i k : ℕ} (hk : k ≤ d) {x : ℝ}
    (hx : Real.sin x ≠ 0) :
    Real.sqrt (k * (d - k + 1 : ℕ)) * wignerSmallD d i (k - 1) x =
      2 * (magneticWeight d i - magneticWeight d k * Real.cos x) / Real.sin x *
          wignerSmallD d i k x -
        Real.sqrt ((d - k : ℕ) * (k + 1)) * wignerSmallD d i (k + 1) x := by
  have h := magneticWeight_sub_mul_cos_mul_wignerSmallD d i k hk x
  field_simp
  linear_combination -2 * h

/-- Away from the zeros of `sin`, `d'_{m'm} = √((j-m)(j+m+1)) d_{m',m+1} - g d_{m'm}` with
`g = (m' - m cos β) / sin β`. -/
private theorem deriv_wignerSmallD_eq {d i k : ℕ} (hk : k ≤ d) {x : ℝ} (hx : Real.sin x ≠ 0) :
    deriv (wignerSmallD d i k) x =
      Real.sqrt ((d - k : ℕ) * (k + 1)) * wignerSmallD d i (k + 1) x -
        (magneticWeight d i - magneticWeight d k * Real.cos x) / Real.sin x *
          wignerSmallD d i k x := by
  rw [(hasDerivAt_wignerSmallD d i k hk x).deriv, sqrt_mul_wignerSmallD_pred_eq hk hx]
  ring

/-- The derivative of `√((j-m)(j+m+1)) d_{m',m+1}`, by the two relations in the column `k + 1`;
for `k = d` both sides vanish. -/
private theorem hasDerivAt_sqrt_mul_wignerSmallD_succ {d i k : ℕ} (hk : k ≤ d) {β : ℝ}
    (hs : Real.sin β ≠ 0) :
    HasDerivAt (fun x ↦ Real.sqrt ((d - k : ℕ) * (k + 1)) * wignerSmallD d i (k + 1) x)
      (Real.sqrt ((d - k : ℕ) * (k + 1)) *
          ((magneticWeight d i - (magneticWeight d k + 1) * Real.cos β) / Real.sin β *
            wignerSmallD d i (k + 1) β) -
        Real.sqrt ((d - k : ℕ) * (k + 1)) ^ 2 * wignerSmallD d i k β) β := by
  set A := Real.sqrt ((d - k : ℕ) * (k + 1))
  rcases hk.lt_or_eq with hk' | rfl
  · have h₁ := hasDerivAt_wignerSmallD d i (k + 1) hk' β
    have h₂ := magneticWeight_sub_mul_cos_mul_wignerSmallD d i (k + 1) hk' β
    have hB : Real.sqrt (((k + 1 : ℕ) : ℝ) * (d - (k + 1) + 1 : ℕ)) = A := by
      rw [show d - (k + 1) + 1 = d - k by omega, mul_comm]
      push_cast
      rfl
    have hm : magneticWeight d (k + 1) = magneticWeight d k + 1 := by
      simp only [magneticWeight_def]
      push_cast
      ring
    rw [hB, Nat.add_sub_cancel] at h₁
    rw [hB, hm, Nat.add_sub_cancel] at h₂
    refine (h₁.const_mul A).congr_deriv ?_
    field_simp
    linear_combination -2 * A * h₂
  · have hA : A = 0 := by simp [A]
    rw [hA]
    simpa using hasDerivAt_const β (0 : ℝ)

/-- **The differential equation of `d^j_{m'm}`** [Vilenkin–Klimyk, §6.7.5]. On `(0, π)`, for all
indices `i` and `k`, `d'' + cot β d' - (m'² + m² - 2m'm cos β)/sin² β · d = -j(j+1) d`. For
`m = 0` this is Legendre's associated equation in `cos β` [Edmonds, (2.5.9)]. -/
theorem wignerSmallD_ode (d i k : ℕ) {β : ℝ} (hβ : β ∈ Set.Ioo 0 π) :
    deriv (deriv (wignerSmallD d i k)) β + Real.cot β * deriv (wignerSmallD d i k) β -
        (magneticWeight d i ^ 2 + magneticWeight d k ^ 2 -
            2 * magneticWeight d i * magneticWeight d k * Real.cos β) /
          Real.sin β ^ 2 * wignerSmallD d i k β =
      -((d / 2 : ℝ) * (d / 2 + 1)) * wignerSmallD d i k β := by
  by_cases hk : k ≤ d
  swap
  · -- outside the admissible columns the function vanishes identically
    have h₀ : wignerSmallD d i k = fun _ ↦ 0 :=
      funext fun x ↦ by rw [wignerSmallD_def, ite_eq_right fun h ↦ hk h.2]
    simp [h₀]
  set μ := magneticWeight d i
  set m := magneticWeight d k
  set A := Real.sqrt ((d - k : ℕ) * (k + 1))
  have hs : Real.sin β ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hβ.1 hβ.2).ne'
  -- on `(0, π)`, `d' = A d_{k+1} - g d` with `g = (m' - m cos β) / sin β`
  have hev : deriv (wignerSmallD d i k) =ᶠ[nhds β] fun x ↦
      A * wignerSmallD d i (k + 1) x - (μ - m * Real.cos x) / Real.sin x * wignerSmallD d i k x :=
    Filter.eventually_of_mem (Ioo_mem_nhds hβ.1 hβ.2) fun x hx ↦
      deriv_wignerSmallD_eq hk (Real.sin_pos_of_pos_of_lt_pi hx.1 hx.2).ne'
  have hg : HasDerivAt (fun x ↦ (μ - m * Real.cos x) / Real.sin x)
      (((0 - m * -Real.sin β) * Real.sin β - (μ - m * Real.cos β) * Real.cos β) /
        Real.sin β ^ 2) β :=
    ((hasDerivAt_const β μ).sub ((Real.hasDerivAt_cos β).const_mul m)).div
      (Real.hasDerivAt_sin β) hs
  rw [hev.deriv_eq, ((hasDerivAt_sqrt_mul_wignerSmallD_succ hk hs).fun_sub
    (hg.fun_mul (hasDerivAt_wignerSmallD d i k hk β))).deriv, deriv_wignerSmallD_eq hk hs,
    Real.cot_eq_cos_div_sin, sqrt_mul_wignerSmallD_pred_eq hk hs]
  -- insert `A² = (j - m)(j + m + 1)`
  have hA : A ^ 2 = (d / 2 - m) * (d / 2 + m + 1) := by
    rw [Real.sq_sqrt (by positivity), show m = k - d / 2 from magneticWeight_def d k,
      Nat.cast_sub hk]
    ring
  rw [hA]
  field_simp
  linear_combination 4 * m ^ 2 * wignerSmallD d i k β * Real.sin_sq_add_cos_sq β

end TauCeti.SU2
