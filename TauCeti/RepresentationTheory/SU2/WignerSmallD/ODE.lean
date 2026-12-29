/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.SU2.WignerSmallD.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import TauCeti.Algebra.Polynomial.Derivative
import TauCeti.Algebra.Polynomial.OfFn
import TauCeti.RepresentationTheory.SU2.MatrixElement.Infinitesimal

/-!
# The generating function and the differential equation of Wigner's small `d`-functions

For Wigner's small `d`-functions `d^j_{m'm}(β)` (`TauCeti.SU2.wignerSmallD`, with `j = d / 2`,
`m' = i - j`, `m = k - j`) this file proves the generating function of a column, the first-order
recurrence and an algebraic three-term relation in the column index, and the second-order
differential equation in `β`.

The generating function is the value at `(w, 1)` of the binary form whose rescaled coefficients
are the matrix elements of one column (`TauCeti.SU2.matrixElement_eq_coeff_linearSubst`). Comparing
the coefficients of the Euler derivative `w ∂_w` gives the three-term relation. The first-order
recurrence is the matrix equation `D' = D (i J_y)` along `exp(iβJ_y)`
(`TauCeti.SU2.hasDerivAt_matrixElement_eulerMiddle_sum_mul_lieMatrixY`), read entrywise. The two
relations in the columns `k` and `k + 1` give the differential equation.

## Main results

* `TauCeti.SU2.wignerSmallD_generatingFunction`: the generating function of a column,
  `(w cos(β/2) - sin(β/2))^k (w sin(β/2) + cos(β/2))^{d-k} / √(k!(d-k)!)
  = Σ_i w^i d_{ik}(β) / √(i!(d-i)!)`.
* `TauCeti.SU2.hasDerivAt_wignerSmallD`: the first-order recurrence
  `d'_{m'm} = ½ (√((j-m)(j+m+1)) d_{m',m+1} - √((j+m)(j-m+1)) d_{m',m-1})`.
* `TauCeti.SU2.magneticWeight_sub_mul_cos_mul_wignerSmallD`: the three-term relation
  `(m' - m cos β) d_{m'm} = (sin β / 2) (√((j-m)(j+m+1)) d_{m',m+1} + √((j+m)(j-m+1)) d_{m',m-1})`.
* `TauCeti.SU2.wignerSmallD_ode`: where `sin β ≠ 0`,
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

/-! ### The generating function -/

/-- The normalizations `√(a! b!)` of the generating function do not vanish. -/
private theorem ofReal_sqrt_factorial_mul_factorial_ne_zero (a b : ℕ) :
    (Real.sqrt (a.factorial * b.factorial) : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (by positivity)

/-- **The generating function for a fixed column** [Edmonds, (4.1.14)] at `x₋ = 1`, `x₊ = w`:
`(w cos(β/2) - sin(β/2))^k (w sin(β/2) + cos(β/2))^{d-k} / √(k!(d-k)!)
= Σ_i w^i d_{ik}(β) / √(i!(d-i)!)`. -/
theorem wignerSmallD_generatingFunction (d k : ℕ) (hk : k ≤ d) (β : ℝ) (w : ℂ) :
    (w * Real.cos (β / 2) - Real.sin (β / 2)) ^ k *
        (w * Real.sin (β / 2) + Real.cos (β / 2)) ^ (d - k) /
        (Real.sqrt (k.factorial * (d - k).factorial) : ℂ) =
      ∑ i ∈ range (d + 1), w ^ i * (wignerSmallD d i k β : ℂ) /
        (Real.sqrt (i.factorial * (d - i).factorial) : ℂ) := by
  -- the left side is `√(k!(d-k)!)⁻¹` times the binary form of the matrix elements of
  -- `eulerMiddle β` in the column `k`, evaluated at `(w, 1)`
  set p := MvPolynomial.linearSubst (eulerMiddle β : Matrix (Fin 2) (Fin 2) ℂ).transpose
    (MvPolynomial.X 0 ^ k * MvPolynomial.X 1 ^ (d - k))
  have hp : p.IsHomogeneous d := by
    have h := ((MvPolynomial.isHomogeneous_X_pow (R := ℂ) (0 : Fin 2) k).mul
      (MvPolynomial.isHomogeneous_X_pow (1 : Fin 2) (d - k))).linearSubst
        (eulerMiddle β : Matrix (Fin 2) (Fin 2) ℂ).transpose
    rwa [Nat.add_sub_cancel' hk] at h
  have heval : MvPolynomial.aeval ![w, 1] p =
      (w * Real.cos (β / 2) - Real.sin (β / 2)) ^ k *
        (w * Real.sin (β / 2) + Real.cos (β / 2)) ^ (d - k) := by
    simp [p, MvPolynomial.linearSubst_X, Fin.sum_univ_two, coe_eulerMiddle]
    ring
  rw [← heval, hp.aeval_vecCons_eq_sum_range, sum_div]
  simp only [Algebra.algebraMap_self, RingHom.id_apply, one_pow, mul_one]
  refine sum_congr rfl fun i hi ↦ ?_
  have hi : i < d + 1 := mem_range.mp hi
  -- by main's formula, the coefficients are the rescaled matrix elements `d_{ik}(β)`
  have h := matrixElement_eq_coeff_linearSubst d ⟨i, hi⟩ ⟨k, Nat.lt_succ_of_le hk⟩ (eulerMiddle β)
  rw [matrixElement_eulerMiddle] at h
  simp only at h
  rw [h, Complex.ofReal_div,
    eq_div_iff (ofReal_sqrt_factorial_mul_factorial_ne_zero i (d - i))]
  ring

/-! ### The first-order recurrence -/

/-- The first-order recurrence for the columns `k ≤ d`, in the form used below. -/
private theorem hasDerivAt_wignerSmallD_of_le (d i k : ℕ) (hk : k ≤ d) (β : ℝ) :
    HasDerivAt (wignerSmallD d i k)
      (1 / 2 * (Real.sqrt ((d - k : ℕ) * (k + 1)) * wignerSmallD d i (k + 1) β -
        Real.sqrt (k * (d - k + 1 : ℕ)) * wignerSmallD d i (k - 1) β)) β := by
  rcases lt_or_ge d i with hi | hi
  · -- below the last row all the functions vanish identically
    have h₀ (k' : ℕ) : wignerSmallD d i k' = fun _ ↦ 0 :=
      funext fun x ↦ wignerSmallD_eq_zero_of_lt_left hi k' x
    simpa [h₀] using hasDerivAt_const β (0 : ℝ)
  -- the entry `(i, k)` of `D' = D (i J_y)` along `eulerMiddle`
  have h := hasDerivAt_matrixElement_eulerMiddle_sum_mul_lieMatrixY d
    ⟨i, Nat.lt_succ_of_le hi⟩ ⟨k, Nat.lt_succ_of_le hk⟩ β
  simp only [matrixElement_eulerMiddle] at h
  refine (Complex.reCLM.hasFDerivAt.comp_hasDerivAt β h).congr_deriv ?_
  -- The lowering matrix is the transpose of the raising matrix.
  let X : ℕ → ℂ := fun μ ↦ wignerSmallD d i μ β
  let j : Fin (d + 1) := ⟨k, Nat.lt_succ_of_le hk⟩
  have hlow (μ : Fin (d + 1)) :
      X μ * loweringMatrix d μ j = raisingMatrix d j μ * X μ := by
    rw [mul_comm, loweringMatrix_apply, raisingMatrix_apply]
    by_cases hμ : j.val = μ.val + 1
    · rw [ite_eq_left hμ.symm, ite_eq_left hμ, show d - j.val + 1 = d - μ.val by omega, hμ,
        Nat.cast_add, Nat.cast_one, mul_comm ((μ.val : ℝ) + 1)]
    · rw [ite_eq_right (Ne.symm hμ), ite_eq_right hμ]
  simp only [lieMatrixY_eq, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul,
    mul_left_comm _ (1 / 2 : ℂ), mul_sub, ← mul_sum, sum_sub_distrib]
  rw [sum_mul_raisingMatrix d X j, sum_congr rfl (fun μ _ ↦ hlow μ), sum_raisingMatrix_mul d X j]
  simp [j, X, show d + 1 - k = d - k + 1 by omega, mul_comm ((k : ℝ) + 1),
    Complex.mul_re]

/-- **The first-order recurrence in the column index** [Vilenkin–Klimyk, §6.7.2]. For every
real `β`,
`d/dβ d_{m'm} = ½ (√((j - m) (j + m + 1)) d_{m',m+1} - √((j + m) (j - m + 1)) d_{m',m-1})`.
With `m = k - d / 2` the neighbours are the columns `k + 1` and `k - 1`; the coefficients
`√((k + 1) (d - k))` and `√(k (d + 1 - k))` vanish where a neighbour leaves `0, …, d`, and both
sides vanish when an index exceeds `d`. -/
theorem hasDerivAt_wignerSmallD (d i k : ℕ) (β : ℝ) :
    HasDerivAt (wignerSmallD d i k)
      (1 / 2 * (Real.sqrt (((k + 1) * (d - k) : ℕ) : ℝ) * wignerSmallD d i (k + 1) β -
        Real.sqrt ((k * (d + 1 - k) : ℕ) : ℝ) * wignerSmallD d i (k - 1) β)) β := by
  rcases le_or_gt k d with hk | hk
  · refine (hasDerivAt_wignerSmallD_of_le d i k hk β).congr_deriv ?_
    rw [show d + 1 - k = d - k + 1 by omega, mul_comm ((d - k : ℕ) : ℝ)]
    push_cast
    rfl
  · rw [funext (wignerSmallD_eq_zero_of_lt_right hk i)]
    refine (hasDerivAt_const β (0 : ℝ)).congr_deriv ?_
    simp [Nat.sub_eq_zero_of_le hk.le, Nat.sub_eq_zero_of_le (Nat.succ_le_of_lt hk)]

/-! ### The algebraic three-term relation -/

open Polynomial in
/-- The generating function of the column `k` of `d^j(β)` as a polynomial. -/
private noncomputable def columnPoly (d k : ℕ) (β : ℝ) : ℂ[X] :=
  ofFn (d + 1) fun i ↦ (wignerSmallD d i k β : ℂ) /
    (Real.sqrt (i.val.factorial * (d - i.val).factorial) : ℂ)

private theorem eval_columnPoly {d k : ℕ} (hk : k ≤ d) (β : ℝ) (w : ℂ) :
    (columnPoly d k β).eval w = (w * Real.cos (β / 2) - Real.sin (β / 2)) ^ k *
        (w * Real.sin (β / 2) + Real.cos (β / 2)) ^ (d - k) /
        (Real.sqrt (k.factorial * (d - k).factorial) : ℂ) := by
  rw [wignerSmallD_generatingFunction d k hk, columnPoly, Polynomial.eval_ofFn,
    ← Fin.sum_univ_eq_sum_range]
  refine sum_congr rfl fun i _ ↦ ?_
  ring

private theorem coeff_columnPoly (d k i : ℕ) (β : ℝ) :
    (columnPoly d k β).coeff i =
      (wignerSmallD d i k β : ℂ) / (Real.sqrt (i.factorial * (d - i).factorial) : ℂ) := by
  unfold columnPoly
  rcases lt_or_ge i (d + 1) with hi | hi
  · exact Polynomial.ofFn_coeff_eq_val_of_lt _ hi
  · -- Beyond the last row both sides vanish.
    rw [Polynomial.ofFn_coeff_eq_zero_of_ge _ hi, wignerSmallD_eq_zero_of_lt_left hi]
    simp

/-- The normalizations of neighbouring columns: since
`√((a+1)(b+1)) √(b!(a+1)!) = (a+1) √((b+1)! a!)`, for every `x`,
`√((a+1)(b+1)) x / √((b+1)! a!) = (a+1) x / √(b!(a+1)!)`. -/
private theorem sqrt_mul_div_sqrt_factorial (a b : ℕ) (x : ℂ) :
    (Real.sqrt (((a : ℝ) + 1) * ((b : ℝ) + 1)) : ℂ) *
        (x / (Real.sqrt ((b + 1).factorial * a.factorial) : ℂ)) =
      ((a : ℂ) + 1) * x / (Real.sqrt (b.factorial * (a + 1).factorial) : ℂ) := by
  have hsq : Real.sqrt (((a : ℝ) + 1) * ((b : ℝ) + 1)) *
      Real.sqrt (b.factorial * (a + 1).factorial) =
        ((a : ℝ) + 1) * Real.sqrt ((b + 1).factorial * a.factorial) := by
    rw [← Real.sqrt_mul (by positivity)]
    conv_rhs => rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (a : ℝ) + 1),
      ← Real.sqrt_mul (by positivity)]
    congr 1
    push_cast [Nat.factorial_succ]
    ring
  have hsq' := congrArg (fun x : ℝ ↦ (x : ℂ)) hsq
  push_cast at hsq'
  rw [← mul_div_assoc, div_eq_div_iff (ofReal_sqrt_factorial_mul_factorial_ne_zero _ _)
    (ofReal_sqrt_factorial_mul_factorial_ne_zero _ _)]
  linear_combination x * hsq'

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
  push_cast
  rw [sqrt_mul_div_sqrt_factorial]
  ring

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
  rw [Nat.add_sub_cancel, eval_columnPoly (by omega), show d - k = f + 1 by omega, ← hf,
    mul_comm (k.factorial : ℝ), mul_comm ((k + 1).factorial : ℝ)]
  push_cast
  rw [sqrt_mul_div_sqrt_factorial]
  ring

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
  simp only [Polynomial.coeff_X_mul_derivative, Polynomial.coeff_add, Polynomial.coeff_C_mul,
    coeff_columnPoly] at h
  -- the half-angle forms of `cos β` and `sin β`
  have hcos : Real.cos β = 2 * Real.cos (β / 2) ^ 2 - 1 := by
    rw [← Real.cos_two_mul, mul_div_cancel₀ β two_ne_zero]
  have hsin : Real.sin β = 2 * Real.sin (β / 2) * Real.cos (β / 2) := by
    rw [← Real.sin_two_mul, mul_div_cancel₀ β two_ne_zero]
  rw [hcos, hsin]
  apply Complex.ofReal_injective
  -- cancel the common normalization `√(i!(d-i)!)`
  have h' : (i : ℂ) * wignerSmallD d i k β =
      ((k + (d - k : ℕ)) / 2 + (k - (k + (d - k : ℕ)) / 2) *
          ((Real.cos (β / 2) : ℂ) ^ 2 - (Real.sin (β / 2) : ℂ) ^ 2)) * wignerSmallD d i k β +
        (Real.cos (β / 2) : ℂ) * Real.sin (β / 2) *
          ((Real.sqrt ((d - k : ℕ) * (k + 1)) : ℂ) * wignerSmallD d i (k + 1) β +
            (Real.sqrt (k * (d - k + 1 : ℕ)) : ℂ) * wignerSmallD d i (k - 1) β) :=
    (div_left_inj₀ (ofReal_sqrt_factorial_mul_factorial_ne_zero i (d - i))).mp
      (by linear_combination h)
  push_cast [magneticWeight_def, Nat.cast_sub hk] at h' ⊢
  linear_combination h' + (d / 2 - k : ℂ) * (wignerSmallD d i k β : ℂ) *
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
  rw [eq_sub_iff_add_eq, div_mul_eq_mul_div, eq_div_iff hx]
  linear_combination -2 * h

/-- Away from the zeros of `sin`, `d'_{m'm} = √((j-m)(j+m+1)) d_{m',m+1} - g d_{m'm}` with
`g = (m' - m cos β) / sin β`. -/
private theorem deriv_wignerSmallD_eq {d i k : ℕ} (hk : k ≤ d) {x : ℝ} (hx : Real.sin x ≠ 0) :
    deriv (wignerSmallD d i k) x =
      Real.sqrt ((d - k : ℕ) * (k + 1)) * wignerSmallD d i (k + 1) x -
        (magneticWeight d i - magneticWeight d k * Real.cos x) / Real.sin x *
          wignerSmallD d i k x := by
  rw [(hasDerivAt_wignerSmallD_of_le d i k hk x).deriv, sqrt_mul_wignerSmallD_pred_eq hk hx]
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
  · have h₁ := hasDerivAt_wignerSmallD_of_le d i (k + 1) hk' β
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
    have h₃ : (magneticWeight d i - (magneticWeight d k + 1) * Real.cos β) / Real.sin β *
        wignerSmallD d i (k + 1) β = 1 / 2 * (Real.sqrt ((d - (k + 1) : ℕ) * ((k + 1 : ℕ) + 1)) *
          wignerSmallD d i (k + 1 + 1) β + A * wignerSmallD d i k β) := by
      rw [div_mul_eq_mul_div, div_eq_iff hs]
      linear_combination h₂
    refine (h₁.const_mul A).congr_deriv ?_
    linear_combination -A * h₃
  · have hA : A = 0 := by simp [A]
    rw [hA]
    simpa using hasDerivAt_const β (0 : ℝ)

/-- **The differential equation of `d^j_{m'm}`** [Vilenkin–Klimyk, §6.7.5]. At every real `β`
with `sin β ≠ 0`, in particular on `(0, π)`, for all indices `i` and `k`,
`d'' + cot β d' - (m'² + m² - 2m'm cos β)/sin² β · d = -j(j+1) d`. For `m = 0` this is Legendre's
associated equation in `cos β` [Edmonds, (2.5.9)]. -/
theorem wignerSmallD_ode (d i k : ℕ) {β : ℝ} (hs : Real.sin β ≠ 0) :
    deriv (deriv (wignerSmallD d i k)) β + Real.cot β * deriv (wignerSmallD d i k) β -
        (magneticWeight d i ^ 2 + magneticWeight d k ^ 2 -
            2 * magneticWeight d i * magneticWeight d k * Real.cos β) /
          Real.sin β ^ 2 * wignerSmallD d i k β =
      -((d / 2 : ℝ) * (d / 2 + 1)) * wignerSmallD d i k β := by
  by_cases hk : k ≤ d
  swap
  · -- outside the admissible columns the function vanishes identically
    have h₀ : wignerSmallD d i k = fun _ ↦ 0 :=
      funext fun x ↦ wignerSmallD_eq_zero_of_lt_right (Nat.lt_of_not_ge hk) i x
    simp [h₀]
  set μ := magneticWeight d i
  set m := magneticWeight d k
  set A := Real.sqrt ((d - k : ℕ) * (k + 1))
  -- where `sin ≠ 0`, `d' = A d_{k+1} - g d` with `g = (m' - m cos β) / sin β`
  have hev : deriv (wignerSmallD d i k) =ᶠ[nhds β] fun x ↦
      A * wignerSmallD d i (k + 1) x - (μ - m * Real.cos x) / Real.sin x * wignerSmallD d i k x :=
    (Real.continuous_sin.continuousAt.eventually_ne hs).mono fun x hx ↦
      deriv_wignerSmallD_eq hk hx
  have hg : HasDerivAt (fun x ↦ (μ - m * Real.cos x) / Real.sin x)
      (((0 - m * -Real.sin β) * Real.sin β - (μ - m * Real.cos β) * Real.cos β) /
        Real.sin β ^ 2) β :=
    ((hasDerivAt_const β μ).sub ((Real.hasDerivAt_cos β).const_mul m)).div
      (Real.hasDerivAt_sin β) hs
  rw [hev.deriv_eq, ((hasDerivAt_sqrt_mul_wignerSmallD_succ hk hs).fun_sub
    (hg.fun_mul (hasDerivAt_wignerSmallD_of_le d i k hk β))).deriv, deriv_wignerSmallD_eq hk hs,
    Real.cot_eq_cos_div_sin, sqrt_mul_wignerSmallD_pred_eq hk hs]
  -- insert `A² = (j - m)(j + m + 1)`
  have hA : A ^ 2 = (d / 2 - m) * (d / 2 + m + 1) := by
    rw [Real.sq_sqrt (by positivity), show m = k - d / 2 from magneticWeight_def d k,
      Nat.cast_sub hk]
    ring
  rw [hA]
  -- the two sides differ by a multiple of `sin² β + cos² β - 1`
  refine sub_eq_zero.mp (Eq.trans (b := m ^ 2 * wignerSmallD d i k β *
    (Real.sin β ^ 2 + Real.cos β ^ 2 - 1) / Real.sin β ^ 2) (by field_simp; ring) ?_)
  rw [Real.sin_sq_add_cos_sq, sub_self, mul_zero, zero_div]

end TauCeti.SU2
