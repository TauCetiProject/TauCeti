/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.ForwardDiff
public import TauCeti.RingTheory.Polynomial.Bernstein.Basic
import TauCeti.Algebra.Group.ForwardDiff.Basic
import TauCeti.Algebra.Polynomial.Degree.Operations

/-!
# The Bernstein polynomial of a function

The Bernstein polynomial of degree at most `n` of a function `f : K → K` on a field `K` is
`Bₙ f = ∑_{k ≤ n} f(k/n) bₙ,ₖ`, with Mathlib's Bernstein basis
`bₙ,ₖ = bernsteinPolynomial K n k`. This file develops its algebra: the `k`-th derivative of
`Bₙ f` is the falling factorial `n(n - 1)⋯(n - k + 1)` times the Bernstein sum of degree `n - k` of
the `k`-th forward differences of `f` with step `1/n`; the coefficient of `Xᵏ` in `Bₙ f` is the
binomial coefficient `C(n, k)` times the `k`-th forward difference of `f` at `0` with step `1/n`;
and `Bₙ` has degree at most `n` and does not raise the degree of a polynomial.

The first two facts are the identities `bernsteinPolynomial.iterate_derivative_sum_smul` and
`bernsteinPolynomial.sum_smul_eq_sum_fwdDiff` for Bernstein sums `∑_{ν ≤ n} c ν • bₙ,ν` with
arbitrary coefficients, applied to the samples `c ν = f(ν/n)` with the change of step
`TauCeti.fwdDiff_iter_natCast_mul`.

## Main definitions

* `TauCeti.bernsteinPoly n f`: the polynomial `Bₙ f = ∑_{k ≤ n} f(k/n) bₙ,ₖ`. Since `k / 0 = 0`,
  `B₀ f` is the constant `f 0`.

## Main statements

* `TauCeti.eval_bernsteinPoly`: the values of `Bₙ f`.
* `TauCeti.iterate_derivative_bernsteinPoly`: the derivatives of `Bₙ f`, with forward differences
  of step `1/n`.
* `TauCeti.bernsteinPoly_eq_sum_fwdDiff`, `TauCeti.coeff_bernsteinPoly`: the expansion
  `Bₙ f = ∑_{k ≤ n} C(n, k) Δᵏf(0) Xᵏ`, with forward differences of step `1/n`.
* `TauCeti.natDegree_bernsteinPoly_le`: `Bₙ f` has degree at most `n`.
* `Polynomial.natDegree_bernsteinPoly_eval_le`: `Bₙ p` has degree at most that of the polynomial
  `p`.
* `Polynomial.natDegree_bernsteinPoly_eval`: in characteristic zero the degrees are equal when the
  degree of `p` is at most `n`.

## References

* R. A. DeVore and G. G. Lorentz, *Constructive Approximation*, Grundlehren 303, Springer, 1993,
  Chapter 10, §1, p. 303, and (2.2)-(2.4), pp. 305-306.
* J. de Villiers, *Mathematics of Approximation*, Mathematics Textbooks for Science and
  Engineering 1, Atlantis Press, 2012, (3.3.1), p. 53, and (3.4.15)-(3.4.16), p. 64.
-/

public section

noncomputable section

open Polynomial Finset
open scoped fwdDiff

/-! ### The Bernstein polynomial of a function -/

namespace TauCeti

variable {K : Type*} [Field K]

/-- The Bernstein polynomial `Bₙ f = ∑_{k ≤ n} f(k/n) bₙ,ₖ` of a function `f`, with Mathlib's
Bernstein basis polynomials `bₙ,ₖ = C(n, k) Xᵏ (1 - X)ⁿ⁻ᵏ`. For `n = 0` it is the constant
`f 0`. -/
def bernsteinPoly (n : ℕ) (f : K → K) : K[X] :=
  ∑ k ∈ range (n + 1), C (f (k / n)) * bernsteinPolynomial K n k

/-- The definition of `Bₙ f`, as a sum over the Bernstein basis. -/
theorem bernsteinPoly_def (n : ℕ) (f : K → K) :
    bernsteinPoly n f = ∑ k ∈ range (n + 1), C (f (k / n)) * bernsteinPolynomial K n k := (rfl)

/-- `Bₙ f` as a Bernstein sum with coefficients `f(k/n)`. -/
theorem bernsteinPoly_eq_sum_smul (n : ℕ) (f : K → K) :
    bernsteinPoly n f = ∑ k ∈ range (n + 1), f (k / n) • bernsteinPolynomial K n k := by
  simp only [bernsteinPoly_def, smul_eq_C_mul]

/-- The value of `Bₙ f` at `x` is `∑_{k ≤ n} f(k/n) bₙ,ₖ(x)`. -/
theorem eval_bernsteinPoly (n : ℕ) (f : K → K) (x : K) :
    (bernsteinPoly n f).eval x =
      ∑ k ∈ range (n + 1), f (k / n) * (bernsteinPolynomial K n k).eval x := by
  simp only [bernsteinPoly_def, eval_finsetSum, eval_mul, eval_C]

/-- `Bₙ f` depends only on the values of `f` at the nodes `k/n`, `k ≤ n`. -/
theorem bernsteinPoly_congr {n : ℕ} {f g : K → K} (h : ∀ k ≤ n, f (k / n) = g (k / n)) :
    bernsteinPoly n f = bernsteinPoly n g := by
  simp only [bernsteinPoly_def]
  exact sum_congr rfl fun k hk ↦ by rw [h k (Nat.lt_succ_iff.1 (mem_range.1 hk))]

/-- `B₀ f` is the constant `f 0`. -/
@[simp]
theorem bernsteinPoly_zero_left (f : K → K) : bernsteinPoly 0 f = C (f 0) := by
  simp [bernsteinPoly_def, bernsteinPolynomial]

/-- The Bernstein polynomial of the zero function is zero. -/
@[simp]
theorem bernsteinPoly_zero (n : ℕ) : bernsteinPoly n (0 : K → K) = 0 := by
  simp [bernsteinPoly_def]

/-- Bernstein operators are additive. -/
@[simp]
theorem bernsteinPoly_add (n : ℕ) (f g : K → K) :
    bernsteinPoly n (f + g) = bernsteinPoly n f + bernsteinPoly n g := by
  simp [bernsteinPoly_def, add_mul, sum_add_distrib]

/-- Bernstein operators commute with scalar multiplication. -/
@[simp]
theorem bernsteinPoly_smul (n : ℕ) (a : K) (f : K → K) :
    bernsteinPoly n (a • f) = a • bernsteinPoly n f := by
  simp [bernsteinPoly_eq_sum_smul, smul_sum, mul_smul]

/-- Bernstein operators commute with negation. -/
@[simp]
theorem bernsteinPoly_neg (n : ℕ) (f : K → K) :
    bernsteinPoly n (-f) = -bernsteinPoly n f := by
  simpa using bernsteinPoly_smul n (-1 : K) f

/-- Bernstein operators preserve differences of functions. -/
@[simp]
theorem bernsteinPoly_sub (n : ℕ) (f g : K → K) :
    bernsteinPoly n (f - g) = bernsteinPoly n f - bernsteinPoly n g := by
  simp [sub_eq_add_neg]

/-- Bernstein operators fix constants. -/
@[simp]
theorem bernsteinPoly_const (n : ℕ) (a : K) : bernsteinPoly n (fun _ ↦ a) = C a := by
  rw [bernsteinPoly_def, ← mul_sum, bernsteinPolynomial.sum, mul_one]

/-- `Bₙ` fixes the identity function as soon as `n ≠ 0` in `K`. -/
@[simp]
theorem bernsteinPoly_id {n : ℕ} (hn : (n : K) ≠ 0) : bernsteinPoly n (fun x : K ↦ x) = X := by
  have h := congrArg ((n : K)⁻¹ • ·) (bernsteinPolynomial.sum_smul K n)
  simp only [smul_sum, ← Nat.cast_smul_eq_nsmul K, smul_smul, inv_mul_cancel₀ hn, one_smul] at h
  simp only [bernsteinPoly_eq_sum_smul, div_eq_inv_mul, h]

/-- If `(n : K) ≠ 0`, the barycentre of the nodes `k/n` for `k ≤ n` with weights
`bₙ,ₖ(x)` is `x`. -/
theorem sum_eval_bernsteinPolynomial_smul_div {n : ℕ} (hn : (n : K) ≠ 0) (x : K) :
    ∑ k ∈ range (n + 1), (bernsteinPolynomial K n k).eval x • ((k : K) / n) = x := by
  have h := TauCeti.eval_bernsteinPoly n (fun t : K ↦ t) x
  rw [bernsteinPoly_id hn, eval_X] at h
  simpa only [smul_eq_mul, mul_comm] using h.symm

/-- `Bₙ f` interpolates `f` at `0`. -/
@[simp]
theorem eval_zero_bernsteinPoly (n : ℕ) (f : K → K) : (bernsteinPoly n f).eval 0 = f 0 := by
  simp [bernsteinPoly_def, eval_finsetSum, bernsteinPolynomial.eval_at_0]

/-- `Bₙ f` interpolates `f` at `1` as soon as `n ≠ 0` in `K`. -/
@[simp]
theorem eval_one_bernsteinPoly {n : ℕ} (hn : (n : K) ≠ 0) (f : K → K) :
    (bernsteinPoly n f).eval 1 = f 1 := by
  simp [bernsteinPoly_def, eval_finsetSum, bernsteinPolynomial.eval_at_1, hn]

/-- **The derivatives of a Bernstein polynomial**: with `h = 1/n`,
`(Bₙ f)⁽ᵏ⁾ = n(n - 1)⋯(n - k + 1) ∑_{ν ≤ n - k} Δₕᵏf(ν/n) bₙ₋ₖ,ᵥ`. Both sides vanish for
`k > n`. -/
theorem iterate_derivative_bernsteinPoly (n k : ℕ) (f : K → K) :
    derivative^[k] (bernsteinPoly n f) = (n.descFactorial k : K) •
      ∑ ν ∈ range (n - k + 1),
        C (Δ_[1 / (n : K)]^[k] f (ν / n)) * bernsteinPolynomial K (n - k) ν := by
  rw [bernsteinPoly_eq_sum_smul, bernsteinPolynomial.iterate_derivative_sum_smul]
  simp only [div_eq_mul_inv, fwdDiff_iter_natCast_mul, one_mul, Nat.cast_smul_eq_nsmul,
    smul_eq_C_mul]

/-- **The expansion of a Bernstein polynomial in powers of `X`**: with `h = 1/n`,
`Bₙ f = ∑_{k ≤ n} C(n, k) Δₕᵏf(0) Xᵏ`. -/
theorem bernsteinPoly_eq_sum_fwdDiff (n : ℕ) (f : K → K) :
    bernsteinPoly n f =
      ∑ k ∈ range (n + 1), C (n.choose k * Δ_[1 / (n : K)]^[k] f 0) * X ^ k := by
  rw [bernsteinPoly_eq_sum_smul, bernsteinPolynomial.sum_smul_eq_sum_fwdDiff]
  simp only [div_eq_mul_inv, fwdDiff_iter_natCast_mul, one_mul, Nat.cast_zero, zero_mul,
    nsmul_eq_mul, smul_eq_C_mul]

/-- The coefficient of `Xᵏ` in `Bₙ f` is `C(n, k) Δₕᵏf(0)` with `h = 1/n`; it vanishes for
`k > n`. -/
theorem coeff_bernsteinPoly (n k : ℕ) (f : K → K) :
    (bernsteinPoly n f).coeff k = n.choose k * Δ_[1 / (n : K)]^[k] f 0 := by
  rw [bernsteinPoly_eq_sum_fwdDiff, finsetSum_coeff]
  simp only [coeff_C_mul_X_pow, sum_ite_eq, mem_range]
  split_ifs with h
  · rfl
  · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, zero_mul]

/-- The Bernstein polynomial `Bₙ f` has degree at most `n`. -/
theorem natDegree_bernsteinPoly_le (n : ℕ) (f : K → K) : (bernsteinPoly n f).natDegree ≤ n :=
  natDegree_le_iff_coeff_eq_zero.2 fun k hk ↦ by
    rw [coeff_bernsteinPoly, Nat.choose_eq_zero_of_lt hk, Nat.cast_zero, zero_mul]

/-- The coefficients of the Bernstein polynomial of a polynomial `p`, by differences of step `1` of
the rescaled polynomial `p(X/n)`. -/
private theorem coeff_bernsteinPoly_eval (p : K[X]) (n k : ℕ) :
    (bernsteinPoly n p.eval).coeff k =
      n.choose k * Δ_[1]^[k] (p.comp (C (n : K)⁻¹ * X)).eval 0 := by
  have h := fwdDiff_iter_comp_addMonoidHom (AddMonoidHom.mulLeft (n : K)⁻¹) p.eval 1 k 0
  simp only [AddMonoidHom.coe_mulLeft, mul_one, mul_zero] at h
  simp only [coeff_bernsteinPoly, one_div, ← h, eval_comp, eval_mul, eval_C, eval_X]

end TauCeti

namespace Polynomial

open TauCeti

variable {K : Type*} [Field K]

/-- Bernstein operators do not raise the degree of a polynomial. -/
theorem natDegree_bernsteinPoly_eval_le (p : K[X]) (n : ℕ) :
    (bernsteinPoly n fun x ↦ p.eval x).natDegree ≤ p.natDegree := by
  refine natDegree_le_iff_coeff_eq_zero.2 fun k hk ↦ ?_
  have hq : (p.comp (C (n : K)⁻¹ * X)).natDegree < k :=
    (natDegree_comp_C_mul_X_le (n : K)⁻¹ p).trans_lt hk
  rw [coeff_bernsteinPoly_eval, fwdDiff_iter_eq_zero_of_degree_lt hq, Pi.zero_apply, mul_zero]

/-- In characteristic zero, the Bernstein operator `Bₙ` does not raise the degree of a polynomial,
and preserves it when it is at most `n`. -/
theorem natDegree_bernsteinPoly_eval [CharZero K] (p : K[X]) (n : ℕ) :
    (bernsteinPoly n fun x ↦ p.eval x).natDegree ≤ p.natDegree ∧
      (p.natDegree ≤ n → (bernsteinPoly n fun x ↦ p.eval x).natDegree = p.natDegree) := by
  have hle := natDegree_bernsteinPoly_eval_le p n
  refine ⟨hle, fun hpn ↦ hle.antisymm ?_⟩
  rcases Nat.eq_zero_or_pos p.natDegree with h0 | h0
  · simp [h0]
  have hn : (n : K)⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.2 (by omega))
  have hdeg : (p.comp (C (n : K)⁻¹ * X)).natDegree = p.natDegree := by
    rw [natDegree_comp, natDegree_C_mul_X _ hn, mul_one]
  have hlead : (p.comp (C (n : K)⁻¹ * X)).leadingCoeff ≠ 0 :=
    leadingCoeff_ne_zero.2 (ne_zero_of_natDegree_gt (hdeg.symm ▸ h0))
  -- the top coefficient is `C(n, m) m!` times the leading coefficient of `p(X/n)`
  refine le_natDegree_of_ne_zero ?_
  rw [coeff_bernsteinPoly_eval, ← hdeg, fwdDiff_iter_degree_eq_factorial]
  have hchoose := (Nat.choose_pos (hdeg.trans_le hpn)).ne'
  simp [hchoose, hlead, Nat.factorial_ne_zero]

end Polynomial
