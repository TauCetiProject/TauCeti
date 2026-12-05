/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.SU2.WignerSmallD
public import TauCeti.RingTheory.Polynomial.Jacobi.Basic
import TauCeti.RingTheory.Polynomial.Jacobi.Derivative

/-!
# Jacobi and Legendre forms of Wigner's small `d`-functions

Edmonds's reduced matrix element `d^j_{m'm}(β)` (`TauCeti.SU2.wignerSmallD d i k β`, with `d = 2j`,
`i = j + m'`, `k = j + m`) is a Jacobi polynomial in `cos β` times half-angle powers
(Edmonds (4.1.23)): with `a = |m' - m|`, `b = |m' + m|` and `r = j - max(|m'|, |m|)`,

`d^j_{m'm}(β) = (-1)^{max(m - m', 0)} √(r!(d-r)!/((r+a)!(r+b)!)) sin(β/2)^a cos(β/2)^b
P_r^{(a,b)}(cos β)`

for all indices and every real `β`, where `P_r^{(a,b)} = Polynomial.jacobi a b r`. At integral
spin `l` and `m = 0` the parameters are `a = b = |m'|`, and the Jacobi form gives the Legendre
polynomial `d^l_{00}(β) = P_l(cos β)` and the signed derivative form
`d^l_{n0}(β) = √((l-n)!/(l+n)!) sin^n β P_l^{(n)}(cos β)` for every real `β`.
For `0 ≤ β ≤ π` and `n ≤ l`, this is `d^l_{n0}(β) = √((l-n)!/(l+n)!) P_l^n(cos β)` with
Edmonds's Ferrers function, without the Condon–Shortley phase (Edmonds (4.1.24), (4.1.26)).

## Main results

* `TauCeti.SU2.wignerSmallD_eq_jacobi`: the Jacobi form, for `i, k ≤ d`.
* `TauCeti.SU2.wignerSmallD_two_mul_self`: `d^l_{00}(β) = P_l(cos β)`.
* `TauCeti.SU2.wignerSmallD_eq_ferrers`: the signed derivative form
  `d^l_{n0}(β) = √((l-n)!/(l+n)!) sin^n β P_l^{(n)}(cos β)` for every real `β`.

## Implementation notes

In the case `m' ≥ m`, `m' + m ≥ 0` (that is `k ≤ i`, `d ≤ i + k`) the finite sum defining
`wignerSmallD` and the binomial expansion of `P_r^{(a,b)}(cos β)` (DLMF 18.5.8, with
`cos β - 1 = -2 sin²(β/2)` and `cos β + 1 = 2 cos²(β/2)`) agree term by term; the other cases
follow from the symmetries `d_{m'm} = (-1)^{m'-m} d_{mm'} = (-1)^{m'-m} d_{-m',-m}`
(`TauCeti.SU2.wignerSmallD_swap`, `TauCeti.SU2.wignerSmallD_reflect`), which leave `a`, `b` and
`r` unchanged. The associated Legendre form uses the derivative formula
`Polynomial.derivative_jacobi` (DLMF 18.9.15) `n` times.

The statements and the case analysis of the normalization are adapted from
`wignerSmallD_eq_jacobi`, `wignerSmallD_two_mul_self` and `wignerSmallD_eq_ferrers` in
`SFVK/SU2/SpecialFunctions.lean` of B. Braams, `lean-SFVK`
(<https://github.com/bjbraams/lean-SFVK>).

## References

* A. R. Edmonds, *Angular Momentum in Quantum Mechanics*, Princeton University Press, 1957,
  (4.1.23)–(4.1.26), pp. 58–59.
* NIST *Digital Library of Mathematical Functions*, 18.5.8 and 18.9.15, <https://dlmf.nist.gov/18>.
-/

public section

open Finset Polynomial
open scoped Nat

namespace TauCeti.SU2

/-- At natural parameters the coefficients of the Jacobi polynomial are products of binomial
coefficients: `(b + k + 1)_i (a + i + 1)_k / (i! k!) = C(b + k + i, i) C(a + i + k, k)`. -/
private theorem jacobiCoeff_natCast (a b i k : ℕ) :
    jacobiCoeff (a : ℝ) (b : ℝ) i k = ((b + k + i).choose i * (a + i + k).choose k : ℕ) := by
  rw [jacobiCoeff_def, ← eval_eq_smeval, ← eval_eq_smeval,
    show (b : ℝ) + k + 1 = ((b + k + 1 : ℕ) : ℝ) by push_cast; ring,
    show (a : ℝ) + i + 1 = ((a + i + 1 : ℕ) : ℝ) by push_cast; ring,
    ascPochhammer_nat_eq_natCast_ascFactorial, ascPochhammer_nat_eq_natCast_ascFactorial,
    Nat.ascFactorial_eq_factorial_mul_choose, Nat.ascFactorial_eq_factorial_mul_choose,
    Rat.smul_def]
  have hi : (i ! : ℝ) ≠ 0 := Nat.cast_ne_zero.2 i.factorial_ne_zero
  have hk : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.2 k.factorial_ne_zero
  push_cast
  field_simp

/-- The Jacobi polynomial with natural parameters at `cos β`, in half-angle powers:
`P_r^{(a,b)}(cos β) = ∑_{j ≤ r} C(r + a, j) C(r + b, r - j) (-1)^{r-j} cos(β/2)^{2j}
sin(β/2)^{2(r-j)}`. -/
private theorem eval_cos_jacobi_natCast (a b r : ℕ) (β : ℝ) :
    (jacobi (a : ℝ) (b : ℝ) r).eval (Real.cos β) =
      ∑ j ∈ range (r + 1), ((r + a).choose j * (r + b).choose (r - j) : ℕ) * (-1) ^ (r - j) *
        Real.cos (β / 2) ^ (2 * j) * Real.sin (β / 2) ^ (2 * (r - j)) := by
  -- `cos β - 1 = -2 sin²(β/2)` and `cos β + 1 = 2 cos²(β/2)`.
  have hc : Real.cos β = 2 * Real.cos (β / 2) ^ 2 - 1 := by
    rw [← Real.cos_two_mul, mul_div_cancel₀ β two_ne_zero]
  have hm : Real.cos β - 1 = -2 * Real.sin (β / 2) ^ 2 := by
    linear_combination hc + 2 * Real.sin_sq_add_cos_sq (β / 2)
  have hp : Real.cos β + 1 = 2 * Real.cos (β / 2) ^ 2 := by linear_combination hc
  rw [jacobi_def, eval_smul, eval_finsetSum, Rat.smul_def, mul_sum]
  refine sum_congr rfl fun j hj => ?_
  have hj' : j ≤ r := Nat.lt_succ_iff.1 (mem_range.1 hj)
  rw [eval_smul, smul_eq_mul, eval_mul, eval_pow, eval_pow, eval_sub, eval_add, eval_X, eval_one,
    hm, hp, jacobiCoeff_natCast, show b + j + (r - j) = r + b by omega,
    show a + (r - j) + j = r + a by omega]
  have h2 : (2 : ℝ) ^ r = 2 ^ (r - j) * 2 ^ j := by rw [← pow_add, Nat.sub_add_cancel hj']
  push_cast
  rw [h2, mul_pow, mul_pow, ← pow_mul, ← pow_mul, neg_pow, mul_comm (2 : ℕ) (r - j),
    mul_comm (2 : ℕ) j]
  field_simp

/-- The right side of the Jacobi form without its sign, in terms of the parameters `a`, `b` and the
degree `r`: `√(r!(d-r)!/((r+a)!(r+b)!)) sin(β/2)^a cos(β/2)^b P_r^{(a,b)}(cos β)`. -/
private noncomputable def jacobiForm (d a b r : ℕ) (β : ℝ) : ℝ :=
  Real.sqrt ((r ! * (d - r)! : ℕ) / ((r + a)! * (r + b)! : ℕ)) * Real.sin (β / 2) ^ a *
    Real.cos (β / 2) ^ b * (jacobi (a : ℝ) (b : ℝ) r).eval (Real.cos β)

/-- The Jacobi form in the case `k ≤ i`, `d ≤ i + k` (Edmonds's case `m' ≥ m`, `m' + m ≥ 0`):
there `a = i - k`, `b = i + k - d`, `r = d - i`, and the two finite sums agree termwise. -/
private theorem wignerSmallD_eq_jacobiForm_of_le {d i k : ℕ} (hi : i ≤ d) (hki : k ≤ i)
    (hd : d ≤ i + k) (β : ℝ) :
    wignerSmallD d i k β = jacobiForm d (i - k) (i + k - d) (d - i) β := by
  rw [wignerSmallD_def, ite_eq_left ⟨hi, by omega⟩, jacobiForm, eval_cos_jacobi_natCast,
    show d - (d - i) = i by omega, show d - i + (i - k) = d - k by omega,
    show d - i + (i + k - d) = k by omega, mul_comm (d - i)! i !, mul_comm (d - k)! k !, mul_sum,
    mul_sum]
  refine sum_congr rfl fun s hs => ?_
  have hs' : s ≤ d - i := Nat.lt_succ_iff.1 (mem_range.1 hs)
  rw [show 2 * s + i + k - d = (i + k - d) + 2 * s by omega,
    show 2 * d - i - k - 2 * s = (i - k) + 2 * (d - i - s) by omega, pow_add, pow_add]
  push_cast
  ring

/-- The Jacobi form for `d ≤ i + k`: the case `k ≤ i` above, and the case `i ≤ k` from it by the
symmetry `d_{m'm} = (-1)^{m'-m} d_{mm'}`. -/
private theorem wignerSmallD_eq_jacobiForm_of_le_add {d i k : ℕ} (hi : i ≤ d) (hk : k ≤ d)
    (hd : d ≤ i + k) (β : ℝ) :
    wignerSmallD d i k β = (-1) ^ (k - i) * jacobiForm d (Int.natAbs ((i : ℤ) - k))
      (Int.natAbs ((d : ℤ) - i - k)) (min (min i k) (min (d - i) (d - k))) β := by
  rw [show Int.natAbs ((d : ℤ) - i - k) = i + k - d by omega]
  rcases le_total k i with h | h
  · rw [wignerSmallD_eq_jacobiForm_of_le hi h hd, Nat.sub_eq_zero_of_le h, pow_zero, one_mul,
      show Int.natAbs ((i : ℤ) - k) = i - k by omega,
      show min (min i k) (min (d - i) (d - k)) = d - i by omega]
  · rw [wignerSmallD_swap, wignerSmallD_eq_jacobiForm_of_le hk h (by omega),
      show Int.natAbs ((i : ℤ) - k) = k - i by omega,
      show min (min i k) (min (d - i) (d - k)) = d - k by omega, add_comm k i,
      neg_one_pow_eq_pow_mod_two, neg_one_pow_eq_pow_mod_two (k - i), show (i + k) % 2 = (k - i) % 2
        by omega]

/-- The Jacobi form with the sign separated: for `i, k ≤ d`, `d^j_{m'm}(β)` is `(-1)^{max(k-i, 0)}`
times `jacobiForm` at `a = |i - k|`, `b = |d - i - k|`, `r = min(i, k, d - i, d - k)`. The case
`i + k ≤ d` follows from the case `d ≤ i + k` by `d_{m'm} = (-1)^{m'-m} d_{-m',-m}`. -/
private theorem wignerSmallD_eq_jacobiForm {d i k : ℕ} (hi : i ≤ d) (hk : k ≤ d) (β : ℝ) :
    wignerSmallD d i k β = (-1) ^ (k - i) * jacobiForm d (Int.natAbs ((i : ℤ) - k))
      (Int.natAbs ((d : ℤ) - i - k)) (min (min i k) (min (d - i) (d - k))) β := by
  rcases le_total d (i + k) with hd | hd
  · exact wignerSmallD_eq_jacobiForm_of_le_add hi hk hd β
  rw [wignerSmallD_reflect d i k hi hk, wignerSmallD_eq_jacobiForm_of_le_add (Nat.sub_le d i)
      (Nat.sub_le d k) (by omega), ← mul_assoc, ← pow_add,
    show Int.natAbs (((d - i : ℕ) : ℤ) - (d - k : ℕ)) = Int.natAbs ((i : ℤ) - k) by omega,
    show Int.natAbs ((d : ℤ) - (d - i : ℕ) - (d - k : ℕ)) = Int.natAbs ((d : ℤ) - i - k) by omega,
    show min (min (d - i) (d - k)) (min (d - (d - i)) (d - (d - k))) =
      min (min i k) (min (d - i) (d - k)) by omega,
    neg_one_pow_eq_pow_mod_two, neg_one_pow_eq_pow_mod_two (k - i),
    show (i + k + (d - k - (d - i))) % 2 = (k - i) % 2 by omega]

/-- **The Jacobi form** of Wigner's small `d`-function (Edmonds (4.1.23), extended to all
indices). For `i, k ≤ d`, with `a = |i - k| = |m' - m|`, `b = |d - i - k| = |m' + m|` and
`r = min(i, k, d - i, d - k) = j - max(|m'|, |m|)`,
`d^j_{m'm}(β) = (-1)^{max(k - i, 0)} √(r!(d-r)!/((r+a)!(r+b)!)) sin(β/2)^a cos(β/2)^b
P_r^{(a,b)}(cos β)` for every real `β`, with `P_r^{(a,b)} = Polynomial.jacobi a b r`. -/
theorem wignerSmallD_eq_jacobi (d i k : ℕ) (hi : i ≤ d) (hk : k ≤ d) (β : ℝ) :
    let a := Int.natAbs ((i : ℤ) - k)
    let b := Int.natAbs ((d : ℤ) - i - k)
    let r := min (min i k) (min (d - i) (d - k))
    wignerSmallD d i k β =
      (-1) ^ (k - i) *
        Real.sqrt ((r.factorial * (d - r).factorial : ℕ) /
          ((r + a).factorial * (r + b).factorial : ℕ)) *
        Real.sin (β / 2) ^ a * Real.cos (β / 2) ^ b *
        (jacobi (a : ℝ) (b : ℝ) r).eval (Real.cos β) := by
  rw [wignerSmallD_eq_jacobiForm hi hk, jacobiForm]
  simp only [mul_assoc]

/-- **Legendre polynomials are the zonal matrix elements** (Edmonds (4.1.26)): for integral spin
`l`, `d^l_{00}(β) = P_l(cos β)` for every real `β`, with the Legendre polynomial
`P_l = Polynomial.jacobi 0 0 l`. -/
theorem wignerSmallD_two_mul_self (l : ℕ) (β : ℝ) :
    wignerSmallD (2 * l) l l β = (jacobi (0 : ℝ) 0 l).eval (Real.cos β) := by
  rw [wignerSmallD_eq_jacobiForm (by omega) (by omega), jacobiForm, Nat.sub_self, pow_zero,
    one_mul, show Int.natAbs ((l : ℤ) - l) = 0 by omega,
    show Int.natAbs (((2 * l : ℕ) : ℤ) - l - l) = 0 by omega,
    show min (min l l) (min (2 * l - l) (2 * l - l)) = l by omega, show 2 * l - l = l by omega,
    add_zero, div_self (by positivity), Real.sqrt_one]
  simp

/-- The iterated derivative of the Legendre polynomial: for `n ≤ l`,
`P_l^{(n)} = ((l + n)! / (2ⁿ l!)) P_{l-n}^{(n,n)}`. -/
private theorem iterate_derivative_jacobi_zero_zero {l n : ℕ} (hn : n ≤ l) :
    derivative^[n] (jacobi (0 : ℝ) 0 l) =
      C (((l + n)! : ℝ) / (2 ^ n * l !)) * jacobi (n : ℝ) n (l - n) := by
  induction n with
  | zero => simp [div_self (by positivity : (l ! : ℝ) ≠ 0)]
  | succ n ih =>
    obtain ⟨m, rfl⟩ : ∃ m, l = n + 1 + m := ⟨l - (n + 1), by omega⟩
    rw [Function.iterate_succ_apply', ih (by omega), derivative_C_mul,
      show n + 1 + m - n = m + 1 by omega, derivative_jacobi, show n + 1 + m - (n + 1) = m by omega,
      ← Rat.cast_smul_eq_qsmul ℝ, smul_eq_C_mul, ← mul_assoc, ← mul_assoc, ← C_mul, ← C_mul]
    congr 2
    · rw [show n + 1 + m + (n + 1) = (n + 1 + m + n) + 1 by omega, Nat.factorial_succ]
      push_cast
      field_simp
      ring
    · push_cast; ring
    · push_cast; ring

/-- **Signed derivative form** of Wigner's small `d`-function: for integral spin `l`, every `n` and
every real `β`, `d^l_{n0}(β) = √((l-n)!/(l+n)!) sin^n β P_l^{(n)}(cos β)`, with the Legendre
polynomial `P_l = Polynomial.jacobi 0 0 l`. For `0 ≤ β ≤ π` and `n ≤ l`, this gives
`d^l_{n0}(β) = √((l-n)!/(l+n)!) P_l^n(cos β)` with Edmonds's Ferrers function, without the
Condon–Shortley phase (Edmonds (4.1.24)). Its derivative expression uses `|sin β|^n`, which differs
from `sin^n β` for odd `n` when `sin β < 0`. For `n > l` both sides vanish. -/
theorem wignerSmallD_eq_ferrers (l n : ℕ) (β : ℝ) :
    wignerSmallD (2 * l) (l + n) l β =
      Real.sqrt ((l - n).factorial / (l + n).factorial) * Real.sin β ^ n *
        ((derivative^[n]) (jacobi (0 : ℝ) 0 l)).eval (Real.cos β) := by
  rcases lt_or_ge l n with hn | hn
  · rw [wignerSmallD_eq_zero_of_lt_left (by omega), iterate_derivative_eq_zero
      ((natDegree_jacobi_le _ _ _).trans_lt hn), eval_zero, mul_zero]
  have hsin : Real.sin β = 2 * Real.sin (β / 2) * Real.cos (β / 2) := by
    rw [← Real.sin_two_mul, mul_div_cancel₀ β two_ne_zero]
  rw [wignerSmallD_eq_jacobiForm (by omega) (by omega), jacobiForm,
    iterate_derivative_jacobi_zero_zero hn, eval_mul, eval_C, Nat.sub_eq_zero_of_le (by omega),
    pow_zero, one_mul, show Int.natAbs (((l + n : ℕ) : ℤ) - l) = n by omega,
    show Int.natAbs (((2 * l : ℕ) : ℤ) - (l + n : ℕ) - l) = n by omega,
    show min (min (l + n) l) (min (2 * l - (l + n)) (2 * l - l)) = l - n by omega,
    show 2 * l - (l - n) = l + n by omega, show l - n + n = l by omega, hsin]
  -- `√((l-n)!(l+n)!/(l!)²) = √((l-n)!/(l+n)!) (l+n)!/l!`.
  have hl : (l ! : ℝ) ≠ 0 := by positivity
  have hln : ((l + n)! : ℝ) ≠ 0 := by positivity
  rw [show (((l - n)! * (l + n)! : ℕ) : ℝ) / ((l ! * l ! : ℕ) : ℝ) =
      ((l - n)! : ℝ) / (l + n)! * (((l + n)! : ℝ) / l !) ^ 2 by push_cast; field_simp,
    Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  field_simp
  ring

end TauCeti.SU2
