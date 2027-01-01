/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.SU2.WignerSmallD.Basic
public import TauCeti.Analysis.SpecialFunctions.Jacobi.Trigonometric
import TauCeti.Algebra.Ring.Parity
import TauCeti.RingTheory.Polynomial.Jacobi.Derivative

/-!
# Jacobi and Legendre forms of Wigner's small `d`-functions

Edmonds's reduced matrix element `d^j_{m'm}(β)` (`TauCeti.SU2.wignerSmallD d i k β`, with `d = 2j`,
`i = j + m'`, `k = j + m`) is a Jacobi polynomial in `cos β` times half-angle powers
(Edmonds (4.1.23)): with `a = |m' - m|`, `b = |m' + m|` and `r = j - max(|m'|, |m|)`,

`d^j_{m'm}(β) = (-1)^{max(m - m', 0)} √(r!(d-r)!/((r+a)!(r+b)!)) sin(β/2)^a cos(β/2)^b
P_r^{(a,b)}(cos β)`

for all admissible indices `i, k ≤ d` and every real `β`, where
`P_r^{(a,b)} = Polynomial.jacobi a b r`. At integral spin `l` and `m = 0` the parameters are
`a = b = |m'|`, and the Jacobi form gives the Legendre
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
`wignerSmallD_eq_jacobi`, `wignerSmallD_two_mul_self`, `wignerSmallD_eq_ferrers` and
`factorial_product_eq` (the normalization case analysis) in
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

/-- The right side of the Jacobi form without its sign, in terms of the parameters `a`, `b` and the
degree `r`: `√(r!(d-r)!/((r+a)!(r+b)!)) sin(β/2)^a cos(β/2)^b P_r^{(a,b)}(cos β)`. -/
private noncomputable def jacobiForm (d a b r : ℕ) (β : ℝ) : ℝ :=
  Real.sqrt ((r ! * (d - r)! : ℕ) / ((r + a)! * (r + b)! : ℕ)) * Real.sin (β / 2) ^ a *
    Real.cos (β / 2) ^ b * (jacobi (a : ℝ) (b : ℝ) r).eval (Real.cos β)

/-- The Jacobi form in the case `k ≤ i ≤ d`, `d ≤ i + k` (Edmonds's case `m' ≥ m`, `m' + m ≥ 0`):
there `a = i - k`, `b = i + k - d`, `r = d - i`, and the two finite sums agree termwise. -/
private theorem wignerSmallD_eq_jacobiForm_of_le {d i k : ℕ} (hi : i ≤ d) (hki : k ≤ i)
    (hd : d ≤ i + k) (β : ℝ) :
    wignerSmallD d i k β = jacobiForm d (i - k) (i + k - d) (d - i) β := by
  -- Match the factorial indices in the two normalizing constants.
  have hdi : d - (d - i) = i := by omega
  have ha : d - i + (i - k) = d - k := by omega
  have hb : d - i + (i + k - d) = k := by omega
  rw [wignerSmallD_def, ite_eq_left ⟨hi, by omega⟩, jacobiForm, eval_cos_jacobi_natCast,
    hdi, ha, hb, mul_comm (d - i)! i !, mul_comm (d - k)! k !, mul_sum,
    mul_sum]
  refine sum_congr rfl fun s hs => ?_
  have hs' : s ≤ d - i := Nat.lt_succ_iff.1 (mem_range.1 hs)
  -- Split off the half-angle powers outside the Jacobi sum.
  have hcos : 2 * s + i + k - d = (i + k - d) + 2 * s := by omega
  have hsin : 2 * d - i - k - 2 * s = (i - k) + 2 * (d - i - s) := by omega
  rw [hcos, hsin, pow_add, pow_add]
  push_cast
  ring

/-- The Jacobi form with the sign separated: for `i, k ≤ d`, `d^j_{m'm}(β)` is `(-1)^{max(k-i, 0)}`
times `jacobiForm` at `a = |i - k|`, `b = |d - i - k|`, `r = min(i, k, d - i, d - k)`. For
`d ≤ i + k` this is the case `k ≤ i` above or, when `i ≤ k`, follows from it by the symmetry
`d_{m'm} = (-1)^{m'-m} d_{mm'}`; the case `i + k ≤ d` follows by `d_{m'm} = (-1)^{m'-m} d_{-m',-m}`.
-/
private theorem wignerSmallD_eq_jacobiForm {d i k : ℕ} (hi : i ≤ d) (hk : k ≤ d) (β : ℝ) :
    wignerSmallD d i k β = (-1) ^ (k - i) * jacobiForm d (Int.natAbs ((i : ℤ) - k))
      (Int.natAbs ((d : ℤ) - i - k)) (min (min i k) (min (d - i) (d - k))) β := by
  -- The case `d ≤ i + k`, for all admissible `i` and `k`.
  have hcase (i k : ℕ) (hi : i ≤ d) (hk : k ≤ d) (hd : d ≤ i + k) :
      wignerSmallD d i k β = (-1) ^ (k - i) * jacobiForm d (Int.natAbs ((i : ℤ) - k))
        (Int.natAbs ((d : ℤ) - i - k)) (min (min i k) (min (d - i) (d - k))) β := by
    have hb : Int.natAbs ((d : ℤ) - i - k) = i + k - d := by omega
    rw [hb]
    rcases le_total k i with h | h
    · have ha : Int.natAbs ((i : ℤ) - k) = i - k := by omega
      have hr : min (min i k) (min (d - i) (d - k)) = d - i := by omega
      rw [wignerSmallD_eq_jacobiForm_of_le hi h hd, ha, hr]
      simp only [Nat.sub_eq_zero_of_le h, pow_zero, one_mul]
    · have ha : Int.natAbs ((i : ℤ) - k) = k - i := by omega
      have hr : min (min i k) (min (d - i) (d - k)) = d - k := by omega
      rw [wignerSmallD_swap, wignerSmallD_eq_jacobiForm_of_le hk h (by omega), ha, hr,
        add_comm k i]
      congr 1
      exact neg_one_pow_congr (by simp only [Nat.even_iff]; omega)
  rcases le_total d (i + k) with hd | hd
  · exact hcase i k hi hk hd
  -- Reflection preserves the absolute parameters and degree, and changes only the sign.
  have ha : Int.natAbs (((d - i : ℕ) : ℤ) - (d - k : ℕ)) =
      Int.natAbs ((i : ℤ) - k) := by omega
  have hb : Int.natAbs ((d : ℤ) - (d - i : ℕ) - (d - k : ℕ)) =
      Int.natAbs ((d : ℤ) - i - k) := by omega
  have hr : min (min (d - i) (d - k)) (min (d - (d - i)) (d - (d - k))) =
      min (min i k) (min (d - i) (d - k)) := by omega
  rw [wignerSmallD_reflect d i k hi hk, hcase (d - i) (d - k) (Nat.sub_le d i)
      (Nat.sub_le d k) (by omega), ha, hb, hr, ← mul_assoc, ← pow_add]
  congr 1
  exact neg_one_pow_congr (by simp only [Nat.even_iff]; omega)

/-- **The Jacobi form** of Wigner's small `d`-function (Edmonds (4.1.23), extended to all
admissible indices `i, k ≤ d`). With `a = |i - k| = |m' - m|`,
`b = |d - i - k| = |m' + m|` and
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
  have ha : Int.natAbs ((l : ℤ) - l) = 0 := by omega
  have hb : Int.natAbs (((2 * l : ℕ) : ℤ) - l - l) = 0 := by omega
  have hr : min (min l l) (min (2 * l - l) (2 * l - l)) = l := by omega
  have hl : 2 * l - l = l := by omega
  rw [wignerSmallD_eq_jacobiForm (by omega) (by omega), jacobiForm, ha, hb, hr, hl]
  simp only [Nat.sub_self, pow_zero, one_mul, add_zero]
  rw [div_self (by positivity), Real.sqrt_one]
  simp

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
  -- In the central column the two Jacobi parameters are both `n`, with degree `l - n`.
  have ha : Int.natAbs (((l + n : ℕ) : ℤ) - l) = n := by omega
  have hb : Int.natAbs (((2 * l : ℕ) : ℤ) - (l + n : ℕ) - l) = n := by omega
  have hr : min (min (l + n) l) (min (2 * l - (l + n)) (2 * l - l)) = l - n := by omega
  have hdegree : 2 * l - (l - n) = l + n := by omega
  have hsum : l - n + n = l := by omega
  have hsign : l - (l + n) = 0 := by omega
  rw [wignerSmallD_eq_jacobiForm (by omega) (by omega), jacobiForm,
    iterate_derivative_jacobi_zero_zero hn, ha, hb, hr, hdegree, hsum, hsin]
  simp only [eval_mul, eval_C, hsign, pow_zero, one_mul]
  -- `√((l-n)!(l+n)!/(l!)²) = √((l-n)!/(l+n)!) (l+n)!/l!`.
  have hl : (l ! : ℝ) ≠ 0 := by positivity
  have hln : ((l + n)! : ℝ) ≠ 0 := by positivity
  have hnorm : (((l - n)! * (l + n)! : ℕ) : ℝ) / ((l ! * l ! : ℕ) : ℝ) =
      ((l - n)! : ℝ) / (l + n)! * (((l + n)! : ℝ) / l !) ^ 2 := by
    push_cast
    field_simp
  rw [hnorm, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  field_simp
  ring

/-- The reflection of `TauCeti.SU2.wignerSmallD_eq_ferrers`: for `n ≤ l`,
`d^l_{-n,0}(β) = (-1)^n √((l-n)!/(l+n)!) sin^n β P_l^{(n)}(cos β)`. -/
theorem wignerSmallD_eq_ferrers_neg {l n : ℕ} (hn : n ≤ l) (β : ℝ) :
    wignerSmallD (2 * l) (l - n) l β =
      (-1) ^ n * Real.sqrt ((l - n).factorial / (l + n).factorial) * Real.sin β ^ n *
        ((derivative^[n]) (jacobi (0 : ℝ) 0 l)).eval (Real.cos β) := by
  have hrow : 2 * l - (l - n) = l + n := by omega
  have hcol : 2 * l - l = l := by omega
  rw [wignerSmallD_reflect (2 * l) (l - n) l (by omega) (by omega), hrow, hcol,
    wignerSmallD_eq_ferrers, neg_one_pow_add_eq_sub (Nat.sub_le l n), Nat.sub_sub_self hn]
  ring

/-- Reflecting the first index about the central index changes the sign of the central column of
Wigner's small `d`-function by `(-1) ^ (i + l)`. -/
theorem wignerSmallD_two_mul_sub (l i : ℕ) (hi : i ≤ 2 * l) (β : ℝ) :
    wignerSmallD (2 * l) (2 * l - i) l β =
      (-1) ^ (i + l) * wignerSmallD (2 * l) i l β := by
  rcases le_or_gt l i with h | h
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le h
    have hn : n ≤ l := by omega
    have hs : (-1 : ℝ) ^ (l + n + l) = (-1) ^ n := by
      rw [show l + n + l = n + 2 * l by omega, neg_one_pow_add_two_mul]
    rw [show 2 * l - (l + n) = l - n by omega, wignerSmallD_eq_ferrers_neg hn,
      wignerSmallD_eq_ferrers, hs]
    ring
  · obtain ⟨n, hn, rfl⟩ : ∃ n, n ≤ l ∧ i = l - n := ⟨l - i, by omega, by omega⟩
    have hs : (-1 : ℝ) ^ (l - n + l) = (-1) ^ n := by
      rw [show l - n + l = n + 2 * (l - n) by omega, neg_one_pow_add_two_mul]
    rw [show 2 * l - (l - n) = l + n by omega, wignerSmallD_eq_ferrers_neg hn,
      wignerSmallD_eq_ferrers, hs]
    have hc : ((-1 : ℝ) ^ n) * (-1) ^ n = 1 := neg_one_pow_mul_neg_one_pow _
    linear_combination
      -(Real.sqrt ((l - n).factorial / (l + n).factorial) * Real.sin β ^ n *
        ((derivative^[n]) (jacobi (0 : ℝ) 0 l)).eval (Real.cos β)) * hc

end TauCeti.SU2
