/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Claude
-/
module

public import Mathlib.RingTheory.Polynomial.Dickson
import TauCeti.Algebra.Polynomial.Taylor
import TauCeti.RingTheory.Polynomial.Dickson

/-!
# Rigidity of Dickson polynomials under linear changes of variable

Write `D_n(X) = dickson 1 1 n` for the Dickson polynomial of the first kind with parameter `1`.
Over a commutative ring without zero divisors in which `n > 1` is nonzero, the Dickson polynomial
`D_n` is rigid under linear changes of variable: if `D_n(a X + b) + d = c D_n(X)` with `a ≠ 0`,
then `b = 0`, `c = a ^ n`, and either `n = 2` or `d = 0` and `a = ±1`. Conversely `D_n(±X)` is
`(±1) ^ n D_n(X)`, and for `n = 2` the polynomial `D_2(X) = X ^ 2 - 2` satisfies
`D_2(a X) + 2 - 2 a ^ 2 = a ^ 2 D_2(X)` for every `a`. So up to these explicit solutions a linear
change of variable of `D_n` is never a linear transform of `D_n`. This serves to compare normal
forms built from Dickson polynomials up to linear maps, as in Ritt's second theorem.

The proof compares the three highest coefficients. Writing `D_n(a X + b)` as the Taylor shift of
`D_n` by `b`, rescaled by `a`, the coefficient of `X ^ n` gives `c = a ^ n`, and the coefficient
of `X ^ (n - 1)` is `n a ^ (n - 1) b` on the left and `0` on the right, since the coefficient of
`D_n` below the leading one vanishes. The coefficient `-n` of `X ^ (n - 2)` in `D_n` then gives
`a ^ (n - 2) = a ^ n`, unless `n = 2`, where the constant `d` enters that comparison. Finally
`D_n(±X) = (±1) ^ n D_n(X)` gives `d = 0`.

## Main results

* `TauCeti.dickson_one_one_comp_add_C_eq_iff`: the solutions `(a, b, c, d)` with `a ≠ 0` of
  `D_n(a X + b) + d = c D_n(X)`, for `n > 1` nonzero in the ring.
* `TauCeti.eq_of_dickson_one_one_comp_add_C_eq`: its forward direction in Schinzel's form, with
  `b = 0`, `c = a ^ n`, and `n = 2` or `d = 0` and `a = ±1`.

## References

* A. Schinzel, *Polynomials with Special Regard to Reducibility*, Encyclopedia of Mathematics and
  its Applications 77, Cambridge University Press, 2000, §1.4, Lemma 5, p. 28, with the proof on
  pp. 28–29.
-/

public section

open Polynomial

namespace TauCeti

variable {R : Type*} [CommRing R]

/-- The coefficients of the equation `D_n(a X + b) + d = c D_n(X)`, where `D_n(a X + b)` is
written as the Taylor shift `D_n(X + b)` rescaled by `a`. -/
private theorem coeff_taylor_dickson_mul_pow_add {n : ℕ} {a b c d : R}
    (h : (dickson 1 (1 : R) n).comp (C a * X + C b) + C d = C c * dickson 1 (1 : R) n) (k : ℕ) :
    (taylor b (dickson 1 (1 : R) n)).coeff k * a ^ k + (if k = 0 then d else 0) =
      c * (dickson 1 (1 : R) n).coeff k := by
  have hk := congrArg (fun p : R[X] => p.coeff k) h
  rw [show C a * X + C b = (X + C b).comp (C a * X) by rw [add_comp, X_comp, C_comp], ← comp_assoc,
    ← taylor_apply] at hk
  simp only [coeff_add, comp_C_mul_X_coeff, coeff_C,
    coeff_C_mul] at hk
  simpa only [eq_comm (a := k)] using hk

variable [NoZeroDivisors R]

/-- The first two steps of the rigidity of `D_n`: the coefficients of `X ^ n` and `X ^ (n - 1)`
in `D_n(a X + b) + d = c D_n(X)` give `c = a ^ n` and `b = 0`, for `n > 1` nonzero in `R` and
`a ≠ 0`. -/
private theorem eq_zero_and_eq_pow_of_dickson_one_one_comp_add_C_eq {n : ℕ} (hn : 1 < n)
    (hnR : (n : R) ≠ 0) {a b c d : R} (ha : a ≠ 0)
    (h : (dickson 1 (1 : R) n).comp (C a * X + C b) + C d = C c * dickson 1 (1 : R) n) :
    b = 0 ∧ c = a ^ n := by
  have : Nontrivial R := ⟨⟨n, 0, hnR⟩⟩
  have hdeg : (taylor b (dickson 1 (1 : R) n)).natDegree = n := by
    rw [natDegree_taylor, natDegree_dickson]
  have hlc : (dickson 1 (1 : R) n).leadingCoeff = 1 := by
    rw [leadingCoeff, natDegree_dickson, coeff_dickson_self 1 1 (by omega)]
  -- the coefficient of `X ^ n`
  have htc : (taylor b (dickson 1 (1 : R) n)).coeff n = 1 := by
    have := coeff_natDegree (p := taylor b (dickson 1 (1 : R) n))
    rwa [leadingCoeff_taylor, hlc, hdeg] at this
  have htop := coeff_taylor_dickson_mul_pow_add h n
  simp only [htc, coeff_dickson_self 1 (1 : R) (show n ≠ 0 by omega), show n ≠ 0 by omega,
    ↓reduceIte] at htop
  -- the coefficient of `X ^ (n - 1)`
  have hnext := coeff_taylor_dickson_mul_pow_add h (n - 1)
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hsub : (taylor b (dickson 1 (1 : R) (m + 1))).coeff m = (m + 1 : ℕ) * b := by
    have := nextCoeff_taylor (dickson 1 (1 : R) (m + 1)) b
    rwa [nextCoeff_of_natDegree_pos (by omega), hdeg, Nat.add_sub_cancel, nextCoeff_dickson,
      natDegree_dickson, hlc, zero_add, mul_one] at this
  simp only [Nat.add_sub_cancel, hsub, show m ≠ 0 by omega, ↓reduceIte, coeff_dickson_add_one,
    mul_zero, add_zero] at hnext
  refine ⟨?_, by simpa using htop.symm⟩
  exact (mul_eq_zero.mp ((mul_eq_zero.mp hnext).resolve_right (pow_ne_zero _ ha))).resolve_left
    hnR

omit [NoZeroDivisors R] in
/-- `D_n(a X) = a ^ n D_n(X)` for `a ^ 2 = 1`, by the homogeneity of `D_n`. -/
private theorem dickson_one_one_comp_C_mul_X_of_sq_eq_one {n : ℕ} {a : R} (ha : a ^ 2 = 1) :
    (dickson 1 (1 : R) n).comp (C a * X) = C (a ^ n) * dickson 1 (1 : R) n := by
  simpa [ha] using dickson_sq_mul_comp_C_mul 1 a (1 : R) X n

/-- **Rigidity of the Dickson polynomials**, as a characterisation: over a commutative ring
without zero divisors, for `n > 1` nonzero in the ring and `a ≠ 0`, the polynomial
`D_n(a X + b) + d` is `c D_n(X)` exactly when `b = 0`, `c = a ^ n`, and either `n = 2` and
`d = 2 - 2 a ^ 2`, or `d = 0` and `a = ±1`.

The hypotheses are needed. For `n = 1`, `D_1(a X + b) - b = a D_1(X)` for every `b`. If `n = p`
is the characteristic, then `D_p(X) = X ^ p` and `D_p(X + b) - b ^ p = D_p(X)` for every `b`. For
`a = 0`, `D_n(b) - D_n(b) = 0 · D_n(X)` for every `b`. -/
theorem dickson_one_one_comp_add_C_eq_iff {n : ℕ} (hn : 1 < n) (hnR : (n : R) ≠ 0)
    {a b c d : R} (ha : a ≠ 0) :
    (dickson 1 (1 : R) n).comp (C a * X + C b) + C d = C c * dickson 1 (1 : R) n ↔
      b = 0 ∧ c = a ^ n ∧ ((n = 2 ∧ d = 2 - 2 * a ^ 2) ∨ (d = 0 ∧ (a = 1 ∨ a = -1))) := by
  constructor
  · intro h
    obtain ⟨rfl, rfl⟩ := eq_zero_and_eq_pow_of_dickson_one_one_comp_add_C_eq hn hnR ha h
    refine ⟨rfl, rfl, ?_⟩
    -- the coefficient of `X ^ (n - 2)`, which is `-n` in `D_n`
    have hc := coeff_taylor_dickson_mul_pow_add h (n - 2)
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    rw [taylor_zero, Nat.add_sub_cancel, coeff_dickson_add_two] at hc
    rcases eq_or_ne m 0 with rfl | hm
    · left
      refine ⟨rfl, ?_⟩
      simp only [pow_zero, ↓reduceIte] at hc
      linear_combination hc
    · right
      simp only [hm, ↓reduceIte, add_zero] at hc
      have hsq : a ^ 2 = 1 := by
        have hz : ((m + 2 : ℕ) : R) * a ^ m * (a ^ 2 - 1) = 0 := by
          push_cast at hc ⊢
          linear_combination hc
        rcases mul_eq_zero.mp hz with hz | hz
        · exact absurd hz (mul_ne_zero hnR (pow_ne_zero _ ha))
        · exact sub_eq_zero.mp hz
      refine ⟨?_, sq_eq_one_iff.mp hsq⟩
      simp only [add_zero, C_0, ← dickson_one_one_comp_C_mul_X_of_sq_eq_one hsq] at h
      simpa using h
  · rintro ⟨rfl, rfl, ⟨rfl, rfl⟩ | ⟨rfl, ha'⟩⟩
    · simp only [dickson_two, C_0, add_zero, C_1, one_mul, sub_comp, X_pow_comp, map_sub,
        map_mul, map_pow, map_ofNat]
      norm_num
      ring
    · simp only [C_0, add_zero]
      exact dickson_one_one_comp_C_mul_X_of_sq_eq_one (sq_eq_one_iff.mpr ha')

/-- **Rigidity of the Dickson polynomials** (Schinzel, §1.4, Lemma 5): over a commutative ring
without zero divisors, for `n > 1` nonzero in the ring and `a ≠ 0`, if
`D_n(a X + b) + d = c D_n(X)`, then `b = 0`, `c = a ^ n`, and `n = 2` or (`d = 0` and `a = ±1`).

Schinzel states the lemma over a field and concludes `c = a ^ n` only when `n ≠ 2`; the
coefficient of `X ^ n` gives it in every case. For `n = 2` there are solutions with `a ≠ ±1`, by
`dickson_one_one_comp_add_C_eq_iff`. -/
theorem eq_of_dickson_one_one_comp_add_C_eq {n : ℕ} (hn : 1 < n) (hnR : (n : R) ≠ 0)
    {a b c d : R} (ha : a ≠ 0)
    (h : (dickson 1 (1 : R) n).comp (C a * X + C b) + C d = C c * dickson 1 (1 : R) n) :
    b = 0 ∧ c = a ^ n ∧ (n = 2 ∨ (d = 0 ∧ (a = 1 ∨ a = -1))) := by
  obtain ⟨hb, hc, hd⟩ := (dickson_one_one_comp_add_C_eq_iff hn hnR ha).mp h
  exact ⟨hb, hc, hd.imp And.left id⟩

end TauCeti
