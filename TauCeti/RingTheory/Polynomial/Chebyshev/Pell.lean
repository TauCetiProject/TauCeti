/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Polynomial.Chebyshev

/-!
# The differential Pell equation of the Chebyshev polynomials

The Chebyshev polynomial `Tₙ` of the first kind satisfies the differential Pell equation
`(1 - x²) Tₙ'² = n² (1 - Tₙ²)`, over every commutative ring. Over an integral domain of
characteristic zero, its polynomial solutions of degree `k ≥ 1` are exactly `±Tₖ`: such a
solution satisfies the Chebyshev differential equation `(1 - x²) y'' = x y' - k² y`, whose
polynomial solutions satisfy `2ᵏ⁻¹ y = y_k Tₖ` (comparing leading coefficients, a solution of
degree `d ≠ k` vanishes), and the Pell equation fixes the factor up to sign. We also record the
parity `Tₙ(-x) = (-1)ⁿ Tₙ(x)` as an identity of polynomials.

## Main results

* `Polynomial.Chebyshev.T_comp_neg_X`: `Tₙ ∘ (-X) = (-1)ⁿ Tₙ`.
* `Polynomial.Chebyshev.one_sub_X_sq_mul_derivative_T_sq`: `(1 - X²) Tₙ'² = n² (1 - Tₙ²)`.
* `Polynomial.Chebyshev.eq_zero_of_one_sub_X_sq_mul_derivative_derivative_eq`: the Chebyshev
  differential equation of index `k` has no nonzero polynomial solution of degree other than `k`.
* `Polynomial.Chebyshev.C_mul_eq_C_coeff_mul_T_of_one_sub_X_sq_mul_derivative_derivative_eq`: its
  polynomial solutions `h` satisfy `2ᵏ⁻¹ h = h_k Tₖ`.
* `Polynomial.Chebyshev.eq_T_or_eq_neg_T_of_one_sub_X_sq_mul_derivative_sq_eq`: the polynomial
  solutions of degree `k ≥ 1` of `(1 - X²) g'² = k² (1 - g²)` are `Tₖ` and `-Tₖ`.

## References

* T. J. Rivlin, *Chebyshev Polynomials*, 2nd ed., Wiley, 1990, proof of Theorem 4.1, p. 193.

The proofs are adapted from B. Braams, `lean-POLY`, `POLY/Composition/Commuting.lean`
<https://github.com/bjbraams/lean-POLY>.
-/

public section

namespace Polynomial.Chebyshev

section CommRing

variable {R : Type*} [CommRing R]

/-- **Parity of the Chebyshev polynomials.** `Tₙ(-X) = (-1)ⁿ Tₙ(X)` as polynomials. -/
theorem T_comp_neg_X (n : ℤ) : (T R n).comp (-X) = (n.negOnePow : R[X]) * T R n := by
  -- `p.comp q` is the evaluation at `q` of the image of `p` in `R[X][X]`.
  have h (q : R[X]) : (T R n).comp q = (T R[X] n).eval q := by
    rw [comp, eval₂_eq_eval_map, map_T]
  rw [h, T_eval_neg, ← h, comp_X]

/-- **The differential Pell equation.** `(1 - X²) Tₙ'² = n² (1 - Tₙ²)`. -/
theorem one_sub_X_sq_mul_derivative_T_sq (n : ℤ) :
    (1 - X ^ 2) * derivative (T R n) ^ 2 = (n : R[X]) ^ 2 * (1 - T R n ^ 2) := by
  -- The identity over `ℤ` maps to every commutative ring.
  suffices h : (1 - X ^ 2) * derivative (T ℤ n) ^ 2 = (n : ℤ[X]) ^ 2 * (1 - T ℤ n ^ 2) by
    have hR := congrArg (map (Int.castRingHom R)) h
    simp only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_one,
      Polynomial.map_X, Polynomial.map_intCast, ← derivative_map, map_T] at hR
    exact hR
  set P : ℤ[X] := (1 - X ^ 2) * derivative (T ℤ n) ^ 2 + (n : ℤ[X]) ^ 2 * T ℤ n ^ 2 with hP
  have hd : derivative P = 0 := by
    have h := one_sub_X_sq_mul_derivative_derivative_T_eq_poly_in_T (R := ℤ) n
    simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply,
      Function.id_comp] at h
    simp only [hP, derivative_add, derivative_mul, derivative_sub, derivative_one,
      derivative_X, derivative_pow, derivative_intCast]
    push_cast
    rw [map_ofNat]
    linear_combination (2 * derivative (T ℤ n)) * h
  have h1 : P = Polynomial.C (P.eval 1) := by
    rw [eq_C_of_derivative_eq_zero hd, eval_C]
  simp only [hP, eval_add, eval_mul, eval_sub, eval_one, eval_pow, eval_X, eval_intCast,
    T_eval_one] at h1
  norm_num at h1
  linear_combination h1 - hP

end CommRing

section Domain

variable {R : Type*} [CommRing R] [IsDomain R] [CharZero R]

/-- The Chebyshev differential equation `(1 - X²) h'' = X h' - k² h` of index `k` has no nonzero
polynomial solution whose degree is not `k`. -/
theorem eq_zero_of_one_sub_X_sq_mul_derivative_derivative_eq {k : ℕ} {h : R[X]}
    (hdeg : h.natDegree ≠ k)
    (hode : (1 - X ^ 2) * derivative (derivative h) = X * derivative h - (k : R[X]) ^ 2 * h) :
    h = 0 := by
  by_contra h0
  set d := h.natDegree with hd
  have hlc : h.coeff d ≠ 0 := by rw [hd, coeff_natDegree, Ne, leadingCoeff_eq_zero]; exact h0
  have e := congrArg (fun p ↦ p.coeff d) hode
  have hk2 : (k : R[X]) ^ 2 = Polynomial.C ((k : R) ^ 2) := by simp
  simp only [hk2, sub_mul, one_mul, coeff_sub, coeff_C_mul, coeff_derivative] at e
  rw [coeff_eq_zero_of_natDegree_lt (by omega : h.natDegree < d + 1 + 1), zero_mul, zero_mul,
    zero_sub] at e
  -- The coefficient of `X ^ d` is `(d² - k²) h_d`, and `d² ≠ k²`.
  have hkd : (k : R) ^ 2 - (d : R) ^ 2 ≠ 0 := by
    rw [sub_ne_zero]
    intro he
    norm_cast at he
    rw [Nat.pow_left_injective (by norm_num) |>.eq_iff] at he
    omega
  rcases hdd : d with _ | _ | j
  · rw [hdd] at e hlc hkd
    simp only [mul_coeff_zero, coeff_X_pow, coeff_X_zero, zero_mul] at e
    rw [ite_eq_right (by norm_num)] at e
    push_cast at hkd
    exact hlc ((mul_eq_zero.mp (by linear_combination e)).resolve_left hkd)
  · rw [hdd] at e hlc hkd
    simp only [coeff_X_mul, coeff_X_pow_mul', coeff_derivative] at e
    rw [ite_eq_right (by norm_num)] at e
    push_cast at hkd e
    exact hlc ((mul_eq_zero.mp (by linear_combination e)).resolve_left hkd)
  · rw [hdd] at e hlc hkd
    simp only [coeff_X_mul, coeff_X_pow_mul', coeff_derivative] at e
    rw [ite_eq_left (by omega), show j + 1 + 1 - 2 = j by omega] at e
    push_cast at hkd e
    exact hlc ((mul_eq_zero.mp (by linear_combination e)).resolve_left hkd)

/-- The polynomial solutions of the Chebyshev differential equation `(1 - X²) h'' = X h' - k² h`
are multiples of `Tₖ`: `2^(k-1) h = h_k Tₖ`, where `h_k` is the coefficient of `Xᵏ` in `h`. -/
theorem C_mul_eq_C_coeff_mul_T_of_one_sub_X_sq_mul_derivative_derivative_eq {k : ℕ} {h : R[X]}
    (hode : (1 - X ^ 2) * derivative (derivative h) = X * derivative h - (k : R[X]) ^ 2 * h) :
    Polynomial.C (2 ^ (k - 1) : R) * h = Polynomial.C (h.coeff k) * T R k := by
  have hlead : (T R k).coeff k = 2 ^ (k - 1) := by
    have := coeff_natDegree (p := T R k)
    rw [natDegree_T, leadingCoeff_T] at this
    simpa using this
  -- The difference `2^(k-1) h - h_k Tₖ` solves the equation and has no term in `Xᵏ`.
  have hcoeff : (Polynomial.C (2 ^ (k - 1) : R) * h - Polynomial.C (h.coeff k) * T R k).coeff k =
      0 := by
    rw [coeff_sub, coeff_C_mul, coeff_C_mul, hlead, mul_comm, sub_self]
  rw [← sub_eq_zero]
  by_contra hne
  refine hne (eq_zero_of_one_sub_X_sq_mul_derivative_derivative_eq (k := k)
    (fun he ↦ hne (leadingCoeff_eq_zero.mp (by rw [leadingCoeff, he]; exact hcoeff))) ?_)
  have hT := one_sub_X_sq_mul_derivative_derivative_T_eq_poly_in_T (R := R) k
  simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply,
    Function.id_comp] at hT
  simp only [derivative_sub, derivative_C_mul]
  push_cast at hT
  linear_combination Polynomial.C (2 ^ (k - 1) : R) * hode - Polynomial.C (h.coeff k) * hT

/-- **Polynomial solutions of the differential Pell equation.** A polynomial `g` of degree
`k ≥ 1` with `(1 - X²) g'² = k² (1 - g²)` is `Tₖ` or `-Tₖ`. -/
theorem eq_T_or_eq_neg_T_of_one_sub_X_sq_mul_derivative_sq_eq {k : ℕ} (hk : 1 ≤ k) {g : R[X]}
    (hg : g.natDegree = k)
    (pell : (1 - X ^ 2) * derivative g ^ 2 = (k : R[X]) ^ 2 * (1 - g ^ 2)) :
    g = T R k ∨ g = -T R k := by
  set a := g.coeff k
  set b : R := 2 ^ (k - 1)
  -- Differentiating the Pell equation and cancelling `2 g'` gives the Chebyshev equation.
  have ode : (1 - X ^ 2) * derivative (derivative g) =
      X * derivative g - (k : R[X]) ^ 2 * g := by
    have hd := congrArg derivative pell
    simp only [derivative_mul, derivative_sub, derivative_one, derivative_X, derivative_pow,
      derivative_natCast, Nat.cast_ofNat, map_ofNat] at hd
    apply mul_left_cancel₀ (mul_ne_zero two_ne_zero (derivative_ne_zero.mpr (by omega)) :
      (2 : R[X]) * derivative g ≠ 0)
    push_cast at hd
    linear_combination hd
  have hgc : Polynomial.C b * g = Polynomial.C a * T R k :=
    C_mul_eq_C_coeff_mul_T_of_one_sub_X_sq_mul_derivative_derivative_eq ode
  -- The Pell equations of `g` and `Tₖ` give `a² = b²`.
  have pT := one_sub_X_sq_mul_derivative_T_sq (R := R) k
  push_cast at pT
  have hk0 : ((k : R) ^ 2) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr (by omega))
  have hab : Polynomial.C ((k : R) ^ 2 * (a ^ 2 - b ^ 2)) = 0 := by
    have hd := congrArg derivative hgc
    rw [derivative_C_mul, derivative_C_mul] at hd
    simp only [map_mul, map_pow, map_sub, map_natCast]
    linear_combination Polynomial.C b ^ 2 * pell - Polynomial.C a ^ 2 * pT - (1 - X ^ 2) *
      (Polynomial.C b * derivative g + Polynomial.C a * derivative (T R k)) * hd -
      (k : R[X]) ^ 2 * (Polynomial.C b * g + Polynomial.C a * T R k) * hgc
  rw [Polynomial.C_eq_zero, mul_eq_zero, or_iff_right hk0, sub_eq_zero,
    sq_eq_sq_iff_eq_or_eq_neg] at hab
  have hCb : (Polynomial.C b : R[X]) ≠ 0 := Polynomial.C_ne_zero.mpr (pow_ne_zero _ two_ne_zero)
  rcases hab with hab | hab
  · exact Or.inl (mul_left_cancel₀ hCb (by rw [hgc, hab]))
  · exact Or.inr (mul_left_cancel₀ hCb (by rw [hgc, hab, Polynomial.C_neg, neg_mul, mul_neg]))

end Domain

end Polynomial.Chebyshev
