/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.CharP.Defs
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.Polynomial.Dickson
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Polynomial.FieldDivision
import TauCeti.Algebra.Polynomial.Expand
import TauCeti.Algebra.Polynomial.Laurent.Injective
import TauCeti.Algebra.Polynomial.Laurent.Symmetric
import TauCeti.Algebra.Polynomial.Laurent.Units
import TauCeti.RingTheory.Polynomial.Dickson

/-!
# Dickson polynomials of odd degree in characteristic two

This file gives a condition on the values of the derivative of a polynomial `S` at the roots of `S`
under which, in characteristic `2`, the product `X * S ^ 2` is a Dickson polynomial of odd degree up
to scaling.

Every polynomial over a perfect field of characteristic `2` has the form `S = X * A ^ 2 + B ^ 2`,
with derivative `A ^ 2`. The condition becomes the equation `X * A ^ 2 + X * A * B + B ^ 2 = 1`, up
to scaling. Put `X = T + T⁻¹`. The left side of the equation factors as
`(B + A * (1 + T)) * (B + A * (1 + T⁻¹))`, so both factors are units of the ring of Laurent
polynomials, that is, monomials. This determines `X * S ^ 2` as `T ^ m + T ^ (-m)` with `m` odd,
which is the Dickson polynomial of degree `|m|` at `T + T⁻¹`.

## Main statements

* `Polynomial.X_mul_sq_eq_dickson`: if `X * A ^ 2 + X * A * B + B ^ 2 = 1` in characteristic `2` and
  `S = X * A ^ 2 + B ^ 2`, then `X * S ^ 2 = dickson 1 1 (2 * S.natDegree + 1)`.
* `Polynomial.exists_X_mul_sq_eq_dickson`: over an algebraically closed field of characteristic `2`,
  if `S` has a simple root, `S(0) ≠ 0` and `t ^ 3 * S'(t) ^ 2 = c` at every root `t` of `S`, then
  `X * S ^ 2` is `c` times `dickson 1 1 (2 * S.natDegree + 1)` at `γ⁻¹ * X` for some `γ ≠ 0`.

## References

* A. Schinzel, *Polynomials with Special Regard to Reducibility*, Cambridge University Press, 2000,
  §1.4, Lemma 18, p. 44. The proof given here, with Laurent polynomials, is different.
-/

public section

open LaurentPolynomial (T)

namespace Polynomial

section CommRing

variable {R : Type*} [CommRing R] [NoZeroDivisors R] [CharP R 2] {A B : R[X]}

/-- At `T + T⁻¹`, the polynomial `X * (X * A ^ 2 + B ^ 2) ^ 2` is `T ^ m + T ^ (-m)` for an odd
integer `m`, if `X * A ^ 2 + X * A * B + B ^ 2 = 1`. -/
private theorem exists_eval₂_X_mul_sq_eq (h : X * A ^ 2 + X * A * B + B ^ 2 = 1) :
    ∃ k : ℤ, eval₂ LaurentPolynomial.C (T 1 + T (-1)) (X * (X * A ^ 2 + B ^ 2) ^ 2) =
      T (4 * k - 1) + T (-(4 * k - 1)) := by
  have h2 : (2 : LaurentPolynomial R) = 0 := by
    rw [← map_ofNat LaurentPolynomial.C 2, CharTwo.two_eq_zero, map_zero]
  have hT : (T 1 * T (-1) : LaurentPolynomial R) = 1 := by
    rw [← LaurentPolynomial.T_add, add_neg_cancel, LaurentPolynomial.T_zero]
  set a := eval₂ LaurentPolynomial.C (T 1 + T (-1)) A with ha
  set b := eval₂ LaurentPolynomial.C (T 1 + T (-1)) B with hb
  have hab : (T 1 + T (-1)) * a ^ 2 + (T 1 + T (-1)) * a * b + b ^ 2 = 1 := by
    simpa only [eval₂_add, eval₂_mul, eval₂_pow, eval₂_X, eval₂_one] using
      congrArg (eval₂ LaurentPolynomial.C (T 1 + T (-1) : LaurentPolynomial R)) h
  -- The equation is a factorization of `1`, with factors exchanged by `T ↦ T⁻¹`.
  have huv : (b + a * (1 + T 1)) * (b + a * (1 + T (-1))) = 1 := by
    linear_combination hab + a ^ 2 * hT + (a ^ 2 + a * b) * h2
  obtain ⟨r, -, k, hk⟩ := LaurentPolynomial.isUnit_iff.1 (.of_mul_eq_one _ huv)
  have hinv : b + a * (1 + T (-1)) = LaurentPolynomial.C r * T (-k) := by
    have hsymm (f : R[X]) : LaurentPolynomial.invert
        (eval₂ LaurentPolynomial.C (T 1 + T (-1) : LaurentPolynomial R) f) =
        eval₂ LaurentPolynomial.C (T 1 + T (-1)) f :=
      (LaurentPolynomial.invert_eq_self_iff_exists_eval₂ _).2 ⟨f, rfl⟩
    simpa [ha, hb, hsymm] using (congrArg LaurentPolynomial.invert hk).symm
  have hTk : (T k * T (-k) : LaurentPolynomial R) = 1 := by
    rw [← LaurentPolynomial.T_add, add_neg_cancel, LaurentPolynomial.T_zero]
  have hr : LaurentPolynomial.C r ^ 2 = 1 := by
    rw [← hk, hinv] at huv
    linear_combination huv - LaurentPolynomial.C r ^ 2 * hTk
  refine ⟨k, ?_⟩
  have h₁ : (T (4 * k - 1) : LaurentPolynomial R) = T k ^ 4 * T (-1) := by
    rw [LaurentPolynomial.T_pow, ← LaurentPolynomial.T_add]; rfl
  have h₂ : (T (-(4 * k - 1)) : LaurentPolynomial R) = T (-k) ^ 4 * T 1 := by
    rw [LaurentPolynomial.T_pow, ← LaurentPolynomial.T_add]; congr 1; push_cast; ring
  have hfrob (x y : LaurentPolynomial R) : (x + y) ^ 4 = x ^ 4 + y ^ 4 := by
    linear_combination (2 * x ^ 3 * y + 3 * x ^ 2 * y ^ 2 + 2 * x * y ^ 3) * h2
  have hpow {x y : LaurentPolynomial R}
      (hxy : b + a * (1 + x) = LaurentPolynomial.C r * y) :
      y ^ 4 = b ^ 4 + a ^ 4 * (1 + x ^ 4) := by
    rw [← one_pow 4, ← hfrob 1 x, ← mul_pow, ← hfrob, hxy]
    linear_combination -(LaurentPolynomial.C r ^ 2 + 1) * y ^ 4 * hr
  simp only [eval₂_add, eval₂_mul, eval₂_pow, eval₂_X, ← ha, ← hb]
  rw [h₁, h₂, hpow hk.symm, hpow hinv]
  linear_combination a ^ 4 * (3 * (T 1 + T (-1)) - T 1 ^ 3 - T (-1) ^ 3) * hT +
    ((T 1 + T (-1)) ^ 2 * a ^ 2 * b ^ 2 + a ^ 4 * (T 1 + T (-1))) * h2

/-- In characteristic `2`, if `X * A ^ 2 + X * A * B + B ^ 2 = 1` and `S = X * A ^ 2 + B ^ 2`, then
`X * S ^ 2` is the Dickson polynomial of degree `2 * S.natDegree + 1` with parameter `1`. -/
theorem X_mul_sq_eq_dickson (h : X * A ^ 2 + X * A * B + B ^ 2 = 1) :
    X * (X * A ^ 2 + B ^ 2) ^ 2 = dickson 1 (1 : R) (2 * (X * A ^ 2 + B ^ 2).natDegree + 1) := by
  have : Nontrivial R := CharP.nontrivial_of_char_ne_one (v := 2) (by decide)
  have : IsDomain R := NoZeroDivisors.to_isDomain R
  obtain ⟨k, hk⟩ := exists_eval₂_X_mul_sq_eq h
  set S := X * A ^ 2 + B ^ 2
  obtain ⟨m, hm0, hm⟩ : ∃ m : ℕ, m ≠ 0 ∧ X * S ^ 2 = dickson 1 (1 : R) m := by
    refine ⟨(4 * k - 1).natAbs, by omega, ?_⟩
    rw [dickson_one_one_eq_chebyshev_C, Chebyshev.C_natAbs]
    have hinj := LaurentPolynomial.eval₂_C_T_add_C_mul_T_neg_add_C_injective (1 : R) 0
    simp only [map_one, one_mul, map_zero, add_zero] at hinj
    exact hinj (hk.trans (Chebyshev.eval₂_C_add_T_neg _).symm)
  have hdeg : (dickson 1 (1 : R) m).natDegree = m :=
    natDegree_eq_of_le_of_coeff_ne_zero (natDegree_dickson_le 1 1 m)
      (by simp [coeff_dickson_self 1 (1 : R) hm0])
  have hS : S ≠ 0 := by
    rintro hS
    rw [← hm, hS] at hdeg
    exact hm0 (by simpa using hdeg.symm)
  rw [← hm, natDegree_X_mul (pow_ne_zero 2 hS), natDegree_pow] at hdeg
  rw [hm, hdeg]

end CommRing

section IsAlgClosed

/-- The degrees of `X * A ^ 2` and `B ^ 2` have different parity, so there is no cancellation in
their sum, and its degree is at least that of `X * A * B`. -/
private theorem natDegree_X_mul_mul_le {R : Type*} [Semiring R] [NoZeroDivisors R] (A B : R[X]) :
    (X * A * B).natDegree ≤ (X * A ^ 2 + B ^ 2).natDegree := by
  nontriviality R
  rcases eq_or_ne A 0 with rfl | hA
  · simp
  have h₁ : (X * A ^ 2).natDegree = 2 * A.natDegree + 1 := by
    rw [natDegree_X_mul (pow_ne_zero 2 hA), natDegree_pow]
  have h₂ : (B ^ 2).natDegree = 2 * B.natDegree := natDegree_pow _ _
  have h₃ : (X * A * B).natDegree ≤ A.natDegree + 1 + B.natDegree :=
    natDegree_mul_le.trans (by rw [natDegree_X_mul hA])
  rcases lt_or_gt_of_ne (by omega : 2 * A.natDegree + 1 ≠ 2 * B.natDegree) with h | h
  · rw [natDegree_add_eq_right_of_natDegree_lt (by omega)]
    omega
  · rw [natDegree_add_eq_left_of_natDegree_lt (by omega)]
    omega

variable {F : Type*} [Field F] [IsAlgClosed F] [CharP F 2] {S : F[X]} {c : F}

/-- The condition at the roots of `S` gives a multiple of the equation of `X_mul_sq_eq_dickson`. -/
private theorem exists_X_mul_mul_add_C_eq {s : F} (hs : s ≠ 0)
    (h0 : S ≠ 0) (hroot : ∀ t, S.IsRoot t → t ^ 3 * (derivative S).eval t ^ 2 = s ^ 2) :
    ∃ A B : F[X], ∃ e : F, e ≠ 0 ∧ S = X * A ^ 2 + B ^ 2 ∧ X * A * B + C s = C e * S := by
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hsq (f : F[X]) (hf : derivative f = 0) : ∃ g, g ^ 2 = f :=
    exists_pow_eq_of_derivative_eq_zero 2 hf fun n ↦ IsAlgClosed.exists_pow_nat_eq _ two_pos
  have hd2 : derivative (derivative S) = 0 := by
    have h := congrFun (factorial_smul_hasseDeriv (R := F) 2) S
    simpa [CharTwo.two_eq_zero, two_smul, CharTwo.add_self_eq_zero] using h.symm
  obtain ⟨A, hA⟩ := hsq _ hd2
  obtain ⟨B, hB⟩ := hsq (S + X * derivative S) (by simp [hd2, CharTwo.add_self_eq_zero])
  have hS : S = X * A ^ 2 + B ^ 2 := by
    rw [hA, hB, add_comm S, ← add_assoc, CharTwo.add_self_eq_zero, zero_add]
  have hG0 : X * A * B + C s ≠ 0 := fun h ↦ hs (by simpa using congrArg (eval 0) h)
  -- The roots of `S` are simple, and they are roots of `X * A * B + C s`.
  have hdvd : S ∣ X * A * B + C s := by
    refine (IsAlgClosed.splits S).dvd_of_roots_le_roots h0 ?_
    refine (Multiset.le_iff_subset (Multiset.nodup_iff_count_le_one.2 fun t ↦ ?_)).2 fun t ht ↦ ?_
    · rw [count_roots]
      by_contra! h
      obtain ⟨ht, ht'⟩ := (one_lt_rootMultiplicity_iff_isRoot h0).1 h
      have := hroot t ht
      rw [ht'.eq_zero] at this
      exact hs (by simpa using this.symm)
    · have ht := (mem_roots h0).1 ht
      refine (mem_roots hG0).2 ?_
      have h₁ := hroot t ht
      have h₂ : t * A.eval t ^ 2 + B.eval t ^ 2 = 0 := by simpa [hS] using ht.eq_zero
      rw [← hA, eval_pow] at h₁
      have h2 : (2 : F) = 0 := CharTwo.two_eq_zero
      have h₃ : (t * A.eval t * B.eval t + s) ^ 2 = 0 := by
        linear_combination t ^ 2 * A.eval t ^ 2 * h₂ - h₁ +
          t * A.eval t * B.eval t * s * h2
      simpa [IsRoot] using h₃
  obtain ⟨Q, hQ⟩ := hdvd
  have hQ0 : Q ≠ 0 := by rintro rfl; exact hG0 (by simpa using hQ)
  have hdeg : Q.natDegree = 0 := by
    have h₁ := natDegree_X_mul_mul_le A B
    rw [← hS, ← natDegree_add_C (a := s), hQ, natDegree_mul h0 hQ0] at h₁
    omega
  obtain ⟨e, rfl⟩ := natDegree_eq_zero.1 hdeg
  exact ⟨A, B, e, by simpa using hQ0, hS, by rw [hQ, mul_comm]⟩

/-- **Odd Dickson polynomials in characteristic `2`.** Over an algebraically closed field of
characteristic `2`, let `S` have a simple root, let `S(0) ≠ 0`, and let `t ^ 3 * S'(t) ^ 2 = c` at
every root `t` of `S`. Then `X * S ^ 2` is `c` times the Dickson polynomial of degree
`2 * S.natDegree + 1` with parameter `1`, evaluated at `γ⁻¹ * X` for some `γ ≠ 0`. -/
theorem exists_X_mul_sq_eq_dickson
    (hsimple : ∃ t, S.IsRoot t ∧ ¬ (derivative S).IsRoot t) (h0 : S.eval 0 ≠ 0)
    (hroot : ∀ t, S.IsRoot t → t ^ 3 * (derivative S).eval t ^ 2 = c) :
    ∃ γ : F, γ ≠ 0 ∧
      X * S ^ 2 = C c * (dickson 1 (1 : F) (2 * S.natDegree + 1)).comp (C γ⁻¹ * X) := by
  have hS0 : S ≠ 0 := by rintro rfl; simp at h0
  obtain ⟨s, rfl⟩ := IsAlgClosed.exists_pow_nat_eq c two_pos
  have hs : s ≠ 0 := by
    obtain ⟨t, ht, ht'⟩ := hsimple
    have ht0 : t ≠ 0 := by rintro rfl; exact h0 ht
    rintro rfl
    exact mul_ne_zero (pow_ne_zero 3 ht0) (pow_ne_zero 2 ht') (by simpa using hroot t ht)
  obtain ⟨A, B, e, he, hS, hAB⟩ := exists_X_mul_mul_add_C_eq hs hS0 hroot
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (s / e) two_pos
  have hr0 : r ≠ 0 := by rintro rfl; exact div_ne_zero hs he (by simpa using hr.symm)
  -- Rescale `X` by `e ^ 2`, so that the equation becomes the one of `X_mul_sq_eq_dickson`.
  set L : F[X] := C (e ^ 2) * X with hL
  have hcomp : X * (C (e / r) * A.comp L) ^ 2 + (C r⁻¹ * B.comp L) ^ 2 =
      C (r⁻¹ ^ 2) * S.comp L := by
    rw [hS]
    simp only [add_comp, mul_comp, pow_comp, X_comp, hL, div_eq_mul_inv, C_mul, C_pow]
    ring
  have hone : X * (C (e / r) * A.comp L) ^ 2 +
      X * (C (e / r) * A.comp L) * (C r⁻¹ * B.comp L) + (C r⁻¹ * B.comp L) ^ 2 = 1 := by
    have h := congrArg (fun f ↦ C (r⁻¹ ^ 2 * e⁻¹) * f.comp L) hAB
    have h₁ : C (r⁻¹ ^ 2 * e⁻¹) * C s = (1 : F[X]) := by
      rw [← C_mul, ← C_1]; congr 1; rw [inv_pow, hr]; field_simp
    have h₂ : C (r⁻¹ ^ 2 * e⁻¹) * C e = C (r⁻¹ ^ 2) := by
      rw [← C_mul]; congr 1; field_simp
    have h₃ : C (r⁻¹ ^ 2 * e⁻¹) * C (e ^ 2) = C (e / r) * C r⁻¹ := by
      rw [← C_mul, ← C_mul]; congr 1; field_simp
    simp only [add_comp, mul_comp, X_comp, C_comp] at h
    have h₄ : (2 : F[X]) = 0 := CharTwo.two_eq_zero
    linear_combination hcomp - h - S.comp L * h₂ + h₁ + X * A.comp L * B.comp L * h₃ +
      X * (C (e / r) * A.comp L) * (C r⁻¹ * B.comp L) * h₄
  have hD := X_mul_sq_eq_dickson hone
  have hdeg : (C (r⁻¹ ^ 2) * S.comp L).natDegree = S.natDegree := by
    rw [natDegree_C_mul (by simpa using hr0), natDegree_comp, hL, natDegree_C_mul_X _ (by simpa),
      mul_one]
  rw [hcomp, hdeg] at hD
  refine ⟨e ^ 2, pow_ne_zero 2 he, ?_⟩
  have hLcomp : L.comp (C (e ^ 2)⁻¹ * X) = X := by
    rw [hL, mul_comp, C_comp, X_comp, ← mul_assoc, ← C_mul, mul_inv_cancel₀ (pow_ne_zero 2 he),
      C_1, one_mul]
  rw [← hD]
  simp only [mul_comp, pow_comp, X_comp, C_comp, comp_assoc, hLcomp, comp_X]
  have hscal : C (s ^ 2) * C (e ^ 2)⁻¹ * C (r⁻¹ ^ 2) ^ 2 = (1 : F[X]) := by
    rw [← C_pow, ← C_mul, ← C_mul, ← C_1]; congr 1; rw [inv_pow, hr]; field_simp
  linear_combination -(X * S ^ 2) * hscal

end IsAlgClosed

end Polynomial
