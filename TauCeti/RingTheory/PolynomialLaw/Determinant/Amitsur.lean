/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.PolynomialLaw.Determinant
public import TauCeti.RingTheory.Polynomial.Truncated.Basic
import TauCeti.RingTheory.TensorProduct.Maps

/-!
# The order-two Amitsur expansion

`TauCeti.Determinant.coeff_two_rid_toFun_one_add_tmul_add_tmul` gives the
order-two mixed characteristic coefficient for two summands after scalar extension.
It uses `TauCeti.Determinant.coeff_rid_toFun_of_truncated_factorization` to apply
the determinant to the three elementary factors modulo `X^3`, using
`Determinant.toFun_tmul_add_tmul_one` on each factor.
This is the two-letter, total-degree-two case of
[Chenevier, equations (1.4)–(1.5)](https://arxiv.org/abs/0809.0415).
-/

public section

open TensorProduct Polynomial

namespace TauCeti.Determinant

/-- If `z` reduces modulo `X^(k+1)` to the ordered product of the elementary factors
`p ⊗ₜ x + 1` from `factors`, then the `k`-th coefficient of `D(z)` is the corresponding
coefficient of the product of the characteristic-coefficient polynomials of those factors.
This is the determinant and coefficient-extraction step in Chenevier's Amitsur expansion. -/
theorem coeff_rid_toFun_of_truncated_factorization
    {A : Type*} [CommSemiring A] {R : Type*} [Semiring R] [Algebra A R]
    {S : Type*} [CommRing S] [Algebra A S] {d k : ℕ} (D : Determinant A R d)
    {z : S[X] ⊗[A] R} (factors : List (S[X] × R))
    (h : Algebra.TensorProduct.rTensor R
        ((AdjoinRoot.mkₐ ((X : S[X]) ^ k.succ)).restrictScalars A) z =
      Algebra.TensorProduct.rTensor R
        ((AdjoinRoot.mkₐ ((X : S[X]) ^ k.succ)).restrictScalars A)
        ((factors.map fun (p, x) ↦ p ⊗ₜ[A] x + 1).prod)) :
    (Algebra.TensorProduct.rid A A S[X] (D.toLaw.toFun S[X] z)).coeff k =
      ((factors.map fun (p, x) ↦ ∑ i ∈ Finset.range (d + 1),
        C (algebraMap A S (D.charCoeff i x)) * p ^ i).prod).coeff k := by
  let F : S[X] ⊗[A] R →* S[X] := {
    toFun y := Algebra.TensorProduct.rid A A S[X] (D.toLaw.toFun S[X] y)
    map_one' := by rw [D.isMultiplicative.toFun_one, _root_.map_one]
    map_mul' x y := by rw [D.isMultiplicative.toFun_mul, _root_.map_mul] }
  have hcoeff : (F z).coeff k = (F ((factors.map fun (p, x) ↦ p ⊗ₜ[A] x + 1).prod)).coeff k := by
    have he := congrArg (D.toLaw.toFun (AdjoinRoot ((X : S[X]) ^ k.succ))) h
    simp only [← AlgHom.rTensor_toLinearMap_apply, ← PolynomialLaw.isCompat_apply] at he
    refine (AdjoinRoot.mk_X_pow_eq_mk_iff.mp ?_) k k.lt_succ_self
    simpa only [F, MonoidHom.coe_mk, OneHom.coe_mk, ← AlgHom.apply_tensorProduct_rid,
      AlgHom.restrictScalars_apply, AdjoinRoot.coe_mkₐ]
      using congrArg (Algebra.TensorProduct.rid A A _) he
  refine hcoeff.trans (congrArg (fun p : S[X] ↦ p.coeff k) ?_)
  rw [map_list_prod, List.map_map]
  congr 1
  refine List.map_congr_left fun (p, x) _ ↦ ?_
  have hfactor :
      Algebra.TensorProduct.rid A A S[X] (D.toLaw.toFun S[X] (p ⊗ₜ[A] x + 1)) =
        ∑ i ∈ Finset.range (d + 1), C (algebraMap A S (D.charCoeff i x)) * p ^ i := by
    rw [Algebra.TensorProduct.one_def, D.toFun_tmul_add_tmul_one, map_sum]
    simp only [one_pow, mul_one, Algebra.TensorProduct.rid_tmul, Algebra.smul_def,
      IsScalarTower.algebraMap_apply A S S[X], Polynomial.algebraMap_apply,
      Algebra.algebraMap_self_apply, mul_comm]
  exact hfactor

/-- For a factor with parameter `C s * X ^ e`, only multiples of `e` occur
in its characteristic-coefficient polynomial. -/
private theorem coeff_charCoeff_sum_C_mul_X_pow
    {A : Type*} [CommSemiring A] {R : Type*} [Semiring R] [Algebra A R]
    {S : Type*} [CommSemiring S] [Algebra A S] {d : ℕ} (D : Determinant A R d)
    (s : S) (x : R) {e : ℕ} (he : 0 < e) (k : ℕ) :
    (∑ i ∈ Finset.range (d + 1), C (algebraMap A S (D.charCoeff i x)) *
        (C s * X ^ e) ^ i).coeff k =
      if e ∣ k then algebraMap A S (D.charCoeff (k / e) x) * s ^ (k / e) else 0 := by
  simp only [finsetSum_coeff, mul_pow, ← C_pow, ← pow_mul, ← mul_assoc, ← C_mul,
    coeff_C_mul_X_pow]
  by_cases hk : e ∣ k
  · have hmul := Nat.mul_div_cancel' hk
    have hindex (i : ℕ) : k = e * i ↔ i = k / e := by
      conv_lhs => rw [← hmul]
      rw [Nat.mul_right_inj he.ne', eq_comm]
    simp only [hindex, ite_eq_left hk]
    by_cases hd : k / e ≤ d
    · rw [Finset.sum_eq_single_of_mem (k / e) (Finset.mem_range_succ_iff.mpr hd)]
      · rw [ite_eq_left rfl]
      · intro i _ hi
        rw [ite_eq_right hi]
    · simp [Finset.sum_ite_eq', hd, D.charCoeff_eq_zero (Nat.lt_of_not_ge hd)]
  · rw [ite_eq_right hk]
    exact Finset.sum_eq_zero fun i _ ↦ ite_eq_right fun h ↦ hk ⟨i, h⟩

/-- The order-two mixed Amitsur identity for two summands, with weights in any
commutative coefficient ring `S`. The two letters contribute the unmixed terms and
the trace product, and the primitive word of length two contributes the negative trace. -/
theorem coeff_two_rid_toFun_one_add_tmul_add_tmul
    {A : Type*} [CommSemiring A] {R : Type*} [Semiring R] [Algebra A R]
    {S : Type*} [CommRing S] [Algebra A S] {d : ℕ} (D : Determinant A R d)
    (s t : S) (x y : R) :
    (Algebra.TensorProduct.rid A A S[X] (D.toLaw.toFun S[X]
      (1 + (C s * X) ⊗ₜ[A] x + (C t * X) ⊗ₜ[A] y))).coeff 2 =
      algebraMap A S (D.charCoeff 2 x) * s ^ 2 +
      algebraMap A S (D.trace x) * algebraMap A S (D.trace y) * (s * t) +
      algebraMap A S (D.charCoeff 2 y) * t ^ 2 -
      algebraMap A S (D.trace (x * y)) * (s * t) := by
  let q := ((AdjoinRoot.mkₐ ((X : S[X]) ^ (2 : ℕ).succ)).restrictScalars A)
  let factors : List (S[X] × R) :=
    [(C s * X, x), (C t * X, y), (C (-(s * t)) * X ^ 2, x * y)]
  have hX : q X ^ 3 = 0 := by
    rw [← map_pow]
    exact AdjoinRoot.mk_self
  have hfactor :
      Algebra.TensorProduct.rTensor R q (1 + (C s * X) ⊗ₜ[A] x + (C t * X) ⊗ₜ[A] y) =
      Algebra.TensorProduct.rTensor R q ((factors.map fun (p, z) ↦ p ⊗ₜ[A] z + 1).prod) := by
    simp only [factors, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
      Algebra.TensorProduct.rTensor]
    simp only [map_add, _root_.map_one, _root_.map_mul, Algebra.TensorProduct.map_tmul,
      AlgHom.id_apply, map_pow, map_neg, neg_mul]
    simp only [mul_add, add_mul, one_mul, mul_one, Algebra.TensorProduct.tmul_mul_tmul,
      mul_neg]
    have hv (a : AdjoinRoot ((X : S[X]) ^ (2 : ℕ).succ)) : a * q X ^ 3 = 0 := by
      rw [hX, mul_zero]
    have h₁ : q (C t) * q X * (q (C s) * q (C t) * q X ^ 2) = 0 := by
      convert hv (q (C s) * q (C t) ^ 2) using 1
      ring
    have h₂ : q (C s) * q X * (q (C s) * q (C t) * q X ^ 2) = 0 := by
      convert hv (q (C s) ^ 2 * q (C t)) using 1
      ring
    have h₃ : q (C s) * q X * (q (C t) * q X) = q (C s) * q (C t) * q X ^ 2 := by
      ring
    simp only [h₁, h₂, h₃, neg_zero, mul_zero, zero_tmul, add_zero, neg_tmul]
    abel
  rw [D.coeff_rid_toFun_of_truncated_factorization factors hfactor]
  simp only [factors, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  have hlinear (a : S) (z : R) (n : ℕ) :=
    D.coeff_charCoeff_sum_C_mul_X_pow a z (e := 1) Nat.one_pos n
  simp only [pow_one] at hlinear
  have hzero (p q : S[X]) : (p * q).coeff 0 = p.coeff 0 * q.coeff 0 := by
    rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp
  have hone (p q : S[X]) : (p * q).coeff 1 = p.coeff 0 * q.coeff 1 + p.coeff 1 * q.coeff 0 := by
    rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    norm_num [Finset.sum_range_succ]
  have htwo (p q : S[X]) : (p * q).coeff 2 = p.coeff 0 * q.coeff 2 + p.coeff 1 * q.coeff 1 +
      p.coeff 2 * q.coeff 0 := by
    rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    norm_num [Finset.sum_range_succ]
  simp only [htwo, hone, hzero]
  simp only [hlinear, D.coeff_charCoeff_sum_C_mul_X_pow _ _ (by decide : 0 < 2)]
  norm_num [D.charCoeff_zero, D.trace_apply]
  ring

end TauCeti.Determinant
