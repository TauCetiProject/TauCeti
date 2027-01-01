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
`Determinant.rid_toFun_tmul_add_one` on each factor.
This is the two-letter, total-degree-two case of
[Chenevier, equations (1.4)–(1.5)](https://arxiv.org/abs/0809.0415).

`TauCeti.Determinant.charCoeff_two_smul_add_smul` expresses this as a formula
for `Determinant.charCoeff 2` on a weighted sum.
-/

public section

open TensorProduct Polynomial

/-- In the ordered product of `u + 1` and `v + 1`, the right factor `-(u * v) + 1`
cancels the mixed term when both `u` and `v` annihilate `u * v` on the left. -/
private theorem mul_add_one_mul_add_one_mul_neg_mul_add_one_of_mul_eq_zero
    {T : Type*} [Ring T] {u v : T} (hu : u * (u * v) = 0) (hv : v * (u * v) = 0) :
    (u + 1) * (v + 1) * (-(u * v) + 1) = 1 + u + v := by
  simp only [mul_add, add_mul, one_mul, mul_one, mul_neg, mul_assoc, hu, hv, mul_zero]
  abel

/-- For a scalar `p` with `p ^ 3 = 0`, the ordered elementary tensor factors
with scalar weights `a * p`, `b * p`, and `-(a * b * p ^ 2)` multiply to the
linear truncation of the two-summand expression. -/
private theorem tmul_add_one_mul_tmul_add_one_mul_tmul_add_one_of_cube_eq_zero
    {A : Type*} [CommSemiring A] {R : Type*} [Semiring R] [Algebra A R]
    {Q : Type*} [CommRing Q] [Algebra A Q] (a b : Q) (x y : R) {p : Q} (hp : p ^ 3 = 0) :
    ((a * p) ⊗ₜ[A] x + 1) * ((b * p) ⊗ₜ[A] y + 1) *
        ((-(a * b * p ^ 2)) ⊗ₜ[A] (x * y) + 1) =
      1 + (a * p) ⊗ₜ[A] x + (b * p) ⊗ₜ[A] y := by
  let u := (a * p) ⊗ₜ[A] x
  let v := (b * p) ⊗ₜ[A] y
  have huv : u * v = (a * b * p ^ 2) ⊗ₜ[A] (x * y) := by
    rw [Algebra.TensorProduct.tmul_mul_tmul, mul_mul_mul_comm, ← pow_two]
  have hkill (c : Q) (z : R) : ((c * p) ⊗ₜ[A] z) * (u * v) = 0 := by
    rw [huv, Algebra.TensorProduct.tmul_mul_tmul]
    have hc : c * p * (a * b * p ^ 2) = 0 := by rw [mul_mul_mul_comm, ← pow_succ', hp, mul_zero]
    rw [hc, zero_tmul]
  simpa only [huv, ← neg_tmul, u, v] using
    mul_add_one_mul_add_one_mul_neg_mul_add_one_of_mul_eq_zero (hkill a x) (hkill b y)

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
  let F : S[X] ⊗[A] R →* S[X] :=
    ((Algebra.TensorProduct.rid A A S[X]).toAlgHom : _ →* _).comp (D.toFunMonoidHom S[X])
  have hF (y : S[X] ⊗[A] R) : F y =
      Algebra.TensorProduct.rid A A S[X] (D.toLaw.toFun S[X] y) := by
    simp only [F, MonoidHom.comp_apply, coe_toFunMonoidHom, AlgHom.coe_toMonoidHom,
      AlgEquiv.toAlgHom_apply]
  have hcoeff : (F z).coeff k = (F ((factors.map fun (p, x) ↦ p ⊗ₜ[A] x + 1).prod)).coeff k := by
    have he := congrArg (D.toLaw.toFun (AdjoinRoot ((X : S[X]) ^ k.succ))) h
    simp only [← AlgHom.rTensor_toLinearMap_apply, ← PolynomialLaw.isCompat_apply] at he
    refine (AdjoinRoot.mk_X_pow_eq_mk_iff.mp ?_) k k.lt_succ_self
    simpa only [hF, ← AlgHom.apply_tensorProduct_rid,
      AlgHom.restrictScalars_apply, AdjoinRoot.coe_mkₐ]
      using congrArg (Algebra.TensorProduct.rid A A _) he
  rw [← hF z]
  refine hcoeff.trans (congrArg (fun p : S[X] ↦ p.coeff k) ?_)
  rw [map_list_prod, List.map_map]
  congr 1
  refine List.map_congr_left fun (p, x) _ ↦ ?_
  simp only [Function.comp_apply, hF,
    D.rid_toFun_tmul_add_one,
    IsScalarTower.algebraMap_apply A S S[X], Polynomial.algebraMap_apply,
    Algebra.algebraMap_self_apply]

/-- For a factor with parameter `C s * X ^ e` and `0 < e`, its characteristic-coefficient
polynomial has coefficient `Λᵢ(x) * s ^ i` at `k = e * i`, and zero otherwise. -/
theorem coeff_charCoeff_sum_C_mul_X_pow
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
  have hX : q X ^ 3 = 0 := (map_pow q X 3).symm.trans AdjoinRoot.mk_self
  have hfactor :
      Algebra.TensorProduct.rTensor R q (1 + (C s * X) ⊗ₜ[A] x + (C t * X) ⊗ₜ[A] y) =
      Algebra.TensorProduct.rTensor R q ((factors.map fun (p, z) ↦ p ⊗ₜ[A] z + 1).prod) := by
    have hlinear (a : S) : q (C a * X) = q (C a) * q X := _root_.map_mul q _ _
    have hmixed : q (C (-(s * t)) * X ^ 2) = -(q (C s) * q (C t) * q X ^ 2) := by
      simp only [_root_.map_mul, map_neg, map_pow, neg_mul]
    simp only [factors, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
      map_add, _root_.map_one, _root_.map_mul, ← AlgHom.rTensor_toLinearMap_apply,
      LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply, hlinear, hmixed]
    rw [← mul_assoc]
    exact (tmul_add_one_mul_tmul_add_one_mul_tmul_add_one_of_cube_eq_zero
      (A := A) (q (C s)) (q (C t)) x y hX).symm
  rw [D.coeff_rid_toFun_of_truncated_factorization factors hfactor]
  simp only [factors, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  have hlinear (a : S) (z : R) (n : ℕ) :=
    D.coeff_charCoeff_sum_C_mul_X_pow a z (e := 1) Nat.one_pos n
  simp only [pow_one] at hlinear
  norm_num only [Polynomial.mul_coeff_zero, coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ _ 2,
    Finset.sum_range_succ _ 1, Finset.sum_range_one]
  simp only [hlinear, D.coeff_charCoeff_sum_C_mul_X_pow _ _ (by decide : 0 < 2)]
  norm_num only [one_dvd, Nat.div_one, ite_true, ite_false, D.charCoeff_zero, D.trace_apply,
    _root_.map_one]
  ring

/-- The two-input quadratic Amitsur formula for `D.charCoeff 2` over a commutative
ring, with no restriction on the determinant degree. The mixed term is the product of
the traces minus the trace of the ordered product (Chenevier, equations (1.4)–(1.5)). -/
theorem charCoeff_two_smul_add_smul
    {A : Type*} [CommRing A] {R : Type*} [Semiring R] [Algebra A R]
    {d : ℕ} (D : Determinant A R d) (t u : A) (r s : R) :
    D.charCoeff 2 (t • r + u • s) =
      t ^ 2 * D.charCoeff 2 r + u ^ 2 * D.charCoeff 2 s +
        t * u * (D.trace r * D.trace s - D.trace (r * s)) := by
  have hinput :
      (X : A[X]) ⊗ₜ[A] (t • r + u • s) + 1 =
        1 + (C t * X) ⊗ₜ[A] r + (C u * X) ⊗ₜ[A] s := by
    simp only [C_eq_algebraMap, ← Algebra.smul_def, tmul_add, tmul_smul, smul_tmul]
    ac_rfl
  have hcoeff :
      (Algebra.TensorProduct.rid A A A[X]
        (D.toLaw.toFun A[X] (X ⊗ₜ[A] (t • r + u • s) + 1))).coeff 2 =
        D.charCoeff 2 (t • r + u • s) := by
    rw [D.rid_toFun_tmul_add_one]
    simpa only [← C_eq_algebraMap, C_1, pow_one, one_mul, one_dvd, ite_true, Nat.div_one,
      one_pow, mul_one, Algebra.algebraMap_self_apply] using
      D.coeff_charCoeff_sum_C_mul_X_pow (1 : A) (t • r + u • s) Nat.one_pos 2
  rw [← hcoeff, hinput, D.coeff_two_rid_toFun_one_add_tmul_add_tmul]
  simp only [Algebra.algebraMap_self_apply]
  ring

/-- The rank-two trace identity obtained by expanding the determinant of `x * (1 + y)`. -/
theorem trace_mul_trace_mul_of_dim_two
    {A : Type*} [CommRing A] {R : Type*} [Semiring R] [Algebra A R]
    (D : Determinant A R 2) (x y : R) :
    D.trace x * D.trace (x * y) = D.trace (x * (x * y)) + D x * D.trace y := by
  have hadd (x y : R) : D (x + y) = D x + D y + (D.trace x * D.trace y - D.trace (x * y)) := by
    simpa only [one_smul, one_pow, one_mul, D.charCoeff_dim] using
      D.charCoeff_two_smul_add_smul 1 1 x y
  have he : D (x + x * y) = D x * D (1 + y) := by
    rw [← D.map_mul, mul_add, mul_one]
  rw [hadd, hadd, D.map_mul, D.map_one, D.trace_one, one_mul] at he
  push_cast at he
  linear_combination he

/-- The rank-two trace identity for a unit and an arbitrary algebra element. -/
theorem trace_mul_trace_of_dim_two
    {A : Type*} [CommRing A] {R : Type*} [Semiring R] [Algebra A R]
    (D : Determinant A R 2) (g : Rˣ) (h : R) :
    D.trace g * D.trace h = D.trace (↑g * h) + D g * D.trace (↑g⁻¹ * h) := by
  simpa only [Units.mul_inv_cancel_left] using D.trace_mul_trace_mul_of_dim_two g (↑g⁻¹ * h)

end TauCeti.Determinant
