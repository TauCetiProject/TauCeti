/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Data.Int.Interval
import TauCeti.Data.Nat.Choose.Cast
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.LinearCombination
public import TauCeti.Algebra.Ring.QPochhammer.Basic
import TauCeti.Algebra.BigOperators.Finset.Range
import TauCeti.Data.Int.MulPred

/-!
# Gaussian polynomials and Gaussian binomial coefficients

The Gaussian polynomial `[n k] ∈ ℕ[t]` is defined by the successor recursion
`[n+1 k+1] = [n k] + t^(k+1) [n k+1]`, with `[n 0] = 1` and `[0 k+1] = 0`, and the Gaussian
binomial coefficient `[n k]_t` is its evaluation at an element `t` of a semiring. Defining the
coefficient by evaluating a polynomial with natural coefficients keeps every identity
denominator-free: it holds over every commutative (semi)ring, in particular at roots of unity, in
positive characteristic, and at the integer `q` counting the elements of a finite field.

The polynomial identities are proved without division. Over a commutative ring the coefficient
satisfies `[n k]_t (t;t)_k = ∏_{i<k} (1 - t^(n-i))`, where `(t;t)_k = ∏_{i<k} (1 - t^(i+1))` is
the q-Pochhammer product `TauCeti.qPochhammer t t k`, and for `k ≤ n` the factorial form
`[n k]_t (t;t)_k (t;t)_(n-k) = (t;t)_n`. Over a field these give the classical quotient formula
`[n k]_t = ∏_{i=1}^{k} (1 - t^(n-k+i)) / (1 - t^i)` for `k ≤ n`, whenever its denominators are
nonzero. The factorial form, applied in the domain `ℤ[t]`, gives the symmetry
`[n n-k] = [n k]`. Over every commutative semiring the factorial form also holds with the
q-factorials `[m]_t! = ∏_{d=1}^{m} (1 + t + ⋯ + t^(d-1))` of `TauCeti.qFactorial`:
`[n k]_t [k]_t! [n-k]_t! = [n]_t!` for `k ≤ n`.

The Gaussian coefficient is the non-symmetric normalization of `TauCeti.quantumBinomial`; the
comparison is in `TauCeti.QuantumGroups.QuantumInteger.Gaussian`.

## Main definitions

* `TauCeti.gaussianPoly n k`: the Gaussian polynomial `[n k] ∈ ℕ[t]`.
* `TauCeti.gaussianBinomial t n k`: the Gaussian binomial coefficient `[n k]_t`, the value of
  `gaussianPoly n k` at `t`.
* `TauCeti.gaussianBinomialInt t n k`: the Gaussian binomial coefficient with an integer lower
  index `k`, equal to `[n k]_t` for `k ≥ 0` and to `0` for `k < 0`.

## Main results

* `TauCeti.gaussianBinomial_succ_succ`, `TauCeti.gaussianBinomial_succ_succ'`: the successor
  recursion and its mirror image.
* `TauCeti.gaussianBinomial_eq_zero_of_lt`, `TauCeti.gaussianBinomial_self`: `[n k]_t = 0` for
  `n < k`, and `[n n]_t = 1`.
* `TauCeti.gaussianBinomial_one`: `[n k]_1 = n.choose k`.
* `TauCeti.gaussianBinomial_symm`, `TauCeti.gaussianBinomial_symm_add`: `[n n-k]_t = [n k]_t` for
  `k ≤ n`, and `[a+b a]_t = [a+b b]_t`.
* `TauCeti.pow_mul_gaussianBinomial_inv`: reciprocity, `t^(m k) [m+k k]_(t⁻¹) = [m+k k]_t` for a
  unit `t`.
* `TauCeti.gaussianBinomial_one_sq`: `[n+1 1]_t² = t^n [n+1 1]_t + (t + 1) [n+1 2]_t`.
* `TauCeti.gaussianBinomial_mul_qPochhammer` and
  `TauCeti.gaussianBinomial_mul_qPochhammer_mul_qPochhammer`: the denominator-free product
  formulas.
* `TauCeti.gaussianBinomial_add_sub_one_mul_qPochhammer`:
  `[m + k - 1 m]_t (t;t)_m = (t^k;t)_m`, the coefficients of a q-binomial series.
* `TauCeti.gaussianBinomial_mul_qFactorial_mul_qFactorial`: the factorial form
  `[n k]_t [k]_t! [n-k]_t! = [n]_t!` over every commutative semiring.
* `TauCeti.gaussianBinomial_add_mul_gaussianBinomial_add`,
  `TauCeti.gaussianBinomial_add_mul_gaussianBinomial_comm`: the identity
  `[a+b+c a+b]_t [a+b a]_t = [a+b+c a]_t [b+c b]_t`, the q-analogue of `Nat.choose_mul`, and the
  exchange law `[a+b+c a]_t [b+c b]_t = [a+b+c b]_t [a+c a]_t`, over every semiring.
* `TauCeti.gaussianBinomial_eq_prod_div`, `TauCeti.gaussianBinomial_eq_qPochhammer_div`: the
  quotient formulas over a field, the second one by the products `(t;t)_n`, `(t;t)_k` and
  `(t;t)_(n-k)`.
* `TauCeti.inv_pow_choose_two_mul_gaussianBinomial_inv_eq_prod`: the weighted
  inverse-parameter formula.
* `TauCeti.prod_one_add_pow_mul_eq_sum_gaussianBinomial`: **Cauchy's `q`-binomial theorem**
  `∏_{i<n} (1 + t^i z) = ∑_{k ≤ n} t^(k(k-1)/2) [n k]_t z^k` over every commutative semiring.
* `TauCeti.prod_add_pow_eq_sum_gaussianBinomial`: the reversed form
  `∏_{i<n} (z + t^i) = ∑_{k ≤ n} t^((n-k)(n-k-1)/2) [n k]_t z^k`.
* `TauCeti.prod_one_add_mul_pow_eq_sum_bilateral_gaussianBinomial`: the bilateral form of Cauchy's
  q-binomial theorem with a unit parameter.
* `TauCeti.gaussianBinomial_add_succ_eq_sum`: the column recursion
  `[e+j+1 j+1]_t = ∑_{i ≤ e} t^i [i+j j]_t`.
* `TauCeti.gaussianBinomialInt_succ`, `TauCeti.gaussianBinomialInt_succ'`: the two successor
  recursions for an integer lower index, `[n+1 k]_t = [n k-1]_t + t^k [n k]_t` and
  `[n+1 k]_t = t^(n+1-k) [n k-1]_t + [n k]_t`.
* `TauCeti.gaussianBinomial_add_le_pow`, `TauCeti.gaussianBinomial_add_le_succ_pow_mul_pow`: the
  bounds `[e+j j]_q ≤ q^(e(j+1))` for `q ≥ 2` and `[e+j j]_q ≤ (e+1)^j q^(ej)` for `q ≥ 1`, at a
  natural number `q`.

## References

* R. P. Stanley, *Enumerative Combinatorics, Volume 1*, 2nd ed., Section 1.7 (Gaussian
  coefficients, their recursion and polynomiality) and Section 1.8 (the `q`-binomial theorem).
* G. Gasper and M. Rahman, *Basic Hypergeometric Series*, 2nd ed., Section 1.3.
-/

public section

open Finset Polynomial

namespace TauCeti

/-- The **Gaussian polynomial** `[n k] ∈ ℕ[t]`, defined by `[n 0] = 1`, `[0 k+1] = 0` and the
successor recursion `[n+1 k+1] = [n k] + t^(k+1) [n k+1]`. -/
noncomputable def gaussianPoly : ℕ → ℕ → ℕ[X]
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => gaussianPoly n k + X ^ (k + 1) * gaussianPoly n (k + 1)

/-- `[n 0] = 1`. -/
@[simp]
theorem gaussianPoly_zero_right (n : ℕ) : gaussianPoly n 0 = 1 := by
  cases n <;> rfl

/-- `[0 k+1] = 0`. -/
theorem gaussianPoly_zero_succ (k : ℕ) : gaussianPoly 0 (k + 1) = 0 := (rfl)

/-- The successor recursion `[n+1 k+1] = [n k] + t^(k+1) [n k+1]`. -/
theorem gaussianPoly_succ_succ (n k : ℕ) :
    gaussianPoly (n + 1) (k + 1) = gaussianPoly n k + X ^ (k + 1) * gaussianPoly n (k + 1) :=
  (rfl)

section Semiring

variable {R S : Type*} [Semiring R] [Semiring S]

/-- The **Gaussian binomial coefficient** `[n k]_t`: the Gaussian polynomial `[n k]` evaluated at
an element `t` of a semiring. -/
noncomputable def gaussianBinomial (t : R) (n k : ℕ) : R :=
  aeval t (gaussianPoly n k)

/-- `[n k]_t` is the value of the Gaussian polynomial `[n k]` at `t`. -/
theorem gaussianBinomial_def (t : R) (n k : ℕ) :
    gaussianBinomial t n k = aeval t (gaussianPoly n k) :=
  (rfl)

/-- Evaluating the Gaussian polynomial at the variable returns it. -/
@[simp]
theorem gaussianBinomial_X (n k : ℕ) : gaussianBinomial (X : ℕ[X]) n k = gaussianPoly n k :=
  aeval_X_left_apply _

/-- `[n 0]_t = 1`. -/
@[simp]
theorem gaussianBinomial_zero_right (t : R) (n : ℕ) : gaussianBinomial t n 0 = 1 := by
  simp [gaussianBinomial_def]

/-- `[0 k+1]_t = 0`. -/
theorem gaussianBinomial_zero_succ (t : R) (k : ℕ) : gaussianBinomial t 0 (k + 1) = 0 := by
  simp [gaussianBinomial_def, gaussianPoly_zero_succ]

/-- The successor recursion `[n+1 k+1]_t = [n k]_t + t^(k+1) [n k+1]_t`. -/
theorem gaussianBinomial_succ_succ (t : R) (n k : ℕ) :
    gaussianBinomial t (n + 1) (k + 1) =
      gaussianBinomial t n k + t ^ (k + 1) * gaussianBinomial t n (k + 1) := by
  simp [gaussianBinomial_def, gaussianPoly_succ_succ]

/-- `[n k]_t = 0` for `n < k`. -/
@[simp]
theorem gaussianBinomial_eq_zero_of_lt (t : R) {n k : ℕ} (h : n < k) :
    gaussianBinomial t n k = 0 := by
  induction n generalizing k with
  | zero =>
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero h.ne'
    exact gaussianBinomial_zero_succ t k
  | succ n ih =>
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (by omega : k ≠ 0)
    rw [gaussianBinomial_succ_succ, ih (by omega), ih (by omega), mul_zero, add_zero]

/-- `[n n]_t = 1`. -/
@[simp]
theorem gaussianBinomial_self (t : R) (n : ℕ) : gaussianBinomial t n n = 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [gaussianBinomial_succ_succ, ih, gaussianBinomial_eq_zero_of_lt t n.lt_succ_self,
      mul_zero, add_zero]

/-- `[n k] = 0` for `n < k`. -/
@[simp]
theorem gaussianPoly_eq_zero_of_lt {n k : ℕ} (h : n < k) : gaussianPoly n k = 0 := by
  rw [← gaussianBinomial_X, gaussianBinomial_eq_zero_of_lt _ h]

/-- `[n n] = 1`. -/
@[simp]
theorem gaussianPoly_self (n : ℕ) : gaussianPoly n n = 1 := by
  rw [← gaussianBinomial_X, gaussianBinomial_self]

/-- At `t = 1` the Gaussian binomial coefficient is the binomial coefficient. -/
@[simp]
theorem gaussianBinomial_one (n k : ℕ) : gaussianBinomial (1 : R) n k = n.choose k := by
  induction n generalizing k with
  | zero => cases k <;> simp
  | succ n ih =>
    cases k with
    | zero => simp
    | succ k => simp [gaussianBinomial_succ_succ, ih, Nat.choose_succ_succ]

/-- Semiring homomorphisms commute with Gaussian binomial coefficients. -/
@[simp]
theorem map_gaussianBinomial {F : Type*} [FunLike F R S] [RingHomClass F R S] (f : F) (t : R)
    (n k : ℕ) : f (gaussianBinomial t n k) = gaussianBinomial (f t) n k := by
  induction n generalizing k with
  | zero => cases k <;> simp
  | succ n ih =>
    cases k with
    | zero => simp
    | succ k => simp [gaussianBinomial_succ_succ, ih]

/-- The image of the Gaussian polynomial `[n k] ∈ ℕ[t]` under a coefficient map `ℕ →+* R` is the
Gaussian binomial coefficient `[n k]_t` at the variable of `R[t]`. -/
@[simp]
theorem map_gaussianPoly (f : ℕ →+* R) (n k : ℕ) :
    (gaussianPoly n k).map f = gaussianBinomial (X : R[X]) n k := by
  rw [← gaussianBinomial_X, ← coe_mapRingHom, map_gaussianBinomial, coe_mapRingHom, map_X]

end Semiring

section CommRing

variable {R : Type*} [CommRing R]

/-- The denominator-free product formula `[n k]_t (t;t)_k = ∏_{i<k} (1 - t^(n-i))`, where
`(t;t)_k = ∏_{i<k} (1 - t^(i+1))`, valid for all `n` and `k` over every commutative ring: for
`k > n` both sides vanish. -/
theorem gaussianBinomial_mul_qPochhammer (t : R) (n k : ℕ) :
    gaussianBinomial t n k * qPochhammer t t k = ∏ i ∈ range k, (1 - t ^ (n - i)) := by
  rw [qPochhammer_self]
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => simp
    | succ k => simp [prod_range_succ']
  | succ n ih =>
    cases k with
    | zero => simp
    | succ k =>
      have e₁ := ih k
      have e₂ := ih (k + 1)
      rw [prod_range_succ, prod_range_succ] at e₂
      rw [gaussianBinomial_succ_succ, prod_range_succ, prod_range_succ']
      simp only [Nat.add_sub_add_right, Nat.sub_zero]
      rcases le_or_gt k n with hkn | hkn
      · have hpow : t ^ (k + 1) * t ^ (n - k) = t ^ (n + 1) := by
          rw [← pow_add]
          congr 1
          omega
        linear_combination (1 - t ^ (k + 1)) * e₁ + t ^ (k + 1) * e₂ -
          (∏ i ∈ range k, (1 - t ^ (n - i))) * hpow
      · have hzero : ∏ i ∈ range k, (1 - t ^ (n - i)) = 0 :=
          prod_eq_zero (mem_range.2 hkn) (by simp)
        rw [hzero] at e₁ e₂ ⊢
        linear_combination (1 - t ^ (k + 1)) * e₁ + t ^ (k + 1) * e₂

/-- The coefficients of the q-binomial series at the parameter `t ^ k`, without division:
`[m + k - 1 m]_t (t;t)_m = (t^k;t)_m`. For `k = 0` both sides vanish unless `m = 0`. -/
theorem gaussianBinomial_add_sub_one_mul_qPochhammer (t : R) (m k : ℕ) :
    gaussianBinomial t (m + k - 1) m * qPochhammer t t m = qPochhammer (t ^ k) t m := by
  rw [gaussianBinomial_mul_qPochhammer, qPochhammer_def,
    ← prod_range_reflect fun i ↦ 1 - t ^ k * t ^ i]
  refine prod_congr rfl fun i hi ↦ ?_
  rw [← pow_add, show m + k - 1 - i = k + (m - 1 - i) by have := mem_range.1 hi; omega]

/-- The factorial form of the product formula: for `k ≤ n`,
`[n k]_t (t;t)_k (t;t)_(n-k) = (t;t)_n`. -/
theorem gaussianBinomial_mul_qPochhammer_mul_qPochhammer (t : R) {n k : ℕ} (h : k ≤ n) :
    gaussianBinomial t n k * qPochhammer t t k * qPochhammer t t (n - k) =
      qPochhammer t t n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [gaussianBinomial_mul_qPochhammer, Nat.add_sub_cancel_left, qPochhammer_self,
    qPochhammer_self, add_comm k m, prod_range_add, mul_comm,
    prod_range_add_sub_eq (fun j ↦ 1 - t ^ j)]

/-- When `(t;t)_k` and `(t;t)_(n-k)` are units, dividing `(t;t)_n` by their product gives
the Gaussian binomial `[n k]_t`. -/
theorem qPochhammer_self_mul_inv_eq_gaussianBinomial (t : R) {n k : ℕ} (h : k ≤ n)
    {u v : Rˣ} (hu : (u : R) = qPochhammer t t k) (hv : (v : R) = qPochhammer t t (n - k)) :
    qPochhammer t t n * ↑((u * v)⁻¹) = gaussianBinomial t n k := by
  simpa only [Units.mul_inv_eq_iff_eq_mul, Units.val_mul, hu, hv, mul_assoc] using
    (gaussianBinomial_mul_qPochhammer_mul_qPochhammer t h).symm

/-- Compare the products counting independent tuples in successive dimensions at a fixed
tuple length. The identity also holds for `r > n`, when both sides vanish. -/
theorem prod_pow_succ_sub_pow_mul_pow_sub_one (q : R) (n r : ℕ) :
    (∏ i ∈ range r, (q ^ (n + 1) - q ^ i)) * (q ^ (n + 1 - r) - 1) =
      (∏ i ∈ range r, (q ^ n - q ^ i)) * (q ^ (n + 1) - 1) := by
  suffices h : ∀ k : ℕ, (q ^ (n + 1) - q ^ k) * (q ^ (n + 1 - (k + 1)) - 1) =
      (q ^ n - q ^ k) * (q ^ (n + 1 - k) - 1) by
    simpa only [zero_add, Nat.sub_zero] using prod_range_mul_eq_prod_range_mul
      (a := fun k ↦ q ^ (n + 1) - q ^ k) (b := fun k ↦ q ^ n - q ^ k)
      (t := fun k ↦ q ^ (n + 1 - k) - 1) h 0 r
  intro k
  rcases le_or_gt k n with hk | hk
  · rw [Nat.succ_sub_succ_eq_sub, ← pow_mul_pow_sub q (Nat.le_succ_of_le hk),
      ← pow_mul_pow_sub q hk]
    ring
  · simp [Nat.sub_eq_zero_of_le hk, Nat.sub_eq_zero_of_le hk.le]

/-- The subspace-counting form of the product formula
`[n k]_t ∏_{i<k} (t^k - t^i) = ∏_{i<k} (t^n - t^i)`; for `k > n` both sides vanish. At the
cardinality `t = q` of a finite field the products count the linearly independent `k`-tuples in
spaces of dimensions `k` and `n`. -/
theorem gaussianBinomial_mul_prod_pow_sub_pow (t : R) (n k : ℕ) :
    gaussianBinomial t n k * ∏ i ∈ range k, (t ^ k - t ^ i) = ∏ i ∈ range k, (t ^ n - t ^ i) := by
  rcases lt_or_ge n k with h | h
  · rw [gaussianBinomial_eq_zero_of_lt t h, zero_mul, prod_eq_zero (mem_range.2 h) (sub_self _)]
  -- Factor `t^m - t^i = -t^i (1 - t^(m-i))` for `i < k ≤ m`.
  have hfactor {m : ℕ} (hm : k ≤ m) : ∏ i ∈ range k, (t ^ m - t ^ i) =
      (∏ i ∈ range k, -t ^ i) * ∏ i ∈ range k, (1 - t ^ (m - i)) := by
    rw [← prod_mul_distrib]
    refine prod_congr rfl fun i hi ↦ ?_
    rw [mem_range] at hi
    rw [← pow_mul_pow_sub t (hi.le.trans hm)]
    ring
  have hreflect : ∏ i ∈ range k, (1 - t ^ (k - i)) = qPochhammer t t k := by
    simpa [qPochhammer_self] using prod_range_add_sub_eq (fun j ↦ 1 - t ^ j) 0 k
  rw [hfactor le_rfl, hfactor h, hreflect, mul_left_comm, gaussianBinomial_mul_qPochhammer]

/-- The relative form of `TauCeti.gaussianBinomial_mul_prod_pow_sub_pow`: for `b ≤ n`,
`[n-b a-b]_t ∏_{b≤j<a} (t^a - t^j) = ∏_{b≤j<a} (t^n - t^j)`. At the cardinality `t = q` of a finite
field the products count the ways to extend a linearly independent `b`-tuple to a linearly
independent `a`-tuple in spaces of dimensions `a` and `n`. -/
theorem gaussianBinomial_sub_mul_prod_Ico_pow_sub_pow (t : R) {b n : ℕ} (hbn : b ≤ n) (a : ℕ) :
    gaussianBinomial t (n - b) (a - b) * ∏ j ∈ Ico b a, (t ^ a - t ^ j) =
      ∏ j ∈ Ico b a, (t ^ n - t ^ j) := by
  rcases le_total a b with hab | hba
  · simp [Ico_eq_empty_of_le hab, Nat.sub_eq_zero_of_le hab]
  have hprod {m : ℕ} (hm : b ≤ m) : ∏ j ∈ Ico b a, (t ^ m - t ^ j) =
      (∏ _i ∈ range (a - b), t ^ b) * ∏ i ∈ range (a - b), (t ^ (m - b) - t ^ i) := by
    rw [prod_Ico_eq_prod_range, ← prod_mul_distrib]
    refine prod_congr rfl fun i _ ↦ ?_
    rw [mul_sub, pow_mul_pow_sub t hm, pow_add]
  rw [hprod hba, hprod hbn, mul_left_comm, gaussianBinomial_mul_prod_pow_sub_pow]

end CommRing

/-- The Gaussian polynomials are symmetric: `[n n-k] = [n k]` for `k ≤ n`. -/
theorem gaussianPoly_symm {n k : ℕ} (h : k ≤ n) : gaussianPoly n (n - k) = gaussianPoly n k := by
  -- Both sides satisfy the factorial form of the product formula in the domain `ℤ[t]`, whose
  -- factors `1 - t^(i+1)` are nonzero.
  let φ : ℕ[X] →+* ℤ[X] := mapRingHom (Nat.castRingHom ℤ)
  have hφ : Function.Injective φ := map_injective _ Nat.cast_injective
  have hmap (j : ℕ) : φ (gaussianPoly n j) = gaussianBinomial (X : ℤ[X]) n j :=
    map_gaussianPoly _ n j
  have hP (m : ℕ) : qPochhammer (X : ℤ[X]) X m ≠ 0 := by
    rintro h0
    obtain ⟨i, -, hi⟩ := qPochhammer_eq_zero_iff.1 h0
    simpa using congrArg (eval 0) hi
  apply hφ
  rw [hmap, hmap]
  have e₁ := gaussianBinomial_mul_qPochhammer_mul_qPochhammer (X : ℤ[X]) h
  have e₂ := gaussianBinomial_mul_qPochhammer_mul_qPochhammer (X : ℤ[X]) (Nat.sub_le n k)
  rw [Nat.sub_sub_self h] at e₂
  refine mul_right_cancel₀ (mul_ne_zero (hP k) (hP (n - k))) ?_
  linear_combination e₂ - e₁

/-- The Gaussian binomial coefficients are symmetric: `[n n-k]_t = [n k]_t` for `k ≤ n`. -/
theorem gaussianBinomial_symm {R : Type*} [Semiring R] (t : R) {n k : ℕ} (h : k ≤ n) :
    gaussianBinomial t n (n - k) = gaussianBinomial t n k := by
  rw [gaussianBinomial_def, gaussianPoly_symm h, gaussianBinomial_def]

/-- The symmetry of the Gaussian binomial coefficients in the form `[a+b a]_t = [a+b b]_t`. -/
theorem gaussianBinomial_symm_add {R : Type*} [Semiring R] (t : R) (a b : ℕ) :
    gaussianBinomial t (a + b) a = gaussianBinomial t (a + b) b := by
  simpa using gaussianBinomial_symm t (Nat.le_add_left b a)

/-- The mirrored successor recursion `[n+1 k+1]_t = t^(n-k) [n k]_t + [n k+1]_t`. It holds for all
`n` and `k`: for `k > n` both sides vanish. -/
theorem gaussianBinomial_succ_succ' {R : Type*} [Semiring R] (t : R) (n k : ℕ) :
    gaussianBinomial t (n + 1) (k + 1) =
      t ^ (n - k) * gaussianBinomial t n k + gaussianBinomial t n (k + 1) := by
  rcases lt_or_ge n k with hnk | hkn
  · rw [gaussianBinomial_eq_zero_of_lt t (by omega), gaussianBinomial_eq_zero_of_lt t hnk,
      gaussianBinomial_eq_zero_of_lt t (by omega), mul_zero, add_zero]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hkn
  rcases m with _ | m
  · simp
  -- Reflect `k ↦ n - k` in all three coefficients and apply the defining recursion.
  rw [← gaussianBinomial_symm t (by omega : k + 1 ≤ k + (m + 1) + 1),
    ← gaussianBinomial_symm t (by omega : k ≤ k + (m + 1)),
    ← gaussianBinomial_symm t (by omega : k + 1 ≤ k + (m + 1)),
    show k + (m + 1) + 1 - (k + 1) = m + 1 by omega, show k + (m + 1) - k = m + 1 by omega,
    show k + (m + 1) - (k + 1) = m by omega, gaussianBinomial_succ_succ, add_comm]

/-- **Reciprocity**: `t^(m k) [m+k k]_(t⁻¹) = [m+k k]_t` for a unit `t`; as a polynomial in `t`, the
Gaussian binomial `[m+k k]` is palindromic of degree `m k`. -/
theorem pow_mul_gaussianBinomial_inv {R : Type*} [CommSemiring R] (t : Rˣ) (m k : ℕ) :
    (t : R) ^ (m * k) * gaussianBinomial (↑t⁻¹ : R) (m + k) k =
      gaussianBinomial (t : R) (m + k) k := by
  induction k generalizing m with
  | zero => simp
  | succ k ihk =>
    induction m with
    | zero => simp
    | succ m ihm =>
      -- Compare the successor recursion at `t⁻¹` with the mirrored recursion at `t`.
      have h₁ := gaussianBinomial_succ_succ (↑t⁻¹ : R) (m + 1 + k) k
      have h₂ := gaussianBinomial_succ_succ' (t : R) (m + 1 + k) k
      rw [Nat.add_sub_cancel] at h₂
      rw [show m + 1 + k = m + (k + 1) by omega] at h₁ h₂
      rw [show m + 1 + (k + 1) = m + (k + 1) + 1 by omega, h₁, h₂, ← ihm,
        show m + (k + 1) = m + 1 + k by omega, ← ihk (m + 1)]
      have hinv : (t : R) ^ (k + 1) * (↑t⁻¹ : R) ^ (k + 1) = 1 := by
        rw [← mul_pow, Units.mul_inv, one_pow]
      calc _ = (t : R) ^ (m + 1) * (t ^ ((m + 1) * k) * gaussianBinomial (↑t⁻¹ : R) (m + 1 + k) k) +
            (t : R) ^ (k + 1) * (↑t⁻¹ : R) ^ (k + 1) *
              (t ^ (m * (k + 1)) * gaussianBinomial (↑t⁻¹ : R) (m + 1 + k) (k + 1)) := by ring
        _ = _ := by rw [hinv, one_mul]

/-- The two Gaussian binomials at adjacent lower indices agree after multiplication by their
respective factors `1 - t^(k+1)` and `1 - t^(n-k)`. -/
theorem gaussianBinomial_succ_right_eq {R : Type*} [Ring R] (t : R) (n k : ℕ) :
    (1 - t ^ (k + 1)) * gaussianBinomial t n (k + 1) =
      (1 - t ^ (n - k)) * gaussianBinomial t n k := by
  simp only [sub_mul, one_mul, sub_eq_sub_iff_add_eq_add]
  rw [add_comm (gaussianBinomial t n (k + 1)), ← gaussianBinomial_succ_succ' t n k,
    gaussianBinomial_succ_succ]

/-- **The square of `[n 1]_t`**: `[n+1 1]_t² = t^n [n+1 1]_t + (t + 1) [n+1 2]_t`. At `t = q`,
together with the quadratic relation `(T^(1))² = [K diag(ϖ², 1, …, 1) K] + (q + 1) T^(2)` of the
Hecke operators of `GL_(n+1)` over a local field, it shows that `K diag(ϖ², 1, …, 1) K` is the
union of `q^n [n+1 1]_q` left cosets (`HeckeRing.GLn.degree_minusculeCoset_sq`). -/
theorem gaussianBinomial_one_sq {R : Type*} [CommSemiring R] (t : R) (n : ℕ) :
    gaussianBinomial t (n + 1) 1 ^ 2 =
      t ^ n * gaussianBinomial t (n + 1) 1 + (t + 1) * gaussianBinomial t (n + 1) 2 := by
  induction n with
  | zero => simp [gaussianBinomial_self, gaussianBinomial_eq_zero_of_lt]
  | succ n ih =>
    set a := gaussianBinomial t (n + 1) 1
    set b := gaussianBinomial t (n + 1) 2
    -- the two recursions for `[n+2 1]_t`, and the recursion for `[n+2 2]_t`
    have h₁ : gaussianBinomial t (n + 1 + 1) 1 = 1 + t * a := by
      rw [gaussianBinomial_succ_succ, gaussianBinomial_zero_right, pow_one]
    have h₂ : gaussianBinomial t (n + 1 + 1) 1 = t ^ (n + 1) + a := by
      rw [gaussianBinomial_succ_succ', gaussianBinomial_zero_right, mul_one, Nat.sub_zero]
    have hb : gaussianBinomial t (n + 1 + 1) 2 = a + t ^ 2 * b := gaussianBinomial_succ_succ t _ 1
    calc gaussianBinomial t (n + 1 + 1) 1 ^ 2
        = (1 + t * a) + t * a + t ^ 2 * a ^ 2 := by rw [h₁]; ring
      _ = (t ^ (n + 1) + a) + t * a + t ^ 2 * (t ^ n * a + (t + 1) * b) := by rw [← h₁, h₂, ih]
      _ = t ^ (n + 1) * (1 + t * a) + (t + 1) * (a + t ^ 2 * b) := by ring
      _ = _ := by rw [h₁, hb]

/-- The factorial form of the Gaussian binomial over a commutative semiring: for `k ≤ n`,
`[n k]_t [k]_t! [n-k]_t! = [n]_t!`, with the q-factorials
`[m]_t! = ∏_{d=1}^{m} (1 + t + ⋯ + t^(d-1))` of `TauCeti.qFactorial`. -/
theorem gaussianBinomial_mul_qFactorial_mul_qFactorial {R : Type*} [CommSemiring R] (t : R)
    {n k : ℕ} (h : k ≤ n) :
    gaussianBinomial t n k * qFactorial t k * qFactorial t (n - k) = qFactorial t n := by
  -- It suffices to treat the variable of `ℕ[t]`, and then the variable of the domain `ℤ[t]`. There
  -- `(1 - t)^m [m]_t! = (t;t)_m` turns the identity into the q-Pochhammer factorial form, after
  -- multiplication by the nonzero `(1 - t)^n`.
  suffices hX : gaussianBinomial (X : ℕ[X]) n k * qFactorial X k * qFactorial X (n - k) =
      qFactorial X n by
    simpa only [map_mul, map_gaussianBinomial, map_qFactorial, aeval_X] using
      congrArg (aeval t) hX
  apply map_injective (Nat.castRingHom ℤ) Nat.cast_injective
  rw [← coe_mapRingHom]
  simp only [map_mul, map_gaussianBinomial, map_qFactorial, coe_mapRingHom, map_X]
  have hne : (1 - X : ℤ[X]) ^ n ≠ 0 := pow_ne_zero _ fun h0 ↦ by simpa using congrArg (eval 0) h0
  refine mul_left_cancel₀ hne ?_
  have e := gaussianBinomial_mul_qPochhammer_mul_qPochhammer (X : ℤ[X]) h
  rw [← one_sub_pow_mul_qFactorial, ← one_sub_pow_mul_qFactorial,
    ← one_sub_pow_mul_qFactorial] at e
  rw [← e, ← pow_mul_pow_sub _ h]
  ring

/-- The factorial form of the Gaussian binomial, `[a+b a]_t [a]_t! [b]_t! = [a+b]_t!`: the
q-analogue of `Nat.add_choose_mul_factorial_mul_factorial`. -/
theorem gaussianBinomial_add_mul_qFactorial_mul_qFactorial {R : Type*} [CommSemiring R] (t : R)
    (a b : ℕ) :
    gaussianBinomial t (a + b) a * qFactorial t a * qFactorial t b = qFactorial t (a + b) := by
  simpa using gaussianBinomial_mul_qFactorial_mul_qFactorial t (Nat.le_add_right a b)

/-- `[a+b+c a+b]_t [a+b a]_t = [a+b+c a]_t [b+c b]_t`: the q-analogue of `Nat.choose_mul`. Both
sides are the Gaussian multinomial coefficient with the parts `a`, `b`, `c`. -/
theorem gaussianBinomial_add_mul_gaussianBinomial_add {R : Type*} [Semiring R] (t : R)
    (a b c : ℕ) :
    gaussianBinomial t (a + b + c) (a + b) * gaussianBinomial t (a + b) a =
      gaussianBinomial t (a + b + c) a * gaussianBinomial t (b + c) b := by
  -- In `ℕ[t]` both sides become `[a+b+c]_t!` after multiplication by the nonzero `[a]! [b]! [c]!`.
  suffices hX : gaussianBinomial (X : ℕ[X]) (a + b + c) (a + b) * gaussianBinomial X (a + b) a =
      gaussianBinomial X (a + b + c) a * gaussianBinomial X (b + c) b by
    simpa only [map_mul, map_gaussianBinomial, aeval_X] using congrArg (aeval t) hX
  have hfac (k l : ℕ) := gaussianBinomial_add_mul_qFactorial_mul_qFactorial (X : ℕ[X]) k l
  refine mul_right_cancel₀ (mul_ne_zero (mul_ne_zero (qFactorial_X_ne_zero a)
    (qFactorial_X_ne_zero b)) (qFactorial_X_ne_zero c)) ?_
  calc _ = gaussianBinomial (X : ℕ[X]) (a + b + c) (a + b) *
          (gaussianBinomial X (a + b) a * qFactorial X a * qFactorial X b) * qFactorial X c := by
        ring
    _ = gaussianBinomial X (a + (b + c)) a * qFactorial X a *
          (gaussianBinomial X (b + c) b * qFactorial X b * qFactorial X c) := by
        rw [hfac a b, hfac (a + b) c, hfac b c, hfac a (b + c), add_assoc]
    _ = _ := by rw [add_assoc]; ring

/-- The **exchange law** of Gaussian binomials:
`[a+b+c a]_t [b+c b]_t = [a+b+c b]_t [a+c a]_t`. Both sides are the Gaussian multinomial coefficient
with the parts `a`, `b`, `c`, computed by splitting off `a` first or `b` first. -/
theorem gaussianBinomial_add_mul_gaussianBinomial_comm {R : Type*} [Semiring R] (t : R)
    (a b c : ℕ) :
    gaussianBinomial t (a + b + c) a * gaussianBinomial t (b + c) b =
      gaussianBinomial t (a + b + c) b * gaussianBinomial t (a + c) a := by
  rw [← gaussianBinomial_add_mul_gaussianBinomial_add, gaussianBinomial_symm_add t a b,
    add_comm a b, gaussianBinomial_add_mul_gaussianBinomial_add]

/-- The mirrored successor recursion `[n+1 k+1] = t^(n-k) [n k] + [n k+1]`. -/
theorem gaussianPoly_succ_succ' (n k : ℕ) :
    gaussianPoly (n + 1) (k + 1) = X ^ (n - k) * gaussianPoly n k + gaussianPoly n (k + 1) := by
  simpa using gaussianBinomial_succ_succ' (X : ℕ[X]) n k

/-- The quotient formula `[n k]_t = ∏_{i=1}^{k} (1 - t^(n-k+i)) / (1 - t^i)` over a field, for
`k ≤ n` and whenever none of the denominators `1 - t^i`, `1 ≤ i ≤ k`, vanishes. -/
theorem gaussianBinomial_eq_prod_div {K : Type*} [Field K] {t : K} {n k : ℕ} (h : k ≤ n)
    (ht : ∀ i ∈ range k, t ^ (i + 1) ≠ 1) :
    gaussianBinomial t n k = ∏ i ∈ range k, (1 - t ^ (n - k + i + 1)) / (1 - t ^ (i + 1)) := by
  have hden : qPochhammer t t k ≠ 0 := fun h0 ↦ by
    obtain ⟨i, hi, hi1⟩ := qPochhammer_eq_zero_iff.1 h0
    exact ht i (mem_range.2 hi) (by rwa [pow_succ'])
  rw [prod_div_distrib, ← qPochhammer_self, eq_div_iff hden, gaussianBinomial_mul_qPochhammer,
    ← prod_range_add_sub_eq (fun j ↦ 1 - t ^ j), Nat.sub_add_cancel h]

/-- The quotient formula `[n k]_t = (t;t)_n / ((t;t)_k (t;t)_(n-k))` over a field, for `k ≤ n` and
whenever the denominator does not vanish. -/
theorem gaussianBinomial_eq_qPochhammer_div {K : Type*} [Field K] {t : K} {n k : ℕ} (h : k ≤ n)
    (hk : qPochhammer t t k ≠ 0) (hnk : qPochhammer t t (n - k) ≠ 0) :
    gaussianBinomial t n k =
      qPochhammer t t n / (qPochhammer t t k * qPochhammer t t (n - k)) := by
  rw [eq_div_iff (mul_ne_zero hk hnk), ← mul_assoc,
    gaussianBinomial_mul_qPochhammer_mul_qPochhammer t h]

/-- The weighted Gaussian coefficient at the inverse parameter factors into a product
independent of `n` and a correction that vanishes for `n < d`. -/
theorem inv_pow_choose_two_mul_gaussianBinomial_inv_eq_prod {K : Type*} [Field K] {q : K} {n d : ℕ}
    (hq : q ≠ 0) (hne : ∀ i ∈ range d, q ^ (i + 1) ≠ 1) :
    q⁻¹ ^ d.choose 2 * gaussianBinomial q⁻¹ n d =
      (∏ i ∈ range d, q / (q ^ (i + 1) - 1)) * ∏ i ∈ range d, (1 - q ^ i / q ^ n) := by
  by_cases hd : d ≤ n
  · have hden : qPochhammer q⁻¹ q⁻¹ d ≠ 0 := fun h0 ↦ by
      obtain ⟨i, hi, hi1⟩ := qPochhammer_eq_zero_iff.1 h0
      rw [← pow_succ', inv_pow, inv_eq_one] at hi1
      exact hne i (mem_range.mpr hi) hi1
    rw [prod_div_pow_sub_one_eq hq, div_mul_eq_mul_div, eq_div_iff hden, mul_assoc,
      gaussianBinomial_mul_qPochhammer]
    congr 1
    refine prod_congr rfl fun i hi ↦ ?_
    rw [inv_pow, pow_sub₀ q hq ((mem_range.mp hi).le.trans hd), ← div_eq_mul_inv, inv_div]
  have hlt : n < d := lt_of_not_ge hd
  rw [gaussianBinomial_eq_zero_of_lt _ hlt, mul_zero,
    prod_eq_zero (f := fun i ↦ 1 - q ^ i / q ^ n) (mem_range.mpr hlt)
      (by rw [div_self (pow_ne_zero n hq), sub_self]), mul_zero]

/-- **Cauchy's `q`-binomial theorem**: over every commutative semiring,
`∏_{i<n} (1 + t^i z) = ∑_{k ≤ n} t^(k(k-1)/2) [n k]_t z^k`, where `k(k-1)/2 = k.choose 2`. Taking
the coefficients in a polynomial ring and `z` the variable gives the polynomial identity. -/
theorem prod_one_add_pow_mul_eq_sum_gaussianBinomial {R : Type*} [CommSemiring R] (t z : R)
    (n : ℕ) :
    ∏ i ∈ range n, (1 + t ^ i * z) =
      ∑ k ∈ range (n + 1), t ^ k.choose 2 * gaussianBinomial t n k * z ^ k := by
  induction n generalizing z with
  | zero => simp
  | succ n ih =>
    -- Split off the factor `1 + z`; the remaining factors are those for `n` at `t z`.
    have hprod : ∏ i ∈ range (n + 1), (1 + t ^ i * z) =
        (1 + z) * ∏ i ∈ range n, (1 + t ^ i * (t * z)) := by
      rw [prod_range_succ', mul_comm]
      simp [pow_succ, mul_assoc]
    have hc (k : ℕ) : (k + 1).choose 2 = k.choose 2 + k := by
      simp [Nat.choose_succ_succ, add_comm]
    -- The constant term of `∑_k t^(k choose 2) [n k]_t (t z)^k` is `1`, and its top term vanishes.
    have hshift : ∑ k ∈ range (n + 1), t ^ k.choose 2 * gaussianBinomial t n k * (t * z) ^ k =
        1 + ∑ k ∈ range (n + 1),
          t ^ (k + 1).choose 2 * gaussianBinomial t n (k + 1) * (t * z) ^ (k + 1) := by
      rw [sum_range_succ' _ n, sum_range_succ _ n,
        gaussianBinomial_eq_zero_of_lt t n.lt_succ_self]
      simp [add_comm]
    -- Each term for `n + 1` splits by the successor recursion into terms for `n` at `t z`.
    have hterm (k : ℕ) : t ^ (k + 1).choose 2 * gaussianBinomial t (n + 1) (k + 1) * z ^ (k + 1) =
        t ^ (k + 1).choose 2 * gaussianBinomial t n (k + 1) * (t * z) ^ (k + 1) +
          z * (t ^ k.choose 2 * gaussianBinomial t n k * (t * z) ^ k) := by
      rw [gaussianBinomial_succ_succ, hc k]
      ring
    have hzero : t ^ (0 : ℕ).choose 2 * gaussianBinomial t (n + 1) 0 * z ^ 0 = 1 := by simp
    rw [hprod, ih, add_mul, one_mul, mul_sum, hshift, sum_range_succ' _ (n + 1),
      sum_congr rfl fun k _ ↦ hterm k, sum_add_distrib, hzero]
    ring

/-- **Cauchy's `q`-binomial theorem, reversed**: over every commutative semiring,
`∏_{i<n} (z + t^i) = ∑_{k ≤ n} t^((n-k)(n-k-1)/2) [n k]_t z^k`, where
`(n-k)(n-k-1)/2 = (n-k).choose 2`. The coefficient of `z^k` is the elementary symmetric polynomial
of degree `n - k` in `1, t, …, t^(n-1)`. -/
theorem prod_add_pow_eq_sum_gaussianBinomial {R : Type*} [CommSemiring R] (t z : R) (n : ℕ) :
    ∏ i ∈ range n, (z + t ^ i) =
      ∑ k ∈ range (n + 1), t ^ (n - k).choose 2 * gaussianBinomial t n k * z ^ k := by
  induction n with
  | zero => simp
  | succ n ih =>
    -- Each coefficient for `n + 1` splits by the successor recursion.
    have hterm (k : ℕ) : t ^ (n + 1 - (k + 1)).choose 2 * gaussianBinomial t (n + 1) (k + 1) *
          z ^ (k + 1) =
        t ^ (n - k).choose 2 * gaussianBinomial t n k * z ^ k * z +
          t ^ (n - k).choose 2 * t ^ (k + 1) * gaussianBinomial t n (k + 1) * z ^ (k + 1) := by
      rw [gaussianBinomial_succ_succ, Nat.add_sub_add_right]
      ring
    -- The terms multiplied by the new factor `t ^ n` are the second halves, shifted by one.
    have hshift : ∑ k ∈ range (n + 1), t ^ (n - k).choose 2 * gaussianBinomial t n k * z ^ k *
          t ^ n =
        t ^ (n + 1).choose 2 + ∑ k ∈ range (n + 1),
          t ^ (n - k).choose 2 * t ^ (k + 1) * gaussianBinomial t n (k + 1) * z ^ (k + 1) := by
      rw [sum_range_succ', sum_range_succ _ n, gaussianBinomial_eq_zero_of_lt t n.lt_succ_self,
        mul_zero, zero_mul, add_zero,
        add_comm _ (t ^ (n - 0).choose 2 * gaussianBinomial t n 0 * z ^ 0 * t ^ n)]
      congr 1
      · simp [← pow_add, Nat.choose_succ_succ, add_comm]
      refine sum_congr rfl fun k hk ↦ ?_
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt (mem_range.mp hk)
      rw [show k + m + 1 - (k + 1) = m by omega, show k + m + 1 - k = m + 1 by omega,
        Nat.choose_succ_succ, Nat.choose_one_right]
      ring
    rw [prod_range_succ, ih, sum_mul, sum_range_succ' _ (n + 1), sum_congr rfl fun k _ ↦ hterm k,
      sum_add_distrib]
    simp only [mul_add, sum_add_distrib, hshift]
    -- The split-off `k = 0` term `t ^ (n + 1 - 0).choose 2 * [n + 1 0]_t * z ^ 0` is
    -- `t ^ (n + 1).choose 2`.
    simp only [tsub_zero, gaussianBinomial_zero_right, mul_one, pow_zero]
    ring

private theorem bilateralExponent_eq (r N : ℕ) :
    (r.choose 2 : ℤ) + (N.choose 2 : ℤ) + (1 - (N : ℤ)) * r =
      ((r : ℤ) - N) * ((r : ℤ) - N + 1) / 2 := by
  refine mul_left_cancel₀ (a := (2 : ℤ)) two_ne_zero ?_
  rw [Int.two_mul_ediv_two_of_even (Int.even_mul_succ_self _)]
  rw [Int.natCast_choose_two, Int.natCast_choose_two]
  simp only [mul_add, Int.two_mul_mul_sub_one_ediv_two]
  ring

private theorem prod_one_add_qpow_inv {A : Type*} [CommSemiring A] (q s : Aˣ) (N : ℕ) :
    (∏ i ∈ range N, (1 + (↑(s⁻¹ * q ^ i) : A))) =
      ↑(s ^ (-(N : ℤ)) * q ^ N.choose 2) *
        ∏ i ∈ range N, (1 + (↑(s * q ^ (-(i : ℤ))) : A)) := by
  have h (i : ℕ) : (s⁻¹ * q ^ i) * (s * q ^ (-(i : ℤ))) = 1 := by
    rw [mul_mul_mul_comm, inv_mul_cancel, ← zpow_natCast q i, ← zpow_add, add_neg_cancel,
      zpow_zero, one_mul]
  calc
    _ = ∏ i ∈ range N, (↑(s⁻¹ * q ^ i) : A) * (1 + (↑(s * q ^ (-(i : ℤ))) : A)) := by
      refine prod_congr rfl fun i _ ↦ ?_
      rw [mul_add, mul_one, ← Units.val_mul, h i, Units.val_one, add_comm]
    _ = _ := by
      rw [prod_mul_distrib]
      congr 1
      rw [← Units.coe_prod]
      apply congrArg (fun u : Aˣ ↦ (u : A))
      rw [prod_mul_distrib, prod_const, card_range, Finset.prod_pow_eq_pow_sum,
        sum_range_id, Nat.choose_two_right,
        zpow_neg, zpow_natCast, inv_pow]

private theorem prod_one_add_qpow_join {A : Type*} [CommSemiring A] (q s : Aˣ) (N : ℕ) :
    (∏ i ∈ range N, (1 + (↑(s * q ^ (i + 1)) : A))) *
        (∏ i ∈ range N, (1 + (↑(s * q ^ (-(i : ℤ))) : A))) =
      ∏ i ∈ range (N + N), (1 + (↑(q ^ i * (s * q ^ (1 - (N : ℤ)))) : A)) := by
  rw [prod_range_add, mul_comm]
  congr 1
  · rw [← prod_range_reflect]
    refine prod_congr rfl fun i hi ↦ ?_
    congr 2
    rw [← zpow_natCast q i]
    have he : -((N - 1 - i : ℕ) : ℤ) = 1 - (N : ℤ) + i := by
      have := mem_range.mp hi
      omega
    rw [he, zpow_add]
    ac_rfl
  · refine prod_congr rfl fun i _ ↦ ?_
    congr 2
    rw [← zpow_natCast q (N + i), ← zpow_natCast q (i + 1)]
    push_cast
    rw [mul_left_comm, ← zpow_add]
    congr 2
    ring

private theorem prod_one_add_mul_pow_eq_sum_bilateral_gaussianBinomial_of_unit
    {A : Type*} [CommSemiring A]
    (q s : Aˣ) (N : ℕ) :
    (∏ i ∈ range N, (1 + (↑(s * q ^ (i + 1)) : A))) *
        (∏ i ∈ range N, (1 + (↑(s⁻¹ * q ^ i) : A))) =
      ∑ r ∈ range (N + N + 1),
        (↑(s ^ ((r : ℤ) - N) * q ^ (((r : ℤ) - N) * ((r : ℤ) - N + 1) / 2).toNat) : A) *
          gaussianBinomial (q : A) (N + N) r := by
  rw [prod_one_add_qpow_inv, mul_left_comm, prod_one_add_qpow_join]
  simp only [Units.val_mul, Units.val_pow_eq_pow_val]
  rw [prod_one_add_pow_mul_eq_sum_gaussianBinomial, mul_sum]
  refine sum_congr rfl fun r _ ↦ ?_
  let k := (r : ℤ) - N
  have hk : 0 ≤ k * (k + 1) / 2 :=
    Int.ediv_nonneg (by simpa [mul_comm] using Int.zero_le_mul_sub_one (k + 1)) (by decide)
  have hcharge : s ^ k * q ^ (k * (k + 1) / 2).toNat =
      (s ^ (-(N : ℤ)) * q ^ N.choose 2) * (q ^ r.choose 2 * (s * q ^ (1 - (N : ℤ))) ^ r) := by
    -- Collect the exponents of the parameter and base separately.
    rw [← zpow_natCast q, Int.toNat_of_nonneg hk]
    dsimp only [k]
    rw [← bilateralExponent_eq, ← zpow_natCast (s * q ^ (1 - (N : ℤ))) r, mul_zpow, ← zpow_mul]
    simp only [zpow_sub, zpow_add, zpow_neg, zpow_natCast, mul_comm (1 - (N : ℤ)) (r : ℤ),
      mul_comm, mul_left_comm, mul_assoc]
  have hval := congrArg (fun t : Aˣ ↦ (t : A)) hcharge
  simp only [Units.val_mul, Units.val_pow_eq_pow_val] at hval
  calc
    _ = (↑(s ^ (-(N : ℤ))) * (↑q : A) ^ N.choose 2 *
        ((↑q : A) ^ r.choose 2 * (↑s * ↑(q ^ (1 - (N : ℤ)))) ^ r)) *
        gaussianBinomial (q : A) (N + N) r := by ring
    _ = _ := by rw [← hval]

/-- The finite bilateral form of Cauchy's q-binomial theorem over a commutative semiring.
The parameter `s` is a unit, and the signed index is `r - N`.

See equation (5) of W. Chu's
[*Abel's lemma on summation by parts and basic hypergeometric series*](https://www.sciencedirect.com/science/article/pii/S0196885807000693)
for the classical finite identity. -/
theorem prod_one_add_mul_pow_eq_sum_bilateral_gaussianBinomial {A : Type*} [CommSemiring A]
    (q : A) (s : Aˣ) (N : ℕ) :
    (∏ i ∈ range N, (1 + (s : A) * q ^ (i + 1))) *
        (∏ i ∈ range N, (1 + (↑s⁻¹ : A) * q ^ i)) =
      ∑ r ∈ range (N + N + 1), (↑(s ^ ((r : ℤ) - N)) : A) *
        q ^ (((r : ℤ) - N) * ((r : ℤ) - N + 1) / 2).toNat * gaussianBinomial q (N + N) r := by
  let C := (Polynomial.C : A →+* Polynomial A)
  let u := Units.map C.toMonoidHom s
  let v := (LaurentPolynomial.isUnit_T (R := A) 1).unit
  have hv : (v : LaurentPolynomial A) = Polynomial.toLaurent Polynomial.X := by
    rw [Polynomial.toLaurent_X]
    exact IsUnit.unit_spec _
  -- The identity at X lies in ordinary polynomials, even though its proof inverts X.
  have hpoly :
      (∏ i ∈ range N, (1 + (u : Polynomial A) * Polynomial.X ^ (i + 1))) *
          (∏ i ∈ range N, (1 + (↑u⁻¹ : Polynomial A) * Polynomial.X ^ i)) =
        ∑ r ∈ range (N + N + 1), (↑(u ^ ((r : ℤ) - N)) : Polynomial A) *
          Polynomial.X ^ (((r : ℤ) - N) * ((r : ℤ) - N + 1) / 2).toNat *
            gaussianBinomial Polynomial.X (N + N) r := by
    apply Polynomial.toLaurent_injective
    simpa only [map_prod, map_add, map_one, map_mul, map_sum, map_pow, map_gaussianBinomial,
      ← hv, Units.val_mul, Units.val_pow_eq_pow_val, ← map_inv, ← map_zpow, Units.coe_map,
      RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass] using
      prod_one_add_mul_pow_eq_sum_bilateral_gaussianBinomial_of_unit v
        (Units.map Polynomial.toLaurent.toMonoidHom u) N
  have hu (k : ℤ) : Polynomial.evalRingHom q (↑(u ^ k) : Polynomial A) = ↑(s ^ k) := by
    rw [← map_zpow, Units.coe_map]
    exact Polynomial.eval_C
  have hu₁ : Polynomial.evalRingHom q (u : Polynomial A) = (s : A) := by simpa using hu 1
  have hu_inv : Polynomial.evalRingHom q (↑u⁻¹ : Polynomial A) = (↑s⁻¹ : A) := by
    simpa using hu (-1)
  have hX : Polynomial.evalRingHom q Polynomial.X = q := Polynomial.eval_X
  simpa only [map_prod, map_add, map_one, map_mul, map_sum, map_pow, map_gaussianBinomial,
    hX, hu₁, hu_inv, hu] using
    congrArg (Polynomial.evalRingHom q) hpoly

/-- The column recursion `[e+j+1 j+1]_t = ∑_{i ≤ e} t^i [i+j j]_t`. -/
theorem gaussianBinomial_add_succ_eq_sum {R : Type*} [Semiring R] (t : R) (e j : ℕ) :
    gaussianBinomial t (e + j + 1) (j + 1) =
      ∑ i ∈ range (e + 1), t ^ i * gaussianBinomial t (i + j) j := by
  -- Iterate the mirrored successor recursion `TauCeti.gaussianBinomial_succ_succ'`.
  induction e with
  | zero => simp [gaussianBinomial_self]
  | succ e ih =>
    rw [gaussianBinomial_succ_succ', sum_range_succ, show e + 1 + j - j = e + 1 by omega,
      show e + 1 + j = e + j + 1 by omega, ih, add_comm]

section IntegerIndex

variable {R S : Type*} [Semiring R] [Semiring S]

/-- The Gaussian binomial coefficient `[n k]_t` with an integer lower index `k`: it is `[n k]_t`
for `0 ≤ k` and `0` for `k < 0`. Sums whose lower index is a floor, such as Schur's alternating
sums, use it to drop the terms with a negative index. -/
noncomputable def gaussianBinomialInt (t : R) (n : ℕ) : ℤ → R
  | (k : ℕ) => gaussianBinomial t n k
  | Int.negSucc _ => 0

/-- On a natural lower index, `gaussianBinomialInt` is the Gaussian binomial coefficient. -/
@[simp]
theorem gaussianBinomialInt_natCast (t : R) (n k : ℕ) :
    gaussianBinomialInt t n k = gaussianBinomial t n k :=
  (rfl)

/-- `gaussianBinomialInt` vanishes on a negative lower index `-(m + 1)`. Not `@[simp]`: `simp`
already proves it through `gaussianBinomialInt_of_neg` and `Int.negSucc_lt_zero`. -/
theorem gaussianBinomialInt_negSucc (t : R) (n m : ℕ) :
    gaussianBinomialInt t n (Int.negSucc m) = 0 :=
  (rfl)

/-- `[n 0]_t = 1` for the integer lower index `0`. -/
@[simp]
theorem gaussianBinomialInt_zero_right (t : R) (n : ℕ) : gaussianBinomialInt t n 0 = 1 := by
  rw [← Nat.cast_zero (R := ℤ), gaussianBinomialInt_natCast, gaussianBinomial_zero_right]

/-- On the integer lower index `1`, `gaussianBinomialInt` is the Gaussian binomial coefficient. -/
@[simp]
theorem gaussianBinomialInt_one_right (t : R) (n : ℕ) :
    gaussianBinomialInt t n 1 = gaussianBinomial t n 1 := by
  rw [← Nat.cast_one (R := ℤ), gaussianBinomialInt_natCast]

/-- On a numeric literal lower index, `gaussianBinomialInt` is the Gaussian binomial
coefficient. -/
@[simp]
theorem gaussianBinomialInt_ofNat (t : R) (n k : ℕ) [k.AtLeastTwo] :
    gaussianBinomialInt t n (no_index (OfNat.ofNat k)) = gaussianBinomial t n (OfNat.ofNat k) := by
  rw [← Nat.cast_ofNat (R := ℤ), gaussianBinomialInt_natCast]

/-- `[n n]_t = 1` for the integer lower index `n`. Not `@[simp]`: `simp` already proves it
through `gaussianBinomialInt_natCast` and `gaussianBinomial_self`. -/
theorem gaussianBinomialInt_self (t : R) (n : ℕ) : gaussianBinomialInt t n n = 1 := by
  rw [gaussianBinomialInt_natCast, gaussianBinomial_self]

/-- On a nonnegative lower index, `gaussianBinomialInt` is the Gaussian binomial coefficient. -/
theorem gaussianBinomialInt_of_nonneg (t : R) (n : ℕ) {k : ℤ} (hk : 0 ≤ k) :
    gaussianBinomialInt t n k = gaussianBinomial t n k.toNat := by
  lift k to ℕ using hk
  simp

/-- `gaussianBinomialInt` vanishes on a negative lower index. -/
@[simp]
theorem gaussianBinomialInt_of_neg (t : R) (n : ℕ) {k : ℤ} (hk : k < 0) :
    gaussianBinomialInt t n k = 0 := by
  obtain ⟨m, rfl⟩ := Int.eq_negSucc_of_lt_zero hk
  exact gaussianBinomialInt_negSucc t n m

/-- `gaussianBinomialInt` as a single equation: `[n k]_t` truncated to `0` for `k < 0`. -/
theorem gaussianBinomialInt_def (t : R) (n : ℕ) (k : ℤ) :
    gaussianBinomialInt t n k = if 0 ≤ k then gaussianBinomial t n k.toNat else 0 := by
  split_ifs with hk
  · exact gaussianBinomialInt_of_nonneg t n hk
  · exact gaussianBinomialInt_of_neg t n (not_le.1 hk)

/-- `gaussianBinomialInt` vanishes on a lower index larger than the upper one. -/
@[simp]
theorem gaussianBinomialInt_eq_zero_of_lt (t : R) {n : ℕ} {k : ℤ} (h : n < k) :
    gaussianBinomialInt t n k = 0 := by
  rw [gaussianBinomialInt_of_nonneg t n (by omega),
    gaussianBinomial_eq_zero_of_lt t (by omega)]

/-- Semiring homomorphisms commute with `gaussianBinomialInt`. -/
@[simp]
theorem map_gaussianBinomialInt {F : Type*} [FunLike F R S] [RingHomClass F R S] (f : F)
    (t : R) (n : ℕ) (k : ℤ) : f (gaussianBinomialInt t n k) = gaussianBinomialInt (f t) n k := by
  rcases lt_or_ge k 0 with hk | hk
  · simp [gaussianBinomialInt_of_neg _ _ hk]
  · simp [gaussianBinomialInt_of_nonneg _ _ hk]

/-- The successor recursion `[n+1 k]_t = [n k-1]_t + t^k [n k]_t` for every integer `k`, with the
power `t^k` read as `1` for `k ≤ 0`, where `[n k]_t = 0` unless `k = 0`. -/
theorem gaussianBinomialInt_succ (t : R) (n : ℕ) (k : ℤ) :
    gaussianBinomialInt t (n + 1) k =
      gaussianBinomialInt t n (k - 1) + t ^ k.toNat * gaussianBinomialInt t n k := by
  rcases lt_or_ge k 0 with hk | hk
  · simp [gaussianBinomialInt_of_neg _ _ hk, gaussianBinomialInt_of_neg _ _ (by omega : k - 1 < 0)]
  lift k to ℕ using hk
  rcases k with _ | k
  · simp
  · rw [show ((k + 1 : ℕ) : ℤ) - 1 = k by omega]
    simp only [gaussianBinomialInt_natCast, Int.toNat_natCast]
    exact gaussianBinomial_succ_succ t n k

/-- The mirrored successor recursion `[n+1 k]_t = t^(n+1-k) [n k-1]_t + [n k]_t` for every
integer `k`, with the power read as `1` for `k > n + 1`, where both terms on the right vanish. -/
theorem gaussianBinomialInt_succ' (t : R) (n : ℕ) (k : ℤ) :
    gaussianBinomialInt t (n + 1) k =
      t ^ (n + 1 - k).toNat * gaussianBinomialInt t n (k - 1) + gaussianBinomialInt t n k := by
  rcases lt_or_ge k 0 with hk | hk
  · simp [gaussianBinomialInt_of_neg _ _ hk, gaussianBinomialInt_of_neg _ _ (by omega : k - 1 < 0)]
  lift k to ℕ using hk
  rcases k with _ | k
  · simp
  · rw [show ((k + 1 : ℕ) : ℤ) - 1 = k by omega, show ((n : ℤ) + 1 - (k + 1 : ℕ)).toNat = n - k by
      omega]
    simp only [gaussianBinomialInt_natCast]
    exact gaussianBinomial_succ_succ' t n k

/-- A row of Gaussian binomial coefficients is supported on the integer interval `[0, n]`. -/
theorem hasFiniteSupport_gaussianBinomialInt (t : R) (n : ℕ) :
    (gaussianBinomialInt t n).HasFiniteSupport := by
  refine (Set.finite_Icc (0 : ℤ) n).subset fun k hk ↦ ?_
  exact ⟨le_of_not_gt fun h ↦ hk (gaussianBinomialInt_of_neg t n h),
    le_of_not_gt fun h ↦ hk (gaussianBinomialInt_eq_zero_of_lt t h)⟩

end IntegerIndex

/-- At parameter one, consecutive integer indices satisfy `k C(n, k) = (n - k + 1) C(n, k - 1)`. -/
theorem mul_gaussianBinomialInt_one {R : Type*} [Ring R] (n : ℕ) (k : ℤ) :
    (k : R) * gaussianBinomialInt (1 : R) n k =
      (n - (k : R) + 1) * gaussianBinomialInt (1 : R) n (k - 1) := by
  obtain hk | hk := lt_or_ge k 0
  · simp [hk, show k - 1 < 0 by omega]
  lift k to ℕ using hk
  obtain _ | m := k
  · simp
  rw [show ((m + 1 : ℕ) : ℤ) - 1 = m by omega, gaussianBinomialInt_natCast,
    gaussianBinomialInt_natCast, gaussianBinomial_one, gaussianBinomial_one]
  push_cast
  rw [← Nat.cast_choose_mul_sub, ← sub_sub, sub_add_cancel, (Nat.cast_commute _ _).eq]

section Bounds

/-- For a nonzero natural number `q`, `[e+j j]_q ≤ (e+1)^j q^(ej)`. -/
theorem gaussianBinomial_add_le_succ_pow_mul_pow {q : ℕ} (hq : q ≠ 0) (e j : ℕ) :
    gaussianBinomial q (e + j) j ≤ (e + 1) ^ j * q ^ (e * j) := by
  -- Each of the at most `(e+1)^j` terms of the iterated column recursion is at most `q^(ej)`.
  induction j generalizing e with
  | zero => simp [gaussianBinomial_zero_right]
  | succ j ih =>
    rw [← add_assoc, gaussianBinomial_add_succ_eq_sum]
    calc ∑ i ∈ range (e + 1), q ^ i * gaussianBinomial q (i + j) j
      _ ≤ ∑ _i ∈ range (e + 1), (e + 1) ^ j * q ^ (e * (j + 1)) := by
        refine sum_le_sum fun i hi ↦ ?_
        have hie : i ≤ e := Nat.lt_succ_iff.1 (mem_range.1 hi)
        calc q ^ i * gaussianBinomial q (i + j) j
          _ ≤ q ^ i * ((i + 1) ^ j * q ^ (i * j)) := Nat.mul_le_mul_left _ (ih i)
          _ = (i + 1) ^ j * q ^ (i * (j + 1)) := by ring
          _ ≤ (e + 1) ^ j * q ^ (e * (j + 1)) :=
            Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) j)
              (Nat.pow_le_pow_right (Nat.pos_of_ne_zero hq) (Nat.mul_le_mul_right _ hie))
      _ = (e + 1) ^ (j + 1) * q ^ (e * (j + 1)) := by
        rw [sum_const, card_range, smul_eq_mul, pow_succ', mul_assoc]

/-- For a natural number `q ≥ 2`, `[e+j j]_q ≤ q^(e(j+1))`. -/
theorem gaussianBinomial_add_le_pow {q : ℕ} (hq : 2 ≤ q) (e j : ℕ) :
    gaussianBinomial q (e + j) j ≤ q ^ (e * (j + 1)) := by
  -- By symmetry `[e+j j]_q = [e+j e]_q`, and in the product formula
  -- `[e+j e]_q ∏_{i<e} (q^e - q^i) = ∏_{i<e} (q^(e+j) - q^i)` each factor on the right is at
  -- most `q^(j+1)` times the corresponding factor on the left.
  rw [← gaussianBinomial_symm_add]
  have hfactor (i : ℕ) (hi : i < e) :
      (q : ℤ) ^ (e + j) - q ^ i ≤ q ^ (j + 1) * (q ^ e - q ^ i) := by
    have h1 : (q : ℤ) ^ (i + j + 1) ≤ q ^ (e + j) := pow_le_pow_right₀ (by omega) (by omega)
    have h2 : (0 : ℤ) ≤ q ^ i := by positivity
    have h3 : (0 : ℤ) ≤ (q - 2) * q ^ (e + j) := mul_nonneg (by omega) (by positivity)
    have h4 : (q : ℤ) ^ (j + 1) * (q ^ e - q ^ i) = q * q ^ (e + j) - q ^ (i + j + 1) := by ring
    rw [h4]
    nlinarith
  have hpos : (0 : ℤ) < ∏ i ∈ range e, ((q : ℤ) ^ e - q ^ i) :=
    prod_pos fun i hi ↦ sub_pos.2 (pow_lt_pow_right₀ (by omega) (mem_range.1 hi))
  have hprod := gaussianBinomial_mul_prod_pow_sub_pow (q : ℤ) (e + j) e
  have hle : ∏ i ∈ range e, ((q : ℤ) ^ (e + j) - q ^ i) ≤
      ∏ i ∈ range e, ((q : ℤ) ^ (j + 1) * (q ^ e - q ^ i)) :=
    prod_le_prod₀ (fun i hi ↦ sub_nonneg.2 (pow_le_pow_right₀ (by omega)
      (by have := mem_range.1 hi; omega))) fun i hi ↦ hfactor i (mem_range.1 hi)
  rw [prod_mul_distrib, prod_const, card_range, ← hprod] at hle
  have hcast : ((gaussianBinomial q (e + j) e : ℕ) : ℤ) = gaussianBinomial (q : ℤ) (e + j) e := by
    exact map_gaussianBinomial (Nat.castRingHom ℤ) q (e + j) e
  have : ((gaussianBinomial q (e + j) e : ℕ) : ℤ) ≤ (q : ℤ) ^ (e * (j + 1)) := by
    rw [hcast, mul_comm e, pow_mul]
    exact le_of_mul_le_mul_right hle hpos
  exact_mod_cast this

end Bounds

end TauCeti
