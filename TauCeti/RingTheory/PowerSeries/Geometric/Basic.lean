/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Reverse
public import Mathlib.RingTheory.PowerSeries.Derivative
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.RingTheory.PowerSeries.WellKnown
import TauCeti.Algebra.BigOperators.Finset.Range
import TauCeti.Algebra.Polynomial.Derivative

/-!
# The geometric series in `a X`

Mathlib's `PowerSeries.mk_one_mul_one_sub_eq_one` says that `∑ Xⁿ` inverts `1 - X`.  Rescaling
`X` by an element `a` of the coefficient ring turns it into the statement that the geometric
series `∑ aⁿ Xⁿ` inverts `1 - a X`, with no invertibility assumption on `a`.  This is the
one-variable factor of the generating functions of the complete homogeneous symmetric
polynomials, `∏ᵢ (1 - xᵢ X)⁻¹ = ∑ₙ hₙ Xⁿ`.

Its square `(∑ Xⁿ) ^ 2 = ∑ (n + 1) Xⁿ` inverts `(1 - X) ^ 2`. Dividing a polynomial `p` by
`(1 - X) ^ 2` therefore produces coefficients which, beyond the degree of `p`, are the values
`(n + 1) p (1) - p' (1)` of an affine function of `n`. This is the shape of the coefficients of the
Lefschetz zeta function `det (1 - t P) / (1 - t) ^ 2` of an orientation-preserving map of a closed
connected oriented surface acting by `P` on its first cohomology.

Below the degree of `p` the coefficients are no longer affine in `n`, but when `p` is
self-reciprocal of degree `N`, `X ^ N p (1 / X) = p (X)`, the coefficients in the degrees `a` and
`b` with `a + b + 2 = N` differ by the same affine function: `c_a - c_b = (a + 1) p (1) - p' (1)`.
For the Lefschetz zeta function of a surface map of degree one, whose numerator
`det (1 - t P)` is self-reciprocal of degree `2 g`, this relates the coefficients in the degrees
`a` and `2 g - 2 - a`.

More generally, dividing by a denominator `1 - B` for an arbitrary series `B` turns the identity
`C * (1 - B) = A` into the renewal recurrence `cₙ = aₙ + ∑_{i + j = n} cᵢ bⱼ` for the
coefficients of `C`.

## Main results

* `TauCeti.powerSeries_mk_pow_mul_one_sub_C_mul_X_eq_one`:
  `(∑ aⁿ Xⁿ) * (1 - a X) = 1`.
* `PowerSeries.inv_one_sub_C_mul_X_eq_mk_pow`: over a field, `(1 - a X)⁻¹ = ∑ aⁿ Xⁿ`.
* `PowerSeries.one_sub_C_mul_X_mul_inv`, `PowerSeries.one_sub_X_mul_inv`: over a field,
  `(1 - a X) (1 - a X)⁻¹ = 1` and `(1 - X) (1 - X)⁻¹ = 1`.
* `PowerSeries.X_mul_derivative_one_sub_C_mul_X`: the logarithmic derivative of `1 - x X`,
  `X (1 - x X)' = (1 - x X) ∑_{n ≥ 1} (-xⁿ) Xⁿ`.
* `TauCeti.powerSeries_prod_mk_pow_mul_prod_one_sub_C_mul_X_eq_one`: over a commutative ring,
  `(∏ᵢ ∑ aᵢⁿ Xⁿ) * ∏ᵢ (1 - aᵢ X) = 1` for a finite family `a`.
* `TauCeti.powerSeries_eq_mk_pow_mul_mk_pow_of_mul_eq_one`: an inverse of `(1 - a X) * (1 - b X)`
  is `(∑ aⁿ Xⁿ) * (∑ bⁿ Xⁿ)`.
* `TauCeti.powerSeries_X_mul_derivative_mk_pow`: the logarithmic derivative of the geometric
  series, `X g' = g · a X g` for `g = ∑ aⁿ Xⁿ`.
* `TauCeti.powerSeries_one_sub_C_mul_X_mul_mk_sum_smul_pow`,
  `TauCeti.powerSeries_mk_sum_smul_pow_mul_one_sub_C_mul_X`: for scalars `c k` in a commutative
  ring `R` and an element `a` of an `R`-algebra, multiplying the series with coefficients
  `∑ k ∈ range (m + 1), c k • a ^ (m - k)` by `1 - a X`, on either side, gives `∑ c k Xᵏ`.
  This series is the product of `∑ c k Xᵏ` with the geometric series `∑ aⁿ Xⁿ`.
* `PowerSeries.map_mk_one`: a ring homomorphism maps the geometric series `∑ Xⁿ` to the
  geometric series.
* `PowerSeries.coeff_eq_add_sum_antidiagonal_of_mul_one_sub_eq`: the renewal recurrence: if
  `C * (1 - B) = A`, then `cₙ = aₙ + ∑_{i + j = n} cᵢ bⱼ`.
* `PowerSeries.mk_one_sq`: `(∑ Xⁿ) ^ 2 = ∑ (n + 1) Xⁿ`.
* `PowerSeries.mk_pow_pow_succ`: `(∑ cⁿ Xⁿ) ^ (m + 1) = ∑ (m + n).choose m cⁿ Xⁿ`, over a
  commutative ring.
* `Polynomial.coeff_coe_mul_mk_one_sq_eq_sum_range`: the `a`-th coefficient of `p / (1 - X) ^ 2`
  is `∑ pᵢ (a + 1 - i)₊`.
* `Polynomial.coeff_coe_mul_mk_one_sq`: the `a`-th coefficient of `p / (1 - X) ^ 2` is
  `(a + 1) p (1) - p' (1)` once `p` has degree at most `a + 1`.
* `Polynomial.coeff_coe_mul_mk_one_sq_sub_coeff_coe_mul_mk_one_sq_of_reflect_eq`: for `p`
  self-reciprocal of degree `a + b + 2`, the coefficients of `p / (1 - X) ^ 2` in the degrees `a`
  and `b` differ by `(a + 1) p (1) - p' (1)`.
-/

public section

namespace TauCeti

/-- **The geometric series in `a X`**: `∑ aⁿ Xⁿ` is a multiplicative inverse of `1 - a X`, for
every element `a` of the coefficient ring. -/
theorem powerSeries_mk_pow_mul_one_sub_C_mul_X_eq_one {R : Type*} [Ring R] (a : R) :
    PowerSeries.mk (fun n => a ^ n) *
        (1 - PowerSeries.C a * PowerSeries.X) = 1 := by
  rw [mul_sub, mul_one, ← mul_assoc, PowerSeries.ext_iff]
  intro n
  cases n with
  | zero => simp
  | succ n => simp [pow_succ]

/-- **The geometric series in `a X`** over a field: the inverse of `1 - a X` is `∑ aⁿ Xⁿ`. -/
theorem _root_.PowerSeries.inv_one_sub_C_mul_X_eq_mk_pow {K : Type*} [Field K] (a : K) :
    (1 - PowerSeries.C a * PowerSeries.X)⁻¹ = PowerSeries.mk (a ^ ·) :=
  (PowerSeries.inv_eq_iff_mul_eq_one (by simp)).mpr
    (powerSeries_mk_pow_mul_one_sub_C_mul_X_eq_one a)

/-- Over a field, `1 - a X` is invertible: `(1 - a X) (1 - a X)⁻¹ = 1`. -/
theorem _root_.PowerSeries.one_sub_C_mul_X_mul_inv {K : Type*} [Field K] (a : K) :
    (1 - PowerSeries.C a * PowerSeries.X) * (1 - PowerSeries.C a * PowerSeries.X)⁻¹ = 1 :=
  PowerSeries.mul_inv_cancel _ (by simp)

/-- Over a field, `1 - X` is invertible: `(1 - X) (1 - X)⁻¹ = 1`. -/
theorem _root_.PowerSeries.one_sub_X_mul_inv {K : Type*} [Field K] :
    (1 - PowerSeries.X : PowerSeries K) * (1 - PowerSeries.X)⁻¹ = 1 :=
  PowerSeries.mul_inv_cancel _ (by simp)

open PowerSeries in
/-- The logarithmic derivative of `1 - x X`: `X (1 - x X)' = (1 - x X) ∑_{n ≥ 1} (-xⁿ) Xⁿ`. -/
theorem _root_.PowerSeries.X_mul_derivative_one_sub_C_mul_X {R : Type*} [CommRing R] (x : R) :
    X * d⁄dX (1 - C x * X) = (1 - C x * X) * mk fun n ↦ if n = 0 then 0 else -x ^ n := by
  have hinv : (1 - C x * X) * (mk fun n ↦ x ^ n) = 1 := by
    rw [mul_comm]
    exact powerSeries_mk_pow_mul_one_sub_C_mul_X_eq_one x
  have hN : (mk fun n ↦ if n = 0 then 0 else -x ^ n) = 1 - mk fun n ↦ x ^ n := by
    ext n
    cases n <;> simp
  rw [hN, mul_sub, mul_one, hinv]
  rw [map_sub, Derivation.map_one_eq_zero, derivative_C_mul_X]
  ring

/-- **Inverting a finite product of linear factors.** Over a commutative ring, the product of the
geometric series `∑ aᵢⁿ Xⁿ` over a finite set `s` is a multiplicative inverse of
`∏ i ∈ s, (1 - aᵢ X)`. -/
theorem powerSeries_prod_mk_pow_mul_prod_one_sub_C_mul_X_eq_one {ι R : Type*} [CommRing R]
    (s : Finset ι) (a : ι → R) :
    (∏ i ∈ s, PowerSeries.mk fun n => a i ^ n) *
        ∏ i ∈ s, (1 - PowerSeries.C (a i) * PowerSeries.X) = 1 := by
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one fun i _ => powerSeries_mk_pow_mul_one_sub_C_mul_X_eq_one (a i)

/-- **Inverting a product of two linear factors.** A power series `f` with
`f * ((1 - a X) * (1 - b X)) = 1` is the product `(∑ aⁿ Xⁿ) * (∑ bⁿ Xⁿ)` of the two geometric
series; its `n`-th coefficient is therefore `∑_{i + j = n} aⁱ bʲ`. -/
theorem powerSeries_eq_mk_pow_mul_mk_pow_of_mul_eq_one {R : Type*} [CommRing R]
    {f : PowerSeries R} {a b : R}
    (h : f * ((1 - PowerSeries.C a * PowerSeries.X) * (1 - PowerSeries.C b * PowerSeries.X)) = 1) :
    f = PowerSeries.mk (fun n => a ^ n) * PowerSeries.mk (fun n => b ^ n) := by
  have hab : PowerSeries.mk (fun n => a ^ n) * PowerSeries.mk (fun n => b ^ n) *
      ((1 - PowerSeries.C a * PowerSeries.X) * (1 - PowerSeries.C b * PowerSeries.X)) = 1 := by
    rw [mul_mul_mul_comm, powerSeries_mk_pow_mul_one_sub_C_mul_X_eq_one,
      powerSeries_mk_pow_mul_one_sub_C_mul_X_eq_one, one_mul]
  exact left_inv_eq_right_inv h ((mul_comm _ _).trans hab)

/-- **The logarithmic derivative of the geometric series** `g = ∑ aⁿ Xⁿ = (1 - a X)⁻¹`:
`X g' = g · a X g`, that is `X g' / g = a X / (1 - a X)`. -/
theorem powerSeries_X_mul_derivative_mk_pow {R : Type*} [CommSemiring R] (a : R) :
    PowerSeries.X * PowerSeries.derivative (R := R) (PowerSeries.mk fun n => a ^ n) =
      (PowerSeries.mk fun n => a ^ n) *
        (PowerSeries.C a * PowerSeries.X * PowerSeries.mk fun n => a ^ n) := by
  set g : PowerSeries R := PowerSeries.mk fun n => a ^ n
  -- Pull the factor `X` of the right side to the front, as on the left side, so that
  -- `PowerSeries.coeff_succ_X_mul` strips it from both sides at once; the remaining factor
  -- `C a * (g * g)` then has its coefficients given by `PowerSeries.coeff_C_mul` and
  -- `PowerSeries.coeff_mul`.
  rw [show g * (PowerSeries.C a * PowerSeries.X * g) = PowerSeries.X * (PowerSeries.C a * (g * g))
    by ring]
  -- Both sides have `(m + 1)`-th coefficient `(m + 1) aᵐ⁺¹`: the `m`-th coefficient of `g²` is a
  -- sum of `m + 1` copies of `aᵐ`.
  ext (_ | m)
  · simp
  · rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_derivative, PowerSeries.coeff_mul]
    simp only [g, PowerSeries.coeff_mk]
    rw [Finset.sum_congr rfl fun x hx => by rw [← pow_add, Finset.mem_antidiagonal.1 hx],
      Finset.sum_const, Finset.Nat.card_antidiagonal, nsmul_eq_mul]
    push_cast
    ring

/-- **Convolution with the geometric series.** For scalars `c k` and an element `a` of an
algebra, the series with coefficients `∑ k ∈ range (m + 1), c k • a ^ (m - k)` is carried by
`1 - a X`, multiplying on the left, to the series `∑ c k Xᵏ`. -/
theorem powerSeries_one_sub_C_mul_X_mul_mk_sum_smul_pow {R A : Type*} [CommSemiring R] [Ring A]
    [Algebra R A] (c : ℕ → R) (a : A) :
    (1 - PowerSeries.C a * PowerSeries.X) *
        PowerSeries.mk (fun m ↦ ∑ k ∈ Finset.range (m + 1), c k • a ^ (m - k)) =
      PowerSeries.map (algebraMap R A) (PowerSeries.mk c) := by
  ext (_ | m)
  · simp [Algebra.algebraMap_eq_smul_one]
  · simp [sub_mul, mul_assoc, PowerSeries.coeff_succ_X_mul, sum_range_succ_smul_pow_sub,
      Algebra.algebraMap_eq_smul_one]

/-- **Convolution with the geometric series.** For scalars `c k` and an element `a` of an
algebra, the series with coefficients `∑ k ∈ range (m + 1), c k • a ^ (m - k)` is carried by
`1 - a X`, multiplying on the right, to the series `∑ c k Xᵏ`. -/
theorem powerSeries_mk_sum_smul_pow_mul_one_sub_C_mul_X {R A : Type*} [CommSemiring R] [Ring A]
    [Algebra R A] (c : ℕ → R) (a : A) :
    PowerSeries.mk (fun m ↦ ∑ k ∈ Finset.range (m + 1), c k • a ^ (m - k)) *
        (1 - PowerSeries.C a * PowerSeries.X) =
      PowerSeries.map (algebraMap R A) (PowerSeries.mk c) := by
  ext (_ | m)
  · simp [Algebra.algebraMap_eq_smul_one]
  · simp [mul_sub, ← mul_assoc, PowerSeries.coeff_succ_mul_X, sum_range_succ_smul_pow_sub',
      Algebra.algebraMap_eq_smul_one]

/-- A ring homomorphism maps the geometric series `∑ Xⁿ` to the geometric series. -/
@[simp]
theorem _root_.PowerSeries.map_mk_one {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S) :
    PowerSeries.map f (PowerSeries.mk 1) = PowerSeries.mk 1 := by
  ext n
  simp

/-- **Renewal recurrence.** If `C * (1 - B) = A`, then `cₙ = aₙ + ∑_{i + j = n} cᵢ bⱼ`. -/
theorem _root_.PowerSeries.coeff_eq_add_sum_antidiagonal_of_mul_one_sub_eq {R : Type*} [Ring R]
    {A B C : PowerSeries R} (hC : C * (1 - B) = A) (n : ℕ) :
    PowerSeries.coeff n C = PowerSeries.coeff n A +
      ∑ p ∈ Finset.antidiagonal n, PowerSeries.coeff p.1 C * PowerSeries.coeff p.2 B := by
  rw [← PowerSeries.coeff_mul, ← map_add, ← hC, mul_sub, mul_one, sub_add_cancel]

/-- The square of the geometric series: `(∑ Xⁿ) ^ 2 = ∑ (n + 1) Xⁿ`. -/
theorem _root_.PowerSeries.mk_one_sq (R : Type*) [CommRing R] :
    (PowerSeries.mk 1 : PowerSeries R) ^ 2 = PowerSeries.mk fun n ↦ (n + 1 : R) := by
  rw [← one_add_one_eq_two, PowerSeries.mk_one_pow_eq_mk_choose_add]
  ext n
  simp [add_comm]

/-- The powers of the geometric series in `c X`: `(∑ cⁿ Xⁿ) ^ (m + 1) = ∑ (m + n).choose m cⁿ Xⁿ`,
the expansion of `(1 - c X)⁻⁽ᵐ⁺¹⁾`. -/
theorem _root_.PowerSeries.mk_pow_pow_succ {R : Type*} [CommRing R] (c : R) (m : ℕ) :
    PowerSeries.mk (c ^ ·) ^ (m + 1) =
      PowerSeries.mk fun n ↦ ((m + n).choose m : R) * c ^ n := by
  have h := congrArg (PowerSeries.rescale c) (PowerSeries.mk_one_pow_eq_mk_choose_add R m)
  simpa [PowerSeries.rescale_mk, mul_comm] using h

open Polynomial in
/-- The `a`-th coefficient of `p / (1 - X) ^ 2 = p * (∑ Xⁿ) ^ 2` is `∑ pᵢ (a + 1 - i)₊`, the sum
taken over the degrees `i < n` for any `n > a`. -/
theorem _root_.Polynomial.coeff_coe_mul_mk_one_sq_eq_sum_range {R : Type*} [CommRing R] (p : R[X])
    {a n : ℕ} (ha : a < n) :
    PowerSeries.coeff a ((p : PowerSeries R) * PowerSeries.mk 1 ^ 2) =
      ∑ i ∈ Finset.range n, p.coeff i * ((a + 1 - i : ℕ) : R) := by
  rw [PowerSeries.mk_one_sq, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  -- The weight `(a + 1 - i)₊` vanishes in the degrees `a < i < n`.
  rw [← Finset.sum_subset (Finset.range_subset_range.2 ha) fun i _ hi ↦ by
    rw [Finset.mem_range, not_lt] at hi
    simp [Nat.sub_eq_zero_of_le hi]]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  simp [Nat.succ_sub (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))]

open Polynomial in
/-- The `a`-th coefficient of `p / (1 - X) ^ 2 = p * (∑ Xⁿ) ^ 2` is `(a + 1) p (1) - p' (1)`
whenever the polynomial `p` has degree at most `a + 1`. -/
theorem _root_.Polynomial.coeff_coe_mul_mk_one_sq {R : Type*} [CommRing R] (p : R[X]) {a : ℕ}
    (hp : p.natDegree ≤ a + 1) :
    PowerSeries.coeff a ((p : PowerSeries R) * PowerSeries.mk 1 ^ 2) =
      (a + 1) * p.eval 1 - p.derivative.eval 1 := by
  rw [p.coeff_coe_mul_mk_one_sq_eq_sum_range (n := a + 2) (by omega), mul_comm (_ + 1),
    ← sum_range_coeff_mul_sub_natCast (by omega : p.natDegree < a + 2)]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [Nat.cast_sub (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))]
  push_cast
  ring

open Polynomial in
/-- **Reflected coefficients of `p / (1 - X) ^ 2`.** If the polynomial `p` is self-reciprocal of
degree `a + b + 2`, that is `X ^ (a + b + 2) p (1 / X) = p (X)`, then the coefficients of
`p / (1 - X) ^ 2 = p * (∑ Xⁿ) ^ 2` in the degrees `a` and `b` differ by
`(a + 1) p (1) - p' (1)`. -/
theorem _root_.Polynomial.coeff_coe_mul_mk_one_sq_sub_coeff_coe_mul_mk_one_sq_of_reflect_eq
    {R : Type*} [CommRing R] {p : R[X]} {a b : ℕ} (hp : p.natDegree ≤ a + b + 2)
    (h : p.reflect (a + b + 2) = p) :
    PowerSeries.coeff a ((p : PowerSeries R) * PowerSeries.mk 1 ^ 2) -
        PowerSeries.coeff b ((p : PowerSeries R) * PowerSeries.mk 1 ^ 2) =
      (a + 1) * p.eval 1 - p.derivative.eval 1 := by
  set N := a + b + 2
  -- Write both coefficients as sums over the degrees `i ≤ N`, and reflect the second one by
  -- `i ↦ N - i`, which keeps the coefficients of `p`. The weights become `(a + 1 - i)₊` and
  -- `(i - (a + 1))₊`, whose difference is `a + 1 - i`.
  rw [p.coeff_coe_mul_mk_one_sq_eq_sum_range (n := N + 1) (by omega),
    p.coeff_coe_mul_mk_one_sq_eq_sum_range (n := N + 1) (by omega),
    ← Finset.sum_range_reflect (fun i ↦ p.coeff i * ((b + 1 - i : ℕ) : R)) (N + 1),
    ← Finset.sum_sub_distrib, mul_comm (_ + 1),
    ← sum_range_coeff_mul_sub_natCast (Nat.lt_succ_of_le hp)]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi : i ≤ N := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  have hc : p.coeff (N + 1 - 1 - i) = p.coeff i := by
    conv_rhs => rw [← h]
    rw [coeff_reflect, revAt_le hi, Nat.add_sub_cancel]
  rw [hc, ← mul_sub]
  congr 1
  rcases le_total i (a + 1) with hia | hia
  · rw [Nat.cast_sub hia, Nat.sub_eq_zero_of_le (by omega)]
    push_cast
    ring
  · rw [Nat.sub_eq_zero_of_le hia, show b + 1 - (N + 1 - 1 - i) = i - (a + 1) by omega,
      Nat.cast_sub hia]
    push_cast
    ring

end TauCeti
