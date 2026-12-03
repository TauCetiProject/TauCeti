/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.Enumerative.Pentagonal.PowerSeries
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
public import TauCeti.RingTheory.QCalculus.Series
import TauCeti.RingTheory.PowerSeries.CoeffProd
import TauCeti.RingTheory.PowerSeries.Order

/-!
# Formal infinite q-Pochhammer products

For an element `a` of a commutative ring `R`, this file constructs the formal infinite
q-Pochhammer product with base `X`,

`(a; X)_∞ = ∏_{j ≥ 0} (1 - a X ^ j) ∈ R⟦X⟧`,

and its positive tail `∏_{j ≥ 1} (1 - a X ^ j)`. The factor `1 - a X ^ j` is congruent to `1`
modulo `X ^ j`, so the coefficient of `X ^ d` of the finite products is constant once all factors
with `j ≤ d` are included. Both products are defined by these stable coefficients, as coefficients
of finite products `TauCeti.qPochhammer`, so no topology on `R` is needed. In the coefficientwise
topology `PowerSeries.WithPiTopology` they are the infinite products of their factors, for every
topology on `R`.

The factor at `j = 0` is the constant `1 - a`. It is kept in the full product, so
`(1; X)_∞ = 0`, while the positive tail has constant coefficient `1` and is a unit for every `a`.
The positive tail at `a = 1` is Euler's product `∏_{j ≥ 1} (1 - X ^ j)`, which Mathlib identifies
with the pentagonal series. Families of parameters are obtained by taking `R` to be a polynomial
or Laurent-polynomial ring; the completion is in `X` only.

The positive tail is also the specialization `Q ↦ X`, `T ↦ a X` of the integral infinite product
`TauCeti.integralQPochhammer R = ∏_{i ≥ 0} (1 - Q ^ i T)` in `(R⟦Q⟧)⟦T⟧`: its coefficient of
`X ^ n` is `∑_{k ≤ n} a ^ k [Q ^ (n - k) T ^ k]`.

## Main definitions

* `TauCeti.formalQPochhammerTail a`: the positive tail `∏_{j ≥ 1} (1 - a X ^ j)`.
* `TauCeti.formalQPochhammer a`: the full product `(a; X)_∞ = ∏_{j ≥ 0} (1 - a X ^ j)`.

## Main results

* `TauCeti.coeff_formalQPochhammerTail_of_le`, `TauCeti.coeff_formalQPochhammer_of_lt`: the
  coefficient of `X ^ d` is that of every finite prefix containing the factors with `j ≤ d`.
* `TauCeti.hasProd_formalQPochhammerTail`, `TauCeti.hasProd_formalQPochhammer`: the infinite
  products in the coefficientwise topology.
* `TauCeti.isUnit_formalQPochhammerTail`: the positive tail is a unit, with constant coefficient
  `1`.
* `TauCeti.formalQPochhammer_eq_one_sub_C_mul_formalQPochhammerTail`:
  `(a; X)_∞ = (1 - a) ∏_{j ≥ 1} (1 - a X ^ j)`.
* `TauCeti.map_formalQPochhammerTail`, `TauCeti.map_formalQPochhammer`: both products commute with
  coefficientwise ring homomorphisms.
* `TauCeti.formalQPochhammerTail_one`: `∏_{j ≥ 1} (1 - X ^ j)` is Mathlib's pentagonal series.
* `TauCeti.coeff_formalQPochhammerTail_eq_sum_coeff_integralQPochhammer`: the positive tail is the
  specialization of the integral infinite product.
* `Polynomial.eval_prod_cyclotomic_eq_zero_of_dvd`: a finite product of cyclotomic polynomials
  vanishes at roots of unity of bounded order.

## References

* G. Gasper, M. Rahman, *Basic Hypergeometric Series*, 2nd ed., Encyclopedia of Mathematics and
  its Applications 96, Cambridge University Press, 2004, (1.2.7).
* I. Pak, *Partition bijections, a survey*, Ramanujan J. 12 (2006), §2.2.1.
-/

public section

open Filter Finset PowerSeries PowerSeries.WithPiTopology
open scoped Polynomial

/-- The product of `cyclotomic i R` for `1 ≤ i ≤ N` vanishes at `ζ` if its order
divides a positive integer `n ≤ N`. -/
theorem Polynomial.eval_prod_cyclotomic_eq_zero_of_dvd {R : Type*} [CommRing R]
    {ζ : R} {n N : ℕ} (hn : 0 < n) (hN : n ≤ N) (hζ : orderOf ζ ∣ n) :
    (∏ i ∈ Finset.Icc 1 N, cyclotomic i R).eval ζ = 0 := by
  have hdvd : X ^ n - 1 ∣ ∏ i ∈ Finset.Icc 1 N, cyclotomic i R := by
    rw [← prod_cyclotomic_eq_X_pow_sub_one hn R]
    exact Finset.prod_dvd_prod_of_subset _ _ _ fun i hi ↦
      Finset.mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hi, (Nat.divisor_le hi).trans hN⟩
  have hpow : ζ ^ n = 1 := orderOf_dvd_iff_pow_eq_one.mp hζ
  have hzero : (X ^ n - (1 : R[X])).eval ζ = 0 := by
    simp only [eval_sub, eval_pow, eval_X, eval_one, hpow, sub_self]
  have hev := eval_dvd (x := ζ) hdvd
  rwa [hzero, zero_dvd_iff] at hev

namespace TauCeti

variable {R S : Type*} [CommRing R] [CommRing S]

/-- The finite product `(a X; X)_N` is `∏_{1 ≤ j ≤ N} (1 - a X ^ j)`. -/
private theorem qPochhammer_C_mul_X_X (a : R) (N : ℕ) :
    qPochhammer (C a * X) X N = ∏ j ∈ range N, (1 - C a * X ^ (j + 1)) := by
  simp [qPochhammer_def, pow_succ', mul_assoc]

/-! ### The positive tail -/

/-- The **positive tail** `∏_{j ≥ 1} (1 - a X ^ j)` of the formal infinite q-Pochhammer product,
in `R⟦X⟧`. Its coefficient of `X ^ d` is that of the finite product
`(a X; X)_d = ∏_{1 ≤ j ≤ d} (1 - a X ^ j)`, and hence of every longer prefix
(`TauCeti.coeff_formalQPochhammerTail_of_le`). -/
noncomputable def formalQPochhammerTail (a : R) : R⟦X⟧ :=
  mk fun d ↦ coeff d (qPochhammer (C a * X) X d)

/-- The coefficient of `X ^ d` of `∏_{1 ≤ j ≤ N} (1 - a X ^ j)` is that of the positive tail for
every `N ≥ d`. -/
theorem coeff_formalQPochhammerTail_of_le (a : R) {d N : ℕ} (h : d ≤ N) :
    coeff d (formalQPochhammerTail a) = coeff d (qPochhammer (C a * X) X N) := by
  rw [formalQPochhammerTail, coeff_mk, qPochhammer_C_mul_X_X, qPochhammer_C_mul_X_X]
  refine (coeff_prod_one_sub_C_mul_X_pow_eq a (· + 1) (range_subset_range.2 h) fun j hj ↦ ?_).symm
  simp only [Finset.mem_sdiff, Finset.mem_range] at hj
  omega

/-- The coefficients of the finite products `∏_{j ∈ s} (1 - a X ^ (j + 1))` are eventually, as
`s` grows, those of the positive tail. -/
theorem coeff_prod_one_sub_C_mul_X_pow_succ_eventually_eq (a : R) (d : ℕ) :
    ∀ᶠ s in atTop,
      coeff d (∏ j ∈ s, (1 - C a * X ^ (j + 1))) = coeff d (formalQPochhammerTail a) := by
  filter_upwards [eventually_ge_atTop (range d)] with s hs
  rw [formalQPochhammerTail, coeff_mk, qPochhammer_C_mul_X_X]
  refine coeff_prod_one_sub_C_mul_X_pow_eq a (· + 1) hs fun j hj ↦ ?_
  simp only [Finset.mem_sdiff, Finset.mem_range] at hj
  omega

/-- The positive tail is the infinite product `∏_{j ≥ 0} (1 - a X ^ (j + 1))` in the
coefficientwise topology, for every topology on `R`. -/
theorem hasProd_formalQPochhammerTail [TopologicalSpace R] (a : R) :
    HasProd (fun j ↦ (1 - C a * X ^ (j + 1) : R⟦X⟧)) (formalQPochhammerTail a) := by
  rw [HasProd, tendsto_iff_coeff_tendsto]
  exact fun d ↦ tendsto_nhds_of_eventually_eq
    (coeff_prod_one_sub_C_mul_X_pow_succ_eventually_eq a d)

/-- The positive tail has constant coefficient `1`. -/
@[simp]
theorem constantCoeff_formalQPochhammerTail (a : R) :
    constantCoeff (formalQPochhammerTail a) = 1 := by
  simp [← coeff_zero_eq_constantCoeff_apply, formalQPochhammerTail]

/-- The positive tail is a unit of `R⟦X⟧` for every parameter `a`. -/
theorem isUnit_formalQPochhammerTail (a : R) : IsUnit (formalQPochhammerTail a) :=
  isUnit_iff_constantCoeff.2 <| by simp

/-- The coefficient of `X` in the positive tail is `-a`. -/
theorem coeff_one_formalQPochhammerTail (a : R) : coeff 1 (formalQPochhammerTail a) = -a := by
  rw [coeff_formalQPochhammerTail_of_le a le_rfl, qPochhammer_one]
  simp

/-- The coefficient of `X ^ 2` in the positive tail is `-a`. -/
theorem coeff_two_formalQPochhammerTail (a : R) : coeff 2 (formalQPochhammerTail a) = -a := by
  rw [coeff_formalQPochhammerTail_of_le a le_rfl, qPochhammer_C_mul_X_X]
  simp [prod_range_succ, sub_mul, mul_sub, coeff_X_pow, mul_assoc, mul_left_comm _ (C a)]

/-- The positive tail at `a = 0` is `1`. -/
@[simp]
theorem formalQPochhammerTail_zero : formalQPochhammerTail (0 : R) = 1 := by
  ext d
  simp [formalQPochhammerTail, coeff_one]

/-- The positive tail at `a = 1` is Euler's product `∏_{j ≥ 1} (1 - X ^ j)`, which is
`PowerSeries.pentagonalSeries` by the pentagonal number theorem. -/
theorem formalQPochhammerTail_one : formalQPochhammerTail (1 : R) = pentagonalSeries R := by
  ext d
  obtain ⟨s, hs, hs'⟩ := ((coeff_prod_one_sub_C_mul_X_pow_succ_eventually_eq (1 : R) d).and
    (coeff_prod_one_sub_X_pow_eventually_eq R d)).exists
  rw [← hs, ← hs']
  simp

/-- The positive tail commutes with coefficientwise ring homomorphisms. -/
@[simp]
theorem map_formalQPochhammerTail (f : R →+* S) (a : R) :
    map f (formalQPochhammerTail a) = formalQPochhammerTail (f a) := by
  ext d
  rw [coeff_map, formalQPochhammerTail, formalQPochhammerTail, coeff_mk, coeff_mk, ← coeff_map,
    map_qPochhammer, map_mul, map_C, map_X]

/-- The positive tail is the specialization `Q ↦ X`, `T ↦ a X` of the integral infinite product
`TauCeti.integralQPochhammer R = ∏_{i ≥ 0} (1 - Q ^ i T)` in `(R⟦Q⟧)⟦T⟧`: the coefficient of
`X ^ n` is `∑_{k ≤ n} a ^ k [Q ^ (n - k) T ^ k]`. -/
theorem coeff_formalQPochhammerTail_eq_sum_coeff_integralQPochhammer (a : R) (n : ℕ) :
    coeff n (formalQPochhammerTail a) =
      ∑ k ∈ range (n + 1), a ^ k * coeff (n - k) (coeff k (integralQPochhammer R)) := by
  have heval : (qPochhammer (Polynomial.X : (R⟦X⟧)[X]) (Polynomial.C (X : R⟦X⟧)) (n + 1)).eval
      (C a * X) = qPochhammer (C a * X) X (n + 1) := by
    simp [Polynomial.eval_qPochhammer]
  rw [coeff_formalQPochhammerTail_of_le a n.le_succ, ← heval, coeff_eval_eq_sum_range _ (by simp)]
  refine sum_congr rfl fun k hk ↦ ?_
  rw [mul_pow, ← map_pow, mul_left_comm, coeff_C_mul, coeff_mul_X_pow',
    ite_eq_left (Nat.le_of_lt_succ (mem_range.1 hk)),
    coeff_coeff_integralQPochhammer_eq_of_lt (n - k) k (N := n + 1) (by omega)]

/-! ### The full product -/

/-- The **formal infinite q-Pochhammer product** `(a; X)_∞ = ∏_{j ≥ 0} (1 - a X ^ j)` in `R⟦X⟧`,
including the constant factor `1 - a` at `j = 0`. Its coefficient of `X ^ d` is that of the finite
product `(a; X)_{d + 1} = ∏_{0 ≤ j ≤ d} (1 - a X ^ j)`, and hence of every longer prefix
(`TauCeti.coeff_formalQPochhammer_of_lt`). -/
noncomputable def formalQPochhammer (a : R) : R⟦X⟧ :=
  mk fun d ↦ coeff d (qPochhammer (C a) X (d + 1))

/-- The coefficient of `X ^ d` of `(a; X)_N = ∏_{0 ≤ j < N} (1 - a X ^ j)` is that of the full
product for every `N > d`. -/
theorem coeff_formalQPochhammer_of_lt (a : R) {d N : ℕ} (h : d < N) :
    coeff d (formalQPochhammer a) = coeff d (qPochhammer (C a) X N) := by
  rw [formalQPochhammer, coeff_mk, qPochhammer_def, qPochhammer_def]
  refine (coeff_prod_one_sub_C_mul_X_pow_eq a (fun j ↦ j) (range_subset_range.2 h)
    fun j hj ↦ ?_).symm
  simp only [Finset.mem_sdiff, Finset.mem_range] at hj
  omega

/-- The coefficients of the finite products `∏_{j ∈ s} (1 - a X ^ j)` are eventually, as `s`
grows, those of the full product. -/
theorem coeff_prod_one_sub_C_mul_X_pow_eventually_eq (a : R) (d : ℕ) :
    ∀ᶠ s in atTop, coeff d (∏ j ∈ s, (1 - C a * X ^ j)) = coeff d (formalQPochhammer a) := by
  filter_upwards [eventually_ge_atTop (range (d + 1))] with s hs
  rw [formalQPochhammer, coeff_mk, qPochhammer_def]
  refine coeff_prod_one_sub_C_mul_X_pow_eq a (fun j ↦ j) hs fun j hj ↦ ?_
  simp only [Finset.mem_sdiff, Finset.mem_range] at hj
  omega

/-- The full product is the infinite product `∏_{j ≥ 0} (1 - a X ^ j)` in the coefficientwise
topology, for every topology on `R`. -/
theorem hasProd_formalQPochhammer [TopologicalSpace R] (a : R) :
    HasProd (fun j ↦ (1 - C a * X ^ j : R⟦X⟧)) (formalQPochhammer a) := by
  rw [HasProd, tendsto_iff_coeff_tendsto]
  exact fun d ↦ tendsto_nhds_of_eventually_eq (coeff_prod_one_sub_C_mul_X_pow_eventually_eq a d)

/-- The full product is the constant factor `1 - a` times the positive tail:
`(a; X)_∞ = (1 - a) ∏_{j ≥ 1} (1 - a X ^ j)`. -/
theorem formalQPochhammer_eq_one_sub_C_mul_formalQPochhammerTail (a : R) :
    formalQPochhammer a = (1 - C a) * formalQPochhammerTail a := by
  ext d
  rw [coeff_formalQPochhammer_of_lt a d.lt_succ_self, qPochhammer_succ', ← map_one C, ← map_sub,
    coeff_C_mul, coeff_C_mul, ← coeff_formalQPochhammerTail_of_le a le_rfl]

/-- The full product has constant coefficient `1 - a`. -/
@[simp]
theorem constantCoeff_formalQPochhammer (a : R) :
    constantCoeff (formalQPochhammer a) = 1 - a := by
  simp [formalQPochhammer_eq_one_sub_C_mul_formalQPochhammerTail]

/-- The full product is a unit of `R⟦X⟧` exactly when its constant factor `1 - a` is a unit
of `R`. -/
theorem isUnit_formalQPochhammer_iff (a : R) : IsUnit (formalQPochhammer a) ↔ IsUnit (1 - a) := by
  rw [isUnit_iff_constantCoeff, constantCoeff_formalQPochhammer]

/-- The coefficient of `X` in the full product is `-a (1 - a)`. -/
theorem coeff_one_formalQPochhammer (a : R) : coeff 1 (formalQPochhammer a) = -(a * (1 - a)) := by
  rw [formalQPochhammer_eq_one_sub_C_mul_formalQPochhammerTail, ← map_one C, ← map_sub,
    coeff_C_mul, coeff_one_formalQPochhammerTail]
  ring

/-- The coefficient of `X ^ 2` in the full product is `-a (1 - a)`. -/
theorem coeff_two_formalQPochhammer (a : R) : coeff 2 (formalQPochhammer a) = -(a * (1 - a)) := by
  rw [formalQPochhammer_eq_one_sub_C_mul_formalQPochhammerTail, ← map_one C, ← map_sub,
    coeff_C_mul, coeff_two_formalQPochhammerTail]
  ring

/-- The full product at `a = 0` is `1`. -/
@[simp]
theorem formalQPochhammer_zero : formalQPochhammer (0 : R) = 1 := by
  simp [formalQPochhammer_eq_one_sub_C_mul_formalQPochhammerTail]

/-- The full product at `a = 1` vanishes, because of its factor `1 - a` at `j = 0`. -/
@[simp]
theorem formalQPochhammer_one : formalQPochhammer (1 : R) = 0 := by
  simp [formalQPochhammer_eq_one_sub_C_mul_formalQPochhammerTail]

/-- The full product commutes with coefficientwise ring homomorphisms. -/
@[simp]
theorem map_formalQPochhammer (f : R →+* S) (a : R) :
    map f (formalQPochhammer a) = formalQPochhammer (f a) := by
  simp [formalQPochhammer_eq_one_sub_C_mul_formalQPochhammerTail, map_C]

end TauCeti
