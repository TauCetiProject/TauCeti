/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.Enumerative.Pentagonal.PowerSeries
public import Mathlib.RingTheory.PowerSeries.Expand
public import TauCeti.RingTheory.PowerSeries.Jet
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
* `TauCeti.hasProd_ite_lt_one_sub_C_mul_X_pow`: the finite product `(a X; X)_o` as an infinite
  product with factors `1` from index `o` on.
* `TauCeti.qPochhammer_X_X_mul_invOfUnit`: `(X; X)_n` times its formal inverse is `1`.
* `TauCeti.isUnit_formalQPochhammerTail`: the positive tail is a unit, with constant coefficient
  `1`.
* `TauCeti.formalQPochhammer_eq_one_sub_C_mul_formalQPochhammerTail`:
  `(a; X)_∞ = (1 - a) ∏_{j ≥ 1} (1 - a X ^ j)`.
* `TauCeti.map_formalQPochhammerTail`, `TauCeti.map_formalQPochhammer`: both products commute with
  coefficientwise ring homomorphisms.
* `TauCeti.formalQPochhammerTail_one`: `∏_{j ≥ 1} (1 - X ^ j)` is Mathlib's pentagonal series.
* `TauCeti.formalQPochhammerTail_mul_formalQPochhammerTail_neg`: the tails at `a` and `-a` multiply
  to the tail at `a ^ 2` in `X ^ 2`.
* `TauCeti.coeff_formalQPochhammerTail_eq_sum_coeff_integralQPochhammer`: the positive tail is the
  specialization of the integral infinite product.

## References

* G. Gasper, M. Rahman, *Basic Hypergeometric Series*, 2nd ed., Encyclopedia of Mathematics and
  its Applications 96, Cambridge University Press, 2004, (1.2.7).
* I. Pak, *Partition bijections, a survey*, Ramanujan J. 12 (2006), §2.2.1.
-/

public section

open Filter Finset PowerSeries PowerSeries.WithPiTopology
open scoped Polynomial

namespace TauCeti

variable {R S : Type*} [CommRing R] [CommRing S]

/-- The finite product `(a X; X)_N` is `∏_{1 ≤ j ≤ N} (1 - a X ^ j)`. -/
private theorem qPochhammer_C_mul_X_X (a : R) (N : ℕ) :
    qPochhammer (C a * X) X N = ∏ j ∈ range N, (1 - C a * X ^ (j + 1)) := by
  simp [qPochhammer_def, pow_succ', mul_assoc]

/-! ### Finite products -/

/-- The finite product `(X; X)_n` times its formal inverse `PowerSeries.invOfUnit` is `1`. -/
theorem qPochhammer_X_X_mul_invOfUnit (n : ℕ) :
    qPochhammer (X : R⟦X⟧) X n * (qPochhammer X X n).invOfUnit 1 = 1 :=
  mul_invOfUnit _ _ (by simp)

/-- The finite product `(a X; X)_o` as a product over `ℕ` with factors `1` from index `o` on, in
the coefficientwise topology, for every topology on `R`. -/
theorem hasProd_ite_lt_one_sub_C_mul_X_pow [TopologicalSpace R] (a : R) (o : ℕ) :
    HasProd (fun i ↦ if i < o then 1 - C a * X ^ (i + 1) else 1) (qPochhammer (C a * X) X o) := by
  convert hasProd_prod_of_ne_finset_one (L := .unconditional ℕ) (s := range o)
    (f := fun i ↦ if i < o then 1 - C a * X ^ (i + 1) else 1)
    fun i hi ↦ ite_eq_right (show ¬i < o by simpa using hi) using 1
  rw [qPochhammer_C_mul_X_X]
  exact prod_congr rfl fun i hi ↦ (ite_eq_left (by simpa using hi)).symm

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

/-- The positive tails at `a` and at `-a` multiply to the positive tail at `a ^ 2` with `X`
replaced by `X ^ 2`:
`∏_{j ≥ 1} (1 - a X ^ j) · ∏_{j ≥ 1} (1 + a X ^ j) = ∏_{j ≥ 1} (1 - a ^ 2 X ^ (2 j))`. -/
theorem formalQPochhammerTail_mul_formalQPochhammerTail_neg (a : R) :
    formalQPochhammerTail a * formalQPochhammerTail (-a) =
      expand 2 two_ne_zero (formalQPochhammerTail (a ^ 2)) := by
  let : TopologicalSpace R := ⊥
  have : DiscreteTopology R := ⟨rfl⟩
  refine ((hasProd_formalQPochhammerTail a).mul (hasProd_formalQPochhammerTail (-a))).unique ?_
  -- Factorwise, `(1 - a X ^ j) (1 + a X ^ j)` is the expansion of `1 - a ^ 2 X ^ j`.
  have hfac (j : ℕ) : (1 - C a * X ^ (j + 1)) * (1 - C (-a) * X ^ (j + 1)) =
      expand 2 two_ne_zero (1 - C (a ^ 2) * X ^ (j + 1) : R⟦X⟧) := by
    simp only [map_sub, map_one, map_mul, expand_C, map_pow, expand_X, map_neg, ← pow_mul]
    ring
  simp_rw [hfac]
  have h := hasProd_formalQPochhammerTail (a ^ 2)
  rw [HasProd, tendsto_iff_coeff_tendsto] at h ⊢
  intro d
  simp_rw [← map_prod, coeff_expand]
  split_ifs
  · exact h (d / 2)
  · exact tendsto_const_nhds

/-- The `D`-jet of Euler's pentagonal series agrees with the jet of the length-`D` self
q-Pochhammer product at `X`. -/
theorem jet_pentagonalSeries_eq_jet_qPochhammer_self (D : ℕ) :
    jet R D (pentagonalSeries R) = jet R D (qPochhammer X X D) := by
  apply jet_eq_jet_iff.mpr
  intro d hd
  rw [← formalQPochhammerTail_one]
  simpa only [map_one, one_mul] using coeff_formalQPochhammerTail_of_le (1 : R) hd.le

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
