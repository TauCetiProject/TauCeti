/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.PowerSeries.Polylog
public import TauCeti.RingTheory.QCalculus.Plethystic.Logarithm
import TauCeti.Data.PNat.Basic

/-!
# Sums of polylogarithms of monomials

Let `f = ∑ f_n t ^ n` be a power series in any set of variables over a commutative `ℚ`-algebra, and
let `s` be an integer. This file defines the power series

`∑ (n ≠ 0), f_n Li_s(t ^ n) = ∑ (n ≠ 0), ∑ (r ≥ 1), f_n t ^ (r n) / r ^ s`,

where `Li_s(x) = ∑ (r ≥ 1), x ^ r / r ^ s`. It is the weighted sum `MvPowerSeries.adamsSum` for the
trivial action on the coefficients. Sums of this kind with `s = 2` and `s = 1` describe the
singular and the constant term of the logarithm of an admissible power series at a root of unity.

## Main definitions

* `MvPowerSeries.polylogSum s`: the additive map `f ↦ ∑ (n ≠ 0), f_n Li_s(t ^ n)`.

## Main results

* `MvPowerSeries.coeff_polylogSum`, `MvPowerSeries.coeff_expand_polylogSum`: its coefficients, and
  those after the substitution `t i ↦ t i ^ m`.
* `MvPowerSeries.polylogSum_eq_polylogSum_iff`: the sum determines every `f_n` with `n ≠ 0`.
* `MvPowerSeries.polylogSum_monomial`, `MvPowerSeries.polylogSum_one_monomial`: the values at a
  monomial `c t ^ k`, which are `c Li_s(t ^ k)`, and `-c log (1 - t ^ k)` for `s = 1`.
-/

public section

open Finset TauCeti
open ArithmeticFunction hiding map_zero

namespace MvPowerSeries

variable {σ K K' : Type*} [CommRing K] [Algebra ℚ K] [CommRing K'] [Algebra ℚ K']

/-- The weights `r ^ (1 - s)`, for which `adamsSum` has the coefficients `r ^ (-s)`. -/
private noncomputable def polylogWeight (s : ℤ) : ArithmeticFunction ℚ :=
  ⟨fun r ↦ if r = 0 then 0 else (r : ℚ) ^ (1 - s), ite_eq_left rfl⟩

/-- The power series `∑ (n ≠ 0), f_n Li_s(t ^ n)` attached to `f = ∑ f_n t ^ n`, where
`Li_s(x) = ∑ (r ≥ 1), x ^ r / r ^ s`. The constant term of `f` is not used. -/
noncomputable def polylogSum (s : ℤ) : MvPowerSeries σ K →+ MvPowerSeries σ K :=
  adamsSum 1 (polylogWeight s)

private theorem polylogWeight_div (s : ℤ) {r : ℕ} (hr : r ≠ 0) :
    polylogWeight s r / r = (r : ℚ) ^ (-s) := by
  have hr' : (r : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hr
  rw [polylogWeight, coe_mk, ite_eq_right hr, sub_eq_neg_add, zpow_add_one₀ hr',
    mul_div_cancel_right₀ _ hr']

/-- The coefficients of `∑ f_n Li_s(t ^ n)`. The coefficient at `t ^ n` of the series
`adamsExpand 1 r f`, which is `f` with every variable replaced by its `r`-th power, is `f_{n / r}`
if `r` divides `n`, and `0` otherwise. -/
theorem coeff_polylogSum (s : ℤ) (f : MvPowerSeries σ K) (n : σ →₀ ℕ) :
    coeff n (polylogSum s f) = ∑ r ∈ n.degree.divisors,
      (r : ℚ) ^ (-s) • coeff n (adamsExpand 1 r.toPNat' f) := by
  rw [polylogSum, coeff_adamsSum]
  exact sum_congr rfl fun r hr ↦ by rw [polylogWeight_div s (Nat.pos_of_mem_divisors hr).ne']

@[simp]
theorem constantCoeff_polylogSum (s : ℤ) (f : MvPowerSeries σ K) :
    constantCoeff (polylogSum s f) = 0 :=
  constantCoeff_adamsSum _ _ _

/-- Sums of polylogarithms commute with coefficient homomorphisms. -/
theorem map_polylogSum (φ : K →+* K') (s : ℤ) (f : MvPowerSeries σ K) :
    map φ (polylogSum s f) = polylogSum s (map φ f) :=
  map_adamsSum (by simp) _ _

/-- The sum `∑ (n ≠ 0), f_n Li_s(t ^ n)` determines the coefficients `f_n` with `n ≠ 0`. -/
theorem polylogSum_eq_polylogSum_iff {s : ℤ} {f g : MvPowerSeries σ K} :
    polylogSum s f = polylogSum s g ↔ ∀ n ≠ 0, coeff n f = coeff n g :=
  adamsSum_eq_adamsSum_iff 1 (by simp [polylogWeight])

/-- The coefficients of `∑ f_n Li_s(t ^ (m n))`: only the terms with `m ∣ r` of the sum for
`∑ f_n Li_s(t ^ n)` occur, multiplied by `m ^ s`. -/
theorem coeff_expand_polylogSum (s : ℤ) (f : MvPowerSeries σ K) {m : ℕ} (hm : m ≠ 0)
    (n : σ →₀ ℕ) :
    coeff n (expand m hm (polylogSum s f)) = (m : ℚ) ^ s • ∑ r ∈ n.degree.divisors with m ∣ r,
      (r : ℚ) ^ (-s) • coeff n (adamsExpand 1 r.toPNat' f) := by
  lift m to ℕ+ using Nat.pos_of_ne_zero hm
  rw [← adamsExpand_one_left, polylogSum, coeff_adamsExpand_adamsSum, smul_sum]
  refine sum_congr rfl fun r hr ↦ ?_
  obtain ⟨hr, c, rfl⟩ := mem_filter.1 hr
  have hc : c ≠ 0 := right_ne_zero_of_mul (Nat.pos_of_mem_divisors hr).ne'
  rw [Nat.mul_div_cancel_left _ m.pos, polylogWeight_div s hc,
    smul_smul, Nat.cast_mul, mul_zpow, ← mul_assoc, ← zpow_add₀ (Nat.cast_ne_zero.2 hm),
    add_neg_cancel, zpow_zero, one_mul]

/-- For a monomial `f = c t ^ k` the sum has one term, `c Li_s(t ^ k)`. -/
theorem polylogSum_monomial (s : ℤ) {k : σ →₀ ℕ} (hk : k ≠ 0) (c : K) :
    polylogSum s (monomial k c) =
      C c * (rationalPolylogSeries s).subst (monomial k (1 : K)) := by
  classical
  have h0 : constantCoeff (monomial k (1 : K)) = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_monomial_ne hk.symm]
  ext n
  rw [coeff_polylogSum, coeff_C_mul, PowerSeries.coeff_subst_eq_sum_range_degree h0, mul_sum]
  refine (sum_congr rfl fun r hr ↦ ?_).trans (sum_subset (fun r hr ↦ mem_range.2
    (Nat.lt_succ_of_le (Nat.divisor_le hr))) fun r _ hr ↦ ?_)
  · have h := Nat.pos_of_mem_divisors hr
    rw [adamsExpand_monomial, PNat.toPNat'_coe h, monomial_pow, coeff_rationalPolylogSeries,
      ite_eq_right h.ne', one_pow, mul_smul_comm, ← coeff_C_mul, ← monomial_zero_eq_C_apply,
      monomial_mul_monomial]
    simp
  · rcases eq_or_ne r 0 with rfl | h0
    · simp
    rw [monomial_pow, coeff_monomial, ite_eq_right, smul_zero, mul_zero]
    rintro rfl
    exact hr (Nat.mem_divisors.2
      ⟨by simp, mt (Finsupp.degree_eq_zero_iff _).1 (by simp [h0, hk])⟩)

/-- In weight `1`, the sum for a monomial `c t ^ k` is `-c log (1 - t ^ k)`. -/
theorem polylogSum_one_monomial {k : σ →₀ ℕ} (hk : k ≠ 0) (c : K) :
    polylogSum 1 (monomial k c) = -(C c * logOf (1 - monomial k (1 : K))) := by
  classical
  have h0 : constantCoeff (monomial k (1 : K)) = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_monomial_ne hk.symm]
  have h := subst_rationalPolylogSeries_one_one_sub (f := 1 - monomial k (1 : K)) (by simp [h0])
  rw [sub_sub_cancel] at h
  rw [polylogSum_monomial 1 hk, h, mul_neg]

end MvPowerSeries
