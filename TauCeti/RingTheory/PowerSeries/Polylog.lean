/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Rat
public import Mathlib.RingTheory.PowerSeries.Inverse
public import TauCeti.RingTheory.PowerSeries.Log.Basic

import TauCeti.RingTheory.PowerSeries.Derivative
import TauCeti.RingTheory.PowerSeries.Geometric.Basic

/-!
# The rational polylogarithm series

For an integer `k`, `TauCeti.rationalPolylogSeries k` is the power series

`q_k = ∑_{n ≥ 1} Xⁿ / nᵏ`

with rational coefficients. A polylogarithm `Li_k` given near `0` by its Taylor series, complex
or `p`-adic, has as coefficients the images of those of `q_k` in a field of characteristic zero.
The identities proved here are coefficientwise, need no convergence hypothesis, and pass to every
`ℚ`-algebra through `PowerSeries.map`; this is how the complex and the `p`-adic polylogarithm
series are compared.

In every integer weight, including `k ≤ 0`, the series satisfies the differential recursion
`X q_k' = q_{k-1}`, and it is the unique series with zero constant term doing so. In low weight
it has the closed forms `q_0 = X / (1 - X)`, `q_{-1} = X / (1 - X)²` and `q_1 = -log (1 - X)`,
the last with Mathlib's formal logarithm `PowerSeries.logOf`.

A power series `w` in several variables without constant term, over a commutative `ℚ`-algebra, can
be substituted into `q_k`. The composites satisfy `w ∂ᵢ (q_k(w)) = q_{k-1}(w) ∂ᵢ w`, and
`q_1(1 - f) = -log f` for `f` with constant coefficient `1`.

## Main definitions

* `TauCeti.rationalPolylogSeries`: the series `q_k = ∑_{n ≥ 1} Xⁿ / nᵏ` in `ℚ⟦X⟧`.

## Main results

* `TauCeti.coeff_rationalPolylogSeries`: its coefficients are `0` at `n = 0` and `n ^ (-k)` for
  `n ≥ 1`.
* `TauCeti.coeff_map_rationalPolylogSeries`: in a division ring of characteristic zero the
  coefficients of the image are `(n : F) ^ (-k)`.
* `TauCeti.map_map_rationalPolylogSeries`: ring homomorphisms between `ℚ`-algebras commute with the
  coefficient map.
* `TauCeti.X_mul_derivative_rationalPolylogSeries`: the recursion `X q_k' = q_{k-1}`.
* `TauCeti.eq_rationalPolylogSeries_iff`: `q_k` is the unique series with zero constant term and
  `X f' = q_{k-1}`.
* `TauCeti.rationalPolylogSeries_zero`, `TauCeti.rationalPolylogSeries_neg_one`,
  `TauCeti.rationalPolylogSeries_one`: the closed forms in weights `0`, `-1` and `1`.
* `TauCeti.mul_pderiv_subst_rationalPolylogSeries`: the partial derivatives of `q_k(w)`.
* `TauCeti.map_subst_rationalPolylogSeries`: `q_k(w)` commutes with coefficient homomorphisms.
* `TauCeti.subst_one_sub_rationalPolylogSeries_one`: `q_1(1 - f) = -log f`.
* `TauCeti.one_sub_mul_pderiv_subst_rationalPolylogSeries_two`: the partial derivatives of
  `q_2(1 - f)`.

## References

* Hidekazu Furusho, *p-adic multiple zeta values I: p-adic multiple polylogarithms and the p-adic
  KZ equation*, Invent. Math. 155 (2004), §2, Remark 2.29.
* Joaquín Rodrigues Jacinto and Chris Williams, *An introduction to p-adic L-functions*,
  Essential Number Theory 4 (2025), §6.2, Remark 6.6.
-/

public section

open PowerSeries

namespace TauCeti

/-- The rational polylogarithm series `q_k = ∑_{n ≥ 1} Xⁿ / nᵏ` of integer weight `k`: its
coefficient of `Xⁿ` is `n ^ (-k)` for `n ≥ 1`, and its constant coefficient is `0`. -/
noncomputable def rationalPolylogSeries (k : ℤ) : ℚ⟦X⟧ :=
  mk fun n ↦ if n = 0 then 0 else (n : ℚ) ^ (-k)

@[simp]
theorem coeff_rationalPolylogSeries (k : ℤ) (n : ℕ) :
    coeff n (rationalPolylogSeries k) = if n = 0 then 0 else (n : ℚ) ^ (-k) :=
  coeff_mk _ _

@[simp]
theorem constantCoeff_rationalPolylogSeries (k : ℤ) :
    constantCoeff (rationalPolylogSeries k) = 0 := by
  simp [← coeff_zero_eq_constantCoeff_apply]

/-- The coefficients of the image of `q_k` in a division ring `F` of characteristic zero are the
images `n ^ (-k)` of the rational coefficients. -/
theorem coeff_map_rationalPolylogSeries {F : Type*} [DivisionRing F] [CharZero F] (k : ℤ)
    (n : ℕ) :
    coeff n ((rationalPolylogSeries k).map (algebraMap ℚ F)) =
      if n = 0 then 0 else (n : F) ^ (-k) := by
  rw [coeff_map, coeff_rationalPolylogSeries]
  split_ifs <;> simp

/-- A ring homomorphism between `ℚ`-algebras carries the image of `q_k` to the image of `q_k`. -/
@[simp]
theorem map_map_rationalPolylogSeries {A B : Type*} [Semiring A] [Semiring B]
    [Algebra ℚ A] [Algebra ℚ B] (φ : A →+* B) (k : ℤ) :
    ((rationalPolylogSeries k).map (algebraMap ℚ A)).map φ =
      (rationalPolylogSeries k).map (algebraMap ℚ B) := by
  ext n
  simp [RingHom.map_rat_algebraMap]

/-- **The differential recursion** `X q_k' = q_{k-1}`, in every integer weight `k`. -/
theorem X_mul_derivative_rationalPolylogSeries (k : ℤ) :
    X * d⁄dX (rationalPolylogSeries k) = rationalPolylogSeries (k - 1) := by
  ext (_ | n)
  · simp
  · have hn : ((n + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.2 n.succ_ne_zero
    simp only [coeff_succ_X_mul, coeff_derivative, coeff_rationalPolylogSeries,
      Nat.add_one_ne_zero, ↓reduceIte]
    rw [neg_sub, sub_eq_neg_add, zpow_add_one₀ hn, Nat.cast_succ]

/-- **Uniqueness of `q_k`**: it is the only power series with zero constant coefficient and
`X f' = q_{k-1}`. -/
theorem eq_rationalPolylogSeries_iff {f : ℚ⟦X⟧} {k : ℤ} :
    f = rationalPolylogSeries k ↔
      constantCoeff f = 0 ∧ X * d⁄dX f = rationalPolylogSeries (k - 1) := by
  refine ⟨fun h ↦ h ▸ ⟨constantCoeff_rationalPolylogSeries k,
    X_mul_derivative_rationalPolylogSeries k⟩, fun ⟨h₀, h₁⟩ ↦ ?_⟩
  rw [← X_mul_derivative_rationalPolylogSeries] at h₁
  ext (_ | n)
  · simp [h₀]
  · have h := congrArg (coeff (n + 1)) h₁
    simp only [coeff_succ_X_mul, coeff_derivative] at h
    exact mul_right_cancel₀ (by positivity) h

/-- **Weight zero**: `q_0 = ∑_{n ≥ 1} Xⁿ = X / (1 - X)`. -/
theorem rationalPolylogSeries_zero : rationalPolylogSeries 0 = X * (1 - X)⁻¹ := by
  rw [eq_mul_inv_iff_mul_eq (by simp)]
  ext (_ | _ | n) <;> simp [mul_sub, coeff_succ_mul_X, coeff_X]

/-- **Weight minus one**: `q_{-1} = ∑_{n ≥ 1} n Xⁿ = X / (1 - X)²`. -/
theorem rationalPolylogSeries_neg_one :
    rationalPolylogSeries (-1) = X * ((1 - X)⁻¹) ^ 2 := by
  have h : (1 - X : ℚ⟦X⟧)⁻¹ = mk 1 :=
    (inv_eq_iff_mul_eq_one (by simp)).2 (mk_one_mul_one_sub_eq_one ℚ)
  rw [h, mk_one_sq]
  ext (_ | n)
  · simp
  · simp [coeff_succ_X_mul]

/-- **Weight one**: `q_1 = ∑_{n ≥ 1} Xⁿ / n = -log (1 - X)`, where `logOf (1 - X)` is Mathlib's
formal logarithm series `log (1 + X)` evaluated at `-X`. -/
theorem rationalPolylogSeries_one : rationalPolylogSeries 1 = -logOf (1 - X) := by
  have h := logOf_one_sub_C_mul_X (1 : ℚ)
  rw [map_one, one_mul] at h
  rw [h]
  ext (_ | n)
  · simp
  · simp [smul_eq_mul]

/-! ### Substitution of multivariate power series -/

section Subst

variable {σ A : Type*} [CommRing A] [Algebra ℚ A]

private theorem subst_map_algebraMap_rationalPolylogSeries (k : ℤ) {w : MvPowerSeries σ A}
    (hw : PowerSeries.HasSubst w) :
    ((rationalPolylogSeries k).map (algebraMap ℚ A)).subst w =
      (rationalPolylogSeries k).subst w := by
  rw [PowerSeries.map_algebraMap_eq_subst_X,
    PowerSeries.subst_comp_subst_apply PowerSeries.HasSubst.X' hw, PowerSeries.subst_X hw]

/-- **The differential recursion after a substitution**: `w ∂ᵢ (q_k(w)) = q_{k-1}(w) ∂ᵢ w` for a
power series `w` in several variables that can be substituted. -/
theorem mul_pderiv_subst_rationalPolylogSeries (k : ℤ) {w : MvPowerSeries σ A}
    (hw : PowerSeries.HasSubst w) (i : σ) :
    w * MvPowerSeries.pderiv i ((rationalPolylogSeries k).subst w) =
      (rationalPolylogSeries (k - 1)).subst w * MvPowerSeries.pderiv i w := by
  rw [← subst_map_algebraMap_rationalPolylogSeries k hw, PowerSeries.pderiv_subst hw,
    derivative_map, ← subst_map_algebraMap_rationalPolylogSeries (k - 1) hw,
    ← X_mul_derivative_rationalPolylogSeries, map_mul, map_X, PowerSeries.subst_mul hw,
    PowerSeries.subst_X hw, mul_assoc]

/-- The composites `q_k(w)` commute with coefficient homomorphisms between `ℚ`-algebras. -/
theorem map_subst_rationalPolylogSeries {B : Type*} [CommRing B] [Algebra ℚ B] (φ : A →+* B)
    (k : ℤ) {w : MvPowerSeries σ A} (hw : PowerSeries.HasSubst w) :
    MvPowerSeries.map φ ((rationalPolylogSeries k).subst w) =
      (rationalPolylogSeries k).subst (MvPowerSeries.map φ w) := by
  have hw' : PowerSeries.HasSubst (MvPowerSeries.map φ w) := by
    simpa only [PowerSeries.HasSubst, MvPowerSeries.constantCoeff_map] using hw.map φ
  rw [← subst_map_algebraMap_rationalPolylogSeries k hw,
    ← subst_map_algebraMap_rationalPolylogSeries k hw', PowerSeries.map_subst hw,
    map_map_rationalPolylogSeries]

/-- **Weight one after a substitution**: `q_1(1 - f) = -log f` for a power series `f` in several
variables with constant coefficient `1`. -/
theorem subst_one_sub_rationalPolylogSeries_one {f : MvPowerSeries σ A}
    (hf : MvPowerSeries.constantCoeff f = 1) :
    (rationalPolylogSeries 1).subst (1 - f) = -(PowerSeries.log A).subst (f - 1) := by
  have h : MvPowerSeries.constantCoeff (1 - f) = 0 := by simp [hf]
  ext n
  rw [map_neg, PowerSeries.coeff_subst_eq_sum_range_degree h,
    PowerSeries.coeff_subst_eq_sum_range_degree (by simp [hf]), ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rcases eq_or_ne r 0 with rfl | hr
  · simp
  have hs : ((-1) ^ r : MvPowerSeries σ A) = ((-1) ^ r : ℚ) • 1 := by
    rw [Algebra.smul_def, map_pow, map_neg, map_one, mul_one]
  rw [← neg_sub f 1, neg_pow, hs, smul_mul_assoc, one_mul, PowerSeries.coeff_log,
    coeff_rationalPolylogSeries, ite_eq_right hr, ite_eq_right hr, algebraMap_smul,
    LinearMap.map_smul_of_tower, smul_smul, ← neg_smul, pow_succ, zpow_neg_one]
  congr 1
  ring

/-- **The partial derivatives of the dilogarithm `Li₂(1 - f)`**, for a power series `f` in several
variables with constant coefficient `1`: `(1 - f) ∂ᵢ (Li₂(1 - f)) = log f ∂ᵢ f`. -/
theorem one_sub_mul_pderiv_subst_rationalPolylogSeries_two {f : MvPowerSeries σ A}
    (hf : MvPowerSeries.constantCoeff f = 1) (i : σ) :
    (1 - f) * MvPowerSeries.pderiv i ((rationalPolylogSeries 2).subst (1 - f)) =
      (PowerSeries.log A).subst (f - 1) * MvPowerSeries.pderiv i f := by
  rw [mul_pderiv_subst_rationalPolylogSeries 2 (.of_constantCoeff_zero (by simp [hf])) i,
    show (2 : ℤ) - 1 = 1 by norm_num, subst_one_sub_rationalPolylogSeries_one hf, map_sub,
    Derivation.map_one_eq_zero, zero_sub, neg_mul_neg]

end Subst

end TauCeti
