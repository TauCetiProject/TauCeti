/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams, The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.PowerSeries.Derivative
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.RingTheory.PowerSeries.Substitution
import TauCeti.RingTheory.PowerSeries.Basic
import TauCeti.RingTheory.PowerSeries.Lagrange.Burmann
import TauCeti.RingTheory.PowerSeries.Substitution

/-!
# The solution of `f = X φ(f)` and Lagrange inversion

Let `R` be a commutative ring and `φ` a power series over `R`. There is a unique power series
`f` with zero constant coefficient such that `f = X φ(f)`: the coefficient of `Xⁿ⁺¹` in `X φ(f)`
depends only on the coefficients of `f` up to `Xⁿ`, so no hypothesis on `φ` is needed. This file
defines that series, `PowerSeries.lagrangeSolution φ`, as the limit of the iterates of
`f ↦ X φ(f)` from `0`, proves that it solves the equation and is its only solution, and states the
Lagrange inversion formula and its second form for it.

## Main definitions

* `PowerSeries.lagrangeSolution φ`: the unique `f` with `f(0) = 0` and `f = X φ(f)`.

## Main results

* `PowerSeries.lagrangeSolution_eq`, `PowerSeries.eq_lagrangeSolution`: existence and
  uniqueness.
* `PowerSeries.coeff_lagrangeSolution`: the coefficient of `Xⁿ` is that of the `(n + 1)`-st iterate
  of `f ↦ X φ(f)` from `0`.
* `PowerSeries.coeff_lagrangeSolution_eq_coeff_X_mul_subst_trunc`: the recursion for the
  coefficients, in terms of truncations of the solution.
* `PowerSeries.HasSubst.lagrangeSolution`: the solution can be substituted into any power series.
* `PowerSeries.map_lagrangeSolution`: compatibility with ring homomorphisms.
* `PowerSeries.lagrangeSolution_eq_substInvOfIsUnit`: if `φ ψ = 1`, the solution is the
  compositional inverse of `X ψ`.
* `PowerSeries.natCast_mul_coeff_subst_lagrangeSolution`: **the Lagrange inversion formula**
  `n [Xⁿ] H(f) = [Xⁿ⁻¹] H' φⁿ` for `n ≥ 1`.
* `PowerSeries.natCast_mul_coeff_lagrangeSolution_pow`: its case `H = Xᵏ`,
  `n [Xⁿ] fᵏ = k [Xⁿ⁻ᵏ] φⁿ` for `k ≤ n`.
* `PowerSeries.coeff_lagrangeSolution_nonneg`: the solution has nonnegative coefficients if `φ`
  has.
* `PowerSeries.coeff_subst_lagrangeSolution_mul_invOfUnit`: **the second form**
  `[Xⁿ] H(f) / (1 - X φ'(f)) = [Xⁿ] H φⁿ`.

## References

* R. P. Stanley, *Enumerative Combinatorics*, Vol. 2, Cambridge University Press, 1999,
  Theorem 5.4.2 and Corollary 5.4.3.
* I. M. Gessel, *Lagrange inversion*, J. Combin. Theory Ser. A 144 (2016), 212–249,
  Theorem 2.1.1 and (2.1.4).

Existence and uniqueness are adapted from B. Braams, `lean-COMB`
(<https://github.com/bjbraams/lean-COMB>), file `COMB/LagrangeInversion/Existence.lean`.
-/

public section

namespace PowerSeries

variable {R : Type*} [CommRing R]

/-- The unique series `f` with `f(0) = 0` and `f = X φ(f)`, for an arbitrary `φ`. Its
coefficient of `Xⁿ` is that of the `(n + 1)`-st iterate of `f ↦ X φ(f)` from `0`, which agrees
with all later iterates below degree `n + 1`. -/
noncomputable def lagrangeSolution (φ : R⟦X⟧) : R⟦X⟧ :=
  mk fun n ↦ coeff n ((fun f : R⟦X⟧ ↦ X * φ.subst f)^[n + 1] 0)

/-- The coefficient of `Xⁿ` in the solution is that of the `(n + 1)`-st iterate of `f ↦ X φ(f)`
from `0`. -/
theorem coeff_lagrangeSolution (φ : R⟦X⟧) (n : ℕ) :
    coeff n (lagrangeSolution φ) = coeff n ((fun f : R⟦X⟧ ↦ X * φ.subst f)^[n + 1] 0) := by
  rw [lagrangeSolution, coeff_mk]

/-- Every iterate of `f ↦ X φ(f)` from `0` has constant coefficient `0`. -/
private theorem constantCoeff_iterate (φ : R⟦X⟧) (k : ℕ) :
    constantCoeff ((fun f : R⟦X⟧ ↦ X * φ.subst f)^[k] 0) = 0 := by
  cases k with
  | zero => simp
  | succ k => rw [Function.iterate_succ_apply', map_mul, constantCoeff_X, zero_mul]

/-- If `f` and `g` have constant coefficient `0` and agree modulo `Xᵐ`, then `X φ(f)` and
`X φ(g)` agree modulo `Xᵐ⁺¹`. -/
private theorem X_pow_succ_dvd_X_mul_subst_sub (φ : R⟦X⟧) {f g : R⟦X⟧}
    (hf : constantCoeff f = 0) {m : ℕ} (h : X ^ m ∣ f - g) :
    X ^ (m + 1) ∣ X * φ.subst f - X * φ.subst g := by
  rw [← mul_sub, pow_succ']
  exact mul_dvd_mul_left X (X_pow_dvd_subst_sub_subst hf h φ)

/-- The `m`-th iterate agrees with all later iterates modulo `Xᵐ`. -/
private theorem X_pow_dvd_iterate_sub (φ : R⟦X⟧) (m t : ℕ) :
    X ^ m ∣ (fun f : R⟦X⟧ ↦ X * φ.subst f)^[m + t] 0 - (fun f : R⟦X⟧ ↦ X * φ.subst f)^[m] 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hindex : m + 1 + t = (m + t) + 1 := by omega
    rw [hindex, Function.iterate_succ_apply',
      Function.iterate_succ_apply']
    exact X_pow_succ_dvd_X_mul_subst_sub φ (constantCoeff_iterate φ _) ih

/-- The solution agrees with the `m`-th iterate modulo `Xᵐ`. -/
private theorem X_pow_dvd_lagrangeSolution_sub (φ : R⟦X⟧) (m : ℕ) :
    X ^ m ∣ lagrangeSolution φ - (fun f : R⟦X⟧ ↦ X * φ.subst f)^[m] 0 := by
  refine X_pow_dvd_iff.2 fun n hn ↦ ?_
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_lt hn
  have h := X_pow_dvd_iff.1 (X_pow_dvd_iterate_sub φ (n + 1) t) n (Nat.lt_add_one n)
  rw [map_sub, sub_eq_zero] at h
  have hindex : n + t + 1 = n + 1 + t := by omega
  rw [hindex, map_sub, coeff_lagrangeSolution, ← h, sub_self]

/-- A series that agrees with every iterate modulo the corresponding power of `X` is the
solution. -/
private theorem eq_lagrangeSolution_of_forall_X_pow_dvd {φ f : R⟦X⟧}
    (h : ∀ m, X ^ m ∣ f - (fun f : R⟦X⟧ ↦ X * φ.subst f)^[m] 0) : f = lagrangeSolution φ := by
  ext n
  have h₁ := X_pow_dvd_iff.1 (h (n + 1)) n (Nat.lt_add_one n)
  have h₂ := X_pow_dvd_iff.1 (X_pow_dvd_lagrangeSolution_sub φ (n + 1)) n (Nat.lt_add_one n)
  rw [map_sub, sub_eq_zero] at h₁ h₂
  rw [h₁, h₂]

/-- The solution has constant coefficient `0`. -/
@[simp]
theorem constantCoeff_lagrangeSolution (φ : R⟦X⟧) : constantCoeff (lagrangeSolution φ) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_lagrangeSolution,
    coeff_zero_eq_constantCoeff_apply, constantCoeff_iterate]

/-- The solution has constant coefficient `0`, so it can be substituted into any power series. -/
@[simp]
theorem HasSubst.lagrangeSolution (φ : R⟦X⟧) : HasSubst (lagrangeSolution φ) :=
  .of_constantCoeff_zero' (constantCoeff_lagrangeSolution φ)

/-- **Existence** (Gessel, Theorem 2.1.1): the solution satisfies `f = X φ(f)`. -/
theorem lagrangeSolution_eq (φ : R⟦X⟧) :
    lagrangeSolution φ = X * φ.subst (lagrangeSolution φ) := by
  symm
  refine eq_lagrangeSolution_of_forall_X_pow_dvd fun m ↦ ?_
  cases m with
  | zero => simp
  | succ m =>
    rw [Function.iterate_succ_apply']
    exact X_pow_succ_dvd_X_mul_subst_sub φ (constantCoeff_lagrangeSolution φ)
      (X_pow_dvd_lagrangeSolution_sub φ m)

/-- **Uniqueness**: every `f` with `f = X φ(f)` is the solution. Such an `f` has zero constant
coefficient, because of the factor `X`. -/
theorem eq_lagrangeSolution {φ f : R⟦X⟧} (h : f = X * φ.subst f) : f = lagrangeSolution φ := by
  have hf := constantCoeff_eq_zero_of_eq_X_mul_subst h
  refine eq_lagrangeSolution_of_forall_X_pow_dvd fun m ↦ ?_
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', h]
    exact X_pow_succ_dvd_X_mul_subst_sub φ hf ih

/-- **The recursion for the coefficients**: through degree `N`, the solution of `f = X φ(f)` agrees
with `X φ(q)`, where `q` is the solution truncated below degree `N`. -/
theorem coeff_lagrangeSolution_eq_coeff_X_mul_subst_trunc (φ : R⟦X⟧) {n N : ℕ} (hn : n ≤ N) :
    coeff n (lagrangeSolution φ) =
      coeff n (X * φ.subst (trunc N (lagrangeSolution φ) : R⟦X⟧)) := by
  cases n with
  | zero => simp
  | succ n =>
    have h : X ^ N ∣ lagrangeSolution φ - (trunc N (lagrangeSolution φ) : R⟦X⟧) :=
      X_pow_dvd_iff.2 fun m hm ↦ by
        rw [map_sub, Polynomial.coeff_coe, coeff_trunc, ite_eq_left hm, sub_self]
    have h1 := X_pow_dvd_iff.1
      (X_pow_dvd_subst_sub_subst (constantCoeff_lagrangeSolution φ) h φ) n (by omega)
    rw [lagrangeSolution_eq, coeff_succ_X_mul, ← lagrangeSolution_eq, coeff_succ_X_mul]
    exact sub_eq_zero.1 (by rwa [map_sub] at h1)

/-- For every power series `φ` there is a unique power series `f` such that `f = X φ(f)`. -/
theorem existsUnique_eq_X_mul_subst (φ : R⟦X⟧) : ∃! f : R⟦X⟧, f = X * φ.subst f :=
  ⟨lagrangeSolution φ, lagrangeSolution_eq φ, fun _ h ↦ eq_lagrangeSolution h⟩

/-- The linear coefficient of the solution is `φ(0)`. -/
@[simp]
theorem coeff_one_lagrangeSolution (φ : R⟦X⟧) :
    coeff 1 (lagrangeSolution φ) = constantCoeff φ := by
  rw [lagrangeSolution_eq]
  simp [constantCoeff_subst_of_constantCoeff_zero' (constantCoeff_lagrangeSolution φ)]

/-- For a constant `φ = c` the solution is `c X`. -/
@[simp]
theorem lagrangeSolution_C (c : R) : lagrangeSolution (C c) = C c * X :=
  (eq_lagrangeSolution (by rw [subst_C, ← C_apply, mul_comm])).symm

/-- The solution commutes with changes of coefficient ring. -/
theorem map_lagrangeSolution {S : Type*} [CommRing S] (g : R →+* S) (φ : R⟦X⟧) :
    map g (lagrangeSolution φ) = lagrangeSolution (map g φ) := by
  refine eq_lagrangeSolution ?_
  conv_lhs => rw [lagrangeSolution_eq φ]
  rw [map_mul, map_X]
  exact congrArg (X * ·) (map_subst (.lagrangeSolution φ) φ)

/-- **The bridge with reversion**: if `φ ψ = 1`, the solution is the compositional inverse of
`X ψ = X / φ`. -/
theorem lagrangeSolution_eq_substInvOfIsUnit {φ ψ : R⟦X⟧} (h : φ * ψ = 1)
    (hu : IsUnit (coeff 1 (X * ψ))) : lagrangeSolution φ = substInvOfIsUnit (X * ψ) hu := by
  have hS := HasSubst.lagrangeSolution φ
  refine eq_substInvOfIsUnit_of_subst_eq_X _ (by simp) hu hS ?_
  rw [subst_mul hS, subst_X hS]
  nth_rewrite 1 [lagrangeSolution_eq φ]
  rw [mul_assoc, ← subst_mul hS, h, subst_one, mul_one]

/-- **The Lagrange inversion formula** (Stanley EC2, Corollary 5.4.3; Gessel, Theorem 2.1.1),
over a commutative ring and for arbitrary `φ`: `n [Xⁿ] H(f) = [Xⁿ⁻¹] H' φⁿ` for `n ≥ 1`. -/
theorem natCast_mul_coeff_subst_lagrangeSolution (φ H : R⟦X⟧) {n : ℕ} (hn : 1 ≤ n) :
    (n : R) * coeff n (H.subst (lagrangeSolution φ)) = coeff (n - 1) (d⁄dX H * φ ^ n) :=
  natCast_mul_coeff_subst_eq_coeff_derivative_mul_pow_of_eq_X_mul_subst (lagrangeSolution_eq φ) H
    (by omega)

/-- **Lagrange inversion for powers** (Stanley EC2, Theorem 5.4.2, (5.55)), over a commutative
ring and for arbitrary `φ`: `n [Xⁿ] fᵏ = k [Xⁿ⁻ᵏ] φⁿ` for `k ≤ n`. -/
theorem natCast_mul_coeff_lagrangeSolution_pow (φ : R⟦X⟧) {k n : ℕ} (hkn : k ≤ n) :
    (n : R) * coeff n (lagrangeSolution φ ^ k) = k * coeff (n - k) (φ ^ n) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · simp [coeff_one, hn.ne']
  have hS := HasSubst.lagrangeSolution φ
  have h := natCast_mul_coeff_subst_lagrangeSolution φ (X ^ k) (hk.trans_le hkn)
  have hindex : n - 1 - (k - 1) = n - k := by omega
  rw [subst_pow hS, subst_X hS] at h
  simp [h, mul_assoc, coeff_X_pow_mul', Nat.sub_le_sub_right hkn, hindex]

/-- If the coefficients of `φ` below degree `n` are nonnegative, so is the coefficient of degree `n`
in the solution of `f = X φ(f)`. -/
theorem coeff_lagrangeSolution_nonneg {R : Type*} [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] {φ : R⟦X⟧} (n : ℕ) (hφ : ∀ i < n, 0 ≤ coeff i φ) :
    0 ≤ coeff n (lagrangeSolution φ) := by
  rcases n.eq_zero_or_pos with rfl | hn
  · simp
  -- by Lagrange inversion `n [Xⁿ] f = [Xⁿ⁻¹] φⁿ`
  have h := natCast_mul_coeff_lagrangeSolution_pow φ (k := 1) hn
  rw [pow_one, Nat.cast_one, one_mul] at h
  exact nonneg_of_mul_nonneg_right (h ▸ coeff_pow_nonneg n _ fun i hi ↦ hφ i (by omega))
    (Nat.cast_pos.2 hn)

/-- **The second form** (Gessel, (2.1.4)), over a commutative ring:
`[Xⁿ] H(f) / (1 - X φ'(f)) = [Xⁿ] H φⁿ` for every `n`. The series `1 - X φ'(f)` has constant
coefficient `1`, and `invOfUnit _ 1` is its inverse. -/
theorem coeff_subst_lagrangeSolution_mul_invOfUnit (φ H : R⟦X⟧) (n : ℕ) :
    coeff n (H.subst (lagrangeSolution φ) *
        (1 - X * (d⁄dX φ).subst (lagrangeSolution φ)).invOfUnit 1) =
      coeff n (H * φ ^ n) := by
  rw [← mk_coeff_mul_pow_mul_one_sub_eq_subst_of_eq_X_mul_subst (lagrangeSolution_eq φ) H,
    mul_assoc, mul_invOfUnit _ _ (by simp), mul_one, coeff_mk]

end PowerSeries
