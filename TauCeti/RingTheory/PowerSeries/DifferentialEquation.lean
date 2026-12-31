/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.MvPowerSeries.Substitution
public import Mathlib.RingTheory.PowerSeries.Exp
public import TauCeti.RingTheory.PowerSeries.Primitive
import Mathlib.Algebra.Module.Rat
import Mathlib.RingTheory.PowerSeries.Order
import TauCeti.RingTheory.MvPowerSeries.ImplicitFunction
import TauCeti.RingTheory.PowerSeries.Exp.Subst
import TauCeti.RingTheory.PowerSeries.Order
import TauCeti.RingTheory.PowerSeries.Substitution

/-!
# Formal differential equations

A first-order differential equation `y' = Φ(y)` for formal power series, with initial value
`y(0) = c`, has exactly one solution over a commutative `ℚ`-algebra as soon as the right-hand side
`Φ` respects congruences modulo powers of `X`: if `y ≡ z` modulo `Xⁿ`, then `Φ(y) ≡ Φ(z)` modulo
`Xⁿ`. Indeed, the equation `(n + 1) [Xⁿ⁺¹] y = [Xⁿ] Φ(y)` then determines the coefficients of `y`
one after the other. Uniqueness only needs division by positive integers to be unique. The same
holds for systems, where `y` is a family of series, possibly infinite, and the congruences are
imposed on all its members.

This covers the classical equations of formal calculus:

* the linear equation `y' = a y`, whose solutions are `c exp(∫ a)`;
* the equation `y' = F(X, y)` for every two-variable series `F`, with `y(0) = 0`, and its
  autonomous case `y' = g(y)`;
* the equation `y' = F(y)` for a polynomial `F` with power series coefficients, at every initial
  value.

In the second case `F(X, y)` is only defined when `y(0)` is nilpotent, and we take `y(0) = 0`; in
the third, `F` is a polynomial in `y`, so no such condition is needed.

Existence comes from `MvPowerSeries.existsUnique_fixedPoint_of_order_sub`: the solutions are the
series `C c + a` for the fixed points `a` of `a ↦ ∫ Φ(C c + a)`.

## Main results

* `PowerSeries.eq_of_forall_derivative_eq_of_X_pow_dvd`,
  `PowerSeries.existsUnique_forall_derivative_eq_of_X_pow_dvd`: uniqueness and existence for a
  system `y' = Φ(y)`.
* `PowerSeries.eq_of_derivative_eq_of_X_pow_dvd`,
  `PowerSeries.existsUnique_derivative_eq_of_X_pow_dvd`: uniqueness and existence for `y' = Φ(y)`.
* `PowerSeries.derivative_eq_mul_iff`: `y' = a y` and `y(0) = c` if and only if
  `y = c exp(∫ a)`.
* `PowerSeries.existsUnique_derivative_eq_subst`: `y' = F(X, y)` has exactly one solution with
  `y(0) = 0`, for every `F ∈ A⟦x, y⟧`.
* `PowerSeries.existsUnique_derivative_eq_eval`: `y' = F(y)` has exactly one solution with
  `y(0) = c`, for every polynomial `F` with coefficients in `A⟦X⟧` and every `c`.
* `PowerSeries.eq_of_derivative_eq_subst`,
  `PowerSeries.existsUnique_zero_constant_derivative_eq_subst`: the autonomous equation
  `y' = g(y)` with `y(0) = 0`.
* `PowerSeries.eq_zero_of_X_pow_mul_derivative_eq_coe_mul`: an equation `X^(r+1) t′ = c t` with
  `c` a polynomial of degree at most `r` and `t(0)` regular forces `c = 0`.

## References

* R. P. Stanley, *Enumerative Combinatorics*, Vol. 1, 2nd ed., Example 1.1.11, p. 9: the linear
  equation.
* I. P. Goulden and D. M. Jackson, *Combinatorial Enumeration*, 1.1.5(3), p. 4: a series is
  determined by its derivative and its constant coefficient.
* S. K. Lando, *Lectures on Generating Functions*, AMS, 2003, Theorem 5.10, p. 82: polynomial
  right-hand sides.
* B. Braams, `lean-COMB`, file `COMB/FormalSeries/DifferentialEquation.lean`
  (<https://github.com/bjbraams/lean-COMB>), proves the linear equation and the equation
  `y' = F(X, y)` in other forms.
-/

public section

namespace PowerSeries

variable {R : Type*} [CommRing R]

section General

/-- **Uniqueness for a system `y' = Φ(y)`.** Over a ring with unique division by positive integers,
let `Φ` respect congruences modulo powers of `X` between families of series with constant
coefficients `c`. Then two families with constant coefficients `c` that both solve `y' = Φ(y)` are
equal. -/
theorem eq_of_forall_derivative_eq_of_X_pow_dvd {ι : Type*} [HasUniqueDiv R]
    {Φ : (ι → R⟦X⟧) → ι → R⟦X⟧} {c : ι → R}
    (hΦ : ∀ {y z : ι → R⟦X⟧} {n : ℕ}, (∀ i, constantCoeff (y i) = c i) →
      (∀ i, constantCoeff (z i) = c i) → (∀ i, X ^ n ∣ y i - z i) → ∀ i, X ^ n ∣ Φ y i - Φ z i)
    {y z : ι → R⟦X⟧} (hy : ∀ i, constantCoeff (y i) = c i) (hz : ∀ i, constantCoeff (z i) = c i)
    (hdy : ∀ i, d⁄dX (y i) = Φ y i) (hdz : ∀ i, d⁄dX (z i) = Φ z i) : y = z := by
  funext i
  ext n
  induction n using Nat.strong_induction_on generalizing i with
  | ind n ih =>
    rcases n with _ | n
    · simp only [coeff_zero_eq_constantCoeff_apply, hy, hz]
    have he (i : ι) : X ^ (n + 1) ∣ y i - z i := X_pow_dvd_iff.mpr fun k hk ↦ by
      rw [map_sub, ih k hk, sub_self]
    have hd := X_pow_dvd_iff.mp (hΦ hy hz he i) n n.lt_succ_self
    rw [map_sub, ← hdy, ← hdz, sub_eq_zero, coeff_derivative, coeff_derivative] at hd
    apply nsmul_right_injective (Nat.succ_ne_zero n)
    simpa only [nsmul_eq_mul, Nat.cast_succ, mul_comm ((n : R) + 1)] using hd

/-- **Existence and uniqueness for a system `y' = Φ(y)`.** Over a commutative `ℚ`-algebra, let `Φ`
respect congruences modulo powers of `X` between families of series with constant coefficients `c`.
Then exactly one family `y` has constant coefficients `c` and solves `y' = Φ(y)`. The family may be
infinite. -/
theorem existsUnique_forall_derivative_eq_of_X_pow_dvd {ι : Type*} [Algebra ℚ R]
    (Φ : (ι → R⟦X⟧) → ι → R⟦X⟧) (c : ι → R)
    (hΦ : ∀ {y z : ι → R⟦X⟧} {n : ℕ}, (∀ i, constantCoeff (y i) = c i) →
      (∀ i, constantCoeff (z i) = c i) → (∀ i, X ^ n ∣ y i - z i) → ∀ i, X ^ n ∣ Φ y i - Φ z i) :
    ∃! y : ι → R⟦X⟧, (∀ i, constantCoeff (y i) = c i) ∧ ∀ i, d⁄dX (y i) = Φ y i := by
  -- The solutions are the families `C c + a` for the fixed points `a` of `a ↦ ∫ Φ(C c + a)`, a map
  -- of families of zero-constant series that raises the order of differences by one.
  have hC {a : ι → R⟦X⟧} (ha : ∀ i, constantCoeff (a i) = 0) (i : ι) :
      constantCoeff (C (c i) + a i) = c i := by
    rw [map_add, constantCoeff_C, ha, add_zero]
  obtain ⟨a, ha, -⟩ := MvPowerSeries.existsUnique_fixedPoint_of_order_sub (ι := ι)
    (fun a ↦ ⟨fun i ↦ primitive (Φ (fun j ↦ C (c j) + a.val j) i),
      fun _ ↦ constantCoeff_primitive _⟩)
    fun {a b n} hab i ↦ by
      rw [← order_eq_order, ← map_sub, nat_le_order_iff]
      have hd := X_pow_dvd_iff.mp <| hΦ (hC a.prop) (hC b.prop) (n := n) (fun j ↦ by
        rw [add_sub_add_left_eq_sub, X_pow_dvd_iff_le_order, order_eq_order]
        exact hab j) i
      rintro (_ | k) hk
      · exact coeff_zero_primitive _
      · rw [coeff_succ_primitive, hd k (Nat.succ_lt_succ_iff.mp hk), smul_zero]
  have hy := hC a.prop
  have hdy (i : ι) : d⁄dX (C (c i) + a.val i) = Φ (fun j ↦ C (c j) + a.val j) i :=
    (eq_C_add_primitive_iff.mp (congrArg (C (c i) + ·)
      (congrFun (congrArg Subtype.val ha) i).symm)).1
  have : HasUniqueDiv R := .of_module_rat R
  exact ⟨_, ⟨hy, hdy⟩, fun z hz ↦
    eq_of_forall_derivative_eq_of_X_pow_dvd hΦ hz.1 hy hz.2 hdy⟩

/-- **Uniqueness for `y' = Φ(y)`.** Over a ring with unique division by positive integers, let `Φ`
respect congruences modulo powers of `X` between series of constant coefficient `c`. Then two
series of constant coefficient `c` that both solve `y' = Φ(y)` are equal. -/
theorem eq_of_derivative_eq_of_X_pow_dvd [HasUniqueDiv R] {Φ : R⟦X⟧ → R⟦X⟧} {c : R}
    (hΦ : ∀ {y z : R⟦X⟧} {n : ℕ}, constantCoeff y = c → constantCoeff z = c →
      X ^ n ∣ y - z → X ^ n ∣ Φ y - Φ z)
    {y z : R⟦X⟧} (hy : constantCoeff y = c) (hz : constantCoeff z = c)
    (hdy : d⁄dX y = Φ y) (hdz : d⁄dX z = Φ z) : y = z :=
  congrFun (eq_of_forall_derivative_eq_of_X_pow_dvd (ι := Unit) (Φ := fun y i ↦ Φ (y i))
    (c := fun _ ↦ c) (y := fun _ ↦ y) (z := fun _ ↦ z)
    (fun hy hz h i ↦ hΦ (hy i) (hz i) (h i)) (fun _ ↦ hy) (fun _ ↦ hz) (fun _ ↦ hdy)
    fun _ ↦ hdz) ()

/-- **Existence and uniqueness for `y' = Φ(y)`.** Over a commutative `ℚ`-algebra, let `Φ` respect
congruences modulo powers of `X` between series of constant coefficient `c`. Then exactly one
series `y` has constant coefficient `c` and solves `y' = Φ(y)`. -/
theorem existsUnique_derivative_eq_of_X_pow_dvd [Algebra ℚ R] (Φ : R⟦X⟧ → R⟦X⟧) (c : R)
    (hΦ : ∀ {y z : R⟦X⟧} {n : ℕ}, constantCoeff y = c → constantCoeff z = c →
      X ^ n ∣ y - z → X ^ n ∣ Φ y - Φ z) :
    ∃! y : R⟦X⟧, constantCoeff y = c ∧ d⁄dX y = Φ y := by
  obtain ⟨y, ⟨hy, hdy⟩, -⟩ := existsUnique_forall_derivative_eq_of_X_pow_dvd (ι := Unit)
    (fun y i ↦ Φ (y i)) (fun _ ↦ c) fun hy hz h i ↦ hΦ (hy i) (hz i) (h i)
  have : HasUniqueDiv R := .of_module_rat R
  exact ⟨y (), ⟨hy (), hdy ()⟩, fun z hz ↦
    eq_of_derivative_eq_of_X_pow_dvd hΦ hz.1 (hy ()) hz.2 (hdy ())⟩

end General

section Autonomous

/-- Over an additively torsion-free ring, two zero-constant solutions of `y' = h(y)` agree. -/
theorem eq_of_derivative_eq_subst [HasUniqueDiv R] {f g h : R⟦X⟧}
    (hf : constantCoeff f = 0) (hg : constantCoeff g = 0)
    (hdf : d⁄dX f = h.subst f) (hdg : d⁄dX g = h.subst g) : f = g :=
  eq_of_derivative_eq_of_X_pow_dvd (fun hy _ hyz ↦ X_pow_dvd_subst_sub_subst hy hyz h) hf hg hdf
    hdg

/-- The autonomous differential equation `y' = g(y)` has a unique formal solution
with `y(0) = 0` over a commutative `ℚ`-algebra. -/
theorem existsUnique_zero_constant_derivative_eq_subst [Algebra ℚ R] (g : R⟦X⟧) :
    ∃! y : R⟦X⟧, constantCoeff y = 0 ∧ d⁄dX y = g.subst y :=
  existsUnique_derivative_eq_of_X_pow_dvd _ 0 fun hy _ hyz ↦ X_pow_dvd_subst_sub_subst hy hyz g

end Autonomous

section RatAlgebra

variable {A : Type*} [CommRing A] [Algebra ℚ A]

/-- **The linear differential equation.** Over a commutative `ℚ`-algebra, `y' = a y` and
`y(0) = c` if and only if `y = c exp(∫ a)`, where `∫ a` is the primitive of `a` with constant
coefficient `0`. -/
theorem derivative_eq_mul_iff {a y : A⟦X⟧} {c : A} :
    d⁄dX y = a * y ∧ constantCoeff y = c ↔ y = C c * (exp A).subst (primitive a) := by
  have hp : constantCoeff (primitive a) = 0 := constantCoeff_primitive a
  have hd : d⁄dX (C c * (exp A).subst (primitive a)) = a * (C c * (exp A).subst (primitive a)) := by
    rw [Derivation.leibniz, derivative_C, smul_zero, add_zero,
      derivative_subst_exp (HasSubst.of_constantCoeff_zero' hp), derivative_primitive, smul_eq_mul]
    ring
  have h₀ : constantCoeff (C c * (exp A).subst (primitive a)) = c := by
    rw [map_mul, constantCoeff_C, constantCoeff_subst_exp hp, mul_one]
  have : HasUniqueDiv A := .of_module_rat A
  refine ⟨fun h ↦ eq_of_derivative_eq_of_X_pow_dvd (Φ := (a * ·)) (fun _ _ hyz ↦ ?_) h.2 h₀ h.1 hd,
    fun h ↦ h ▸ ⟨hd, h₀⟩⟩
  rw [← mul_sub]
  exact dvd_mul_of_dvd_right hyz a

/-- **The equation `y' = F(X, y)`.** Over a commutative `ℚ`-algebra, for every power series
`F(x, y)` in two variables there is exactly one power series `y` with `y(0) = 0` and
`y' = F(X, y)`. -/
theorem existsUnique_derivative_eq_subst (F : MvPowerSeries (Fin 2) A) :
    ∃! y : A⟦X⟧, constantCoeff y = 0 ∧ d⁄dX y = F.subst ![(X : A⟦X⟧), y] :=
  existsUnique_derivative_eq_of_X_pow_dvd _ 0 fun hy hz hyz ↦
    X_pow_dvd_subst_sub_subst_of_forall_dvd F (hasSubst_pair constantCoeff_X hy)
      (hasSubst_pair constantCoeff_X hz) fun s ↦ by fin_cases s <;> simp [hyz]

end RatAlgebra

section CommSemiring

variable {A : Type*} [CommSemiring A] [Algebra ℚ A]

/-- **The equation `y' = F(y)` for a polynomial `F`.** Over a commutative `ℚ`-algebra, for every
polynomial `F` with coefficients in `A⟦X⟧` and every `c`, there is exactly one power series `y`
with `y(0) = c` and `y' = F(y)`. -/
theorem existsUnique_derivative_eq_eval (F : Polynomial A⟦X⟧) (c : A) :
    ∃! y : A⟦X⟧, constantCoeff y = c ∧ d⁄dX y = F.eval y := by
  let : CommRing A := (algebraMap ℚ A).commSemiringToCommRing
  exact existsUnique_derivative_eq_of_X_pow_dvd _ c fun _ _ hyz ↦
    hyz.trans (Polynomial.sub_dvd_eval_sub _ _ F)

end CommSemiring

section Irregular

open scoped Polynomial

variable {A : Type*} [CommSemiring A]

/-- If `X^(r+1) t′ = c t` for a polynomial `c` of degree at most `r` and a power series `t` whose
constant coefficient is not a zero divisor, then `c = 0`. -/
theorem eq_zero_of_X_pow_mul_derivative_eq_coe_mul {r : ℕ} {c : A[X]} (hc : c.natDegree ≤ r)
    {t : A⟦X⟧} (ht : IsLeftRegular (constantCoeff t)) (h : X ^ (r + 1) * d⁄dX t = (c : A⟦X⟧) * t) :
    c = 0 := by
  ext k
  rw [Polynomial.coeff_zero]
  rcases lt_or_ge r k with hk | hk
  · exact Polynomial.coeff_eq_zero_of_natDegree_lt (hc.trans_lt hk)
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    have hk' := congrArg (coeff k) h
    simp only [coeff_X_pow_mul', show ¬r + 1 ≤ k by omega, ↓reduceIte] at hk'
    rw [coeff_mul, Finset.sum_eq_single (k, 0)] at hk'
    · rw [Polynomial.coeff_coe, coeff_zero_eq_constantCoeff_apply, mul_comm] at hk'
      exact ht (hk'.symm.trans (mul_zero _).symm)
    · rintro ⟨i, j⟩ hij hne
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hij
      have hi : i < k := by
        rcases Nat.eq_zero_or_pos j with rfl | hj
        · exact absurd (by rw [Prod.mk.injEq]; omega) hne
        · omega
      rw [Polynomial.coeff_coe, ih i hi (by omega), zero_mul]
    · simp

end Irregular

end PowerSeries
