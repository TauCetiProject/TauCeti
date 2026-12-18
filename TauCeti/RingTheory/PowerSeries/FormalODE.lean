/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.MvPowerSeries.Substitution
public import Mathlib.RingTheory.PowerSeries.Exp
public import Mathlib.RingTheory.PowerSeries.Substitution
public import TauCeti.RingTheory.PowerSeries.Primitive
import TauCeti.RingTheory.MvPowerSeries.Order
import TauCeti.RingTheory.PowerSeries.Exp.Subst
import TauCeti.RingTheory.PowerSeries.Trunc

/-!
# Formal differential equations

Over a commutative `ℚ`-algebra `A`, the first-order equation `y' = Φ(y)` with initial value
`y(0) = c` has exactly one formal solution whenever `Φ` is causal: the coefficients of `Φ(y)`
below degree `m` depend only on those of `y` below degree `m`. The solution is built coefficient
by coefficient from `(n + 1) [Xⁿ⁺¹] y = [Xⁿ] Φ(y)`. This covers

* the linear equation `y' = a y`, whose solution with `y(0) = c` is `c exp (∫ a)`, with `∫ a` the
  primitive with constant coefficient `0` (`MvPowerSeries.primitive` in its one variable);
* the equation `y' = F(X, y)` for a power series `F ∈ A⟦x, y⟧` in two variables, with `y(0) = 0`;
* the equation `y' = F(y)` for a polynomial `F ∈ A⟦X⟧[Y]` with power series coefficients, with
  any initial value `y(0) = c`.

The autonomous equation `y' = g(y)`, `y(0) = 0`, for a power series `g`, is
`PowerSeries.existsUnique_zero_constant_derivative_eq_subst` in
`TauCeti.RingTheory.PowerSeries.AutonomousODE`.

## Main statements

* `PowerSeries.existsUnique_derivative_eq_of_trunc_eq`: existence and uniqueness for a causal
  right side.
* `PowerSeries.derivative_eq_mul_iff`: `y' = a y` and `y(0) = c` if and only if
  `y = c exp (∫ a)`.
* `PowerSeries.existsUnique_derivative_eq_subst`: existence and uniqueness for `y' = F(X, y)`,
  `y(0) = 0`.
* `PowerSeries.existsUnique_derivative_eq_eval`: existence and uniqueness for `y' = F(y)`,
  `y(0) = c`, with `F` polynomial in `y`.

## References

* R. P. Stanley, *Enumerative Combinatorics*, vol. 1, 2nd ed., Cambridge University Press, 2012,
  Example 1.1.11, p. 9.
* I. P. Goulden and D. M. Jackson, *Combinatorial Enumeration*, Wiley, 1983, 1.1.5 (3), p. 4.
* S. K. Lando, *Lectures on Generating Functions*, AMS Student Mathematical Library 23, 2003,
  Theorem 5.10, p. 82.

The statements of the linear equation and of the equation `y' = F(X, y)` follow B. Braams,
`lean-COMB`, `COMB/FormalSeries/DifferentialEquation.lean`
(<https://github.com/bjbraams/lean-COMB>).
-/

public section

namespace PowerSeries

section CommSemiring

variable {A : Type*} [CommSemiring A] [Algebra ℚ A]

/-- The coefficients of the solution of `y' = Φ(y)`, `y(0) = c`: the coefficient at `n + 1` is
computed from the truncation of the solution through degree `n`. -/
private noncomputable def picardCoeff (Φ : A⟦X⟧ → A⟦X⟧) (c : A) : ℕ → A
  | 0 => c
  | n + 1 => coeff (n + 1) (primitive (Φ (∑ i : Fin (n + 1), C (picardCoeff Φ c i) * X ^ (i : ℕ))))
termination_by n => n

/-- **Formal differential equations with a causal right side.** Let `Φ : A⟦X⟧ → A⟦X⟧` be causal
on the series with constant coefficient `c`: for two such series with the same truncation
below degree `m`, their images have the same truncation below degree `m`. Then `y' = Φ(y)` has
exactly one solution with `y(0) = c`. -/
theorem existsUnique_derivative_eq_of_trunc_eq (Φ : A⟦X⟧ → A⟦X⟧) (c : A)
    (hΦ : ∀ y z : A⟦X⟧, constantCoeff y = c → constantCoeff z = c → ∀ m,
      trunc m y = trunc m z → trunc m (Φ y) = trunc m (Φ z)) :
    ∃! y : A⟦X⟧, constantCoeff y = c ∧ d⁄dX y = Φ y := by
  replace hΦ (y z : A⟦X⟧) (hy : constantCoeff y = c) (hz : constantCoeff z = c) (n : ℕ)
      (h : ∀ k ≤ n, coeff k y = coeff k z) : coeff n (Φ y) = coeff n (Φ z) :=
    coeff_eq_of_trunc_eq (hΦ y z hy hz (n + 1) (trunc_eq_trunc_iff.2 fun k hk =>
      h k (Nat.lt_succ_iff.1 hk))) n.lt_succ_self
  -- A solution is a fixed point of `y ↦ C c + ∫ Φ(y)`, whose coefficient at `n + 1` only uses
  -- the coefficients of `y` up to `Xⁿ`.
  have hfix (y : A⟦X⟧) : constantCoeff y = c ∧ d⁄dX y = Φ y ↔ y = C c + primitive (Φ y) := by
    rw [eq_C_add_primitive_iff, and_comm]
  let y : A⟦X⟧ := mk (picardCoeff Φ c)
  have hy : constantCoeff y = c := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_mk, picardCoeff]
  have hsol : y = C c + primitive (Φ y) := by
    ext n
    rcases n with _ | n
    · simp [hy]
    let t : A⟦X⟧ := ∑ i : Fin (n + 1), C (picardCoeff Φ c i) * X ^ (i : ℕ)
    have ht (k : ℕ) (hk : k ≤ n) : coeff k t = coeff k y := by
      simp only [t, y, coeff_sum_C_mul_X_pow, Nat.lt_succ_of_le hk, ↓reduceDIte, coeff_mk]
    have ht0 : constantCoeff t = c := by
      rw [← coeff_zero_eq_constantCoeff_apply, ht 0 (Nat.zero_le n),
        coeff_zero_eq_constantCoeff_apply, hy]
    have h : coeff (n + 1) y = coeff (n + 1) (primitive (Φ t)) := by
      simp only [y, coeff_mk, picardCoeff, t]
    rw [h, map_add, coeff_succ_C, zero_add, coeff_succ_primitive, coeff_succ_primitive,
      hΦ t y ht0 hy n ht]
  refine ⟨y, (hfix y).2 hsol, fun z hz => ?_⟩
  -- Two solutions agree degree by degree.
  have hz' := (hfix z).1 hz
  ext n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | n
    · simp [hz.1, hy]
    rw [hz', hsol, map_add, map_add, coeff_succ_C, zero_add, zero_add, coeff_succ_primitive,
      coeff_succ_primitive, hΦ z y hz.1 hy n fun k hk => ih k (Nat.lt_succ_of_le hk)]

/-- **The equation `y' = F(y)` with `F` polynomial in `y`** (Lando, Theorem 5.10): for a polynomial
`F` with power series coefficients and every initial value `c`, there is exactly one solution
with `y(0) = c`. -/
theorem existsUnique_derivative_eq_eval (F : Polynomial A⟦X⟧) (c : A) :
    ∃! y : A⟦X⟧, constantCoeff y = c ∧ d⁄dX y = F.eval y := by
  refine existsUnique_derivative_eq_of_trunc_eq (F.eval ·) c fun y z _ _ m h => ?_
  simp only [Polynomial.eval_eq_sum_range]
  refine trunc_eq_trunc_iff.2 fun k hk => ?_
  simp only [map_sum]
  exact Finset.sum_congr rfl fun i _ => coeff_eq_of_trunc_eq
    (trunc_mul_eq_of_trunc_eq rfl (trunc_pow_eq_of_trunc_eq h i)) hk

end CommSemiring


section CommRing

variable {A : Type*} [CommRing A]

/-- Two power series have the same truncation below degree `m` exactly when their difference,
viewed as a multivariate power series in one variable, has order at least `m`. -/
private theorem trunc_eq_trunc_iff_le_order_sub {y z : A⟦X⟧} {m : ℕ} :
    trunc m y = trunc m z ↔ (m : ℕ∞) ≤ MvPowerSeries.order (y - z) := by
  have hdeg (d : Unit →₀ ℕ) : d.degree = d () := by
    rw [Finsupp.unique_single d, Finsupp.degree_single, Finsupp.single_eq_same]
  rw [trunc_eq_trunc_iff]
  refine ⟨fun h => MvPowerSeries.nat_le_order fun d hd => ?_, fun h k hk => ?_⟩
  · rw [← coeff_def rfl, map_sub, sub_eq_zero]
    exact h _ (by rwa [hdeg] at hd)
  · rw [← sub_eq_zero, ← map_sub, coeff_def (s := Finsupp.single () k) (by simp)]
    exact MvPowerSeries.coeff_of_lt_order (h.trans_lt' (by simpa [hdeg] using hk))

/-- If `y` has constant coefficient `0` and the same truncation below degree `m` as `z`, then
`F(X, y)` and `F(X, z)` have the same truncation below degree `m`. -/
private theorem trunc_subst_pair_eq (F : MvPowerSeries (Fin 2) A) {y z : A⟦X⟧}
    (hy : constantCoeff y = 0) {m : ℕ} (h : trunc m y = trunc m z) :
    trunc m (F.subst ![(X : A⟦X⟧), y]) = trunc m (F.subst ![(X : A⟦X⟧), z]) := by
  rcases m.eq_zero_or_pos with rfl | hm
  · rw [trunc_zero', trunc_zero']
  have hz : constantCoeff z = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, ← coeff_eq_of_trunc_eq h hm,
      coeff_zero_eq_constantCoeff_apply, hy]
  have ha₀ (w : A⟦X⟧) (hw : constantCoeff w = 0) :
      ∀ i, MvPowerSeries.constantCoeff (![(X : A⟦X⟧), w] i) = 0 := by
    intro i
    fin_cases i
    · exact constantCoeff_X
    · exact hw
  have hs (w : A⟦X⟧) (hw : constantCoeff w = 0) :=
    MvPowerSeries.hasSubst_of_constantCoeff_zero (ha₀ w hw)
  -- Removing the constant term of `F` does not change the difference.
  set G := F - MvPowerSeries.C (MvPowerSeries.constantCoeff F)
  have hG : F.subst ![(X : A⟦X⟧), y] - F.subst ![(X : A⟦X⟧), z] =
      G.subst ![(X : A⟦X⟧), y] - G.subst ![(X : A⟦X⟧), z] := by
    rw [MvPowerSeries.subst_sub (hs y hy), MvPowerSeries.subst_sub (hs z hz),
      MvPowerSeries.subst_C, MvPowerSeries.subst_C]
    ring
  have hG1 : ((1 : ℕ) : ℕ∞) ≤ G.order := by
    rw [Nat.cast_one, MvPowerSeries.one_le_order_iff_constCoeff_eq_zero]
    simp [G]
  have hab : ∀ i, (m : ℕ∞) ≤ MvPowerSeries.order (![(X : A⟦X⟧), y] i - ![(X : A⟦X⟧), z] i) := by
    intro i
    fin_cases i
    · simp
    · exact trunc_eq_trunc_iff_le_order_sub.1 h
  rw [trunc_eq_trunc_iff_le_order_sub, hG]
  simpa using MvPowerSeries.le_order_subst_sub_subst hG1 (hs y hy) (hs z hz) (ha₀ y hy)
    (ha₀ z hz) hab

variable [Algebra ℚ A]

/-- **The linear equation** (Stanley EC1, Example 1.1.11; Goulden–Jackson, 1.1.5 (3)): the
solutions of `y' = a y` with `y(0) = c` are exactly `c exp (∫ a)`, where `∫ a` is the primitive
of `a` with constant coefficient `0`, `MvPowerSeries.primitive` in its one variable. For `c = 0`
the only solution is `0`. -/
theorem derivative_eq_mul_iff {a y : A⟦X⟧} {c : A} :
    d⁄dX y = a * y ∧ constantCoeff y = c ↔
      y = C c * (exp A).subst (MvPowerSeries.primitive () a : A⟦X⟧) := by
  rw [← primitive_def]
  set E : A⟦X⟧ := (exp A).subst (primitive a)
  have h0 : constantCoeff (primitive a) = 0 := constantCoeff_primitive a
  have hsol : constantCoeff (C c * E) = c ∧ d⁄dX (C c * E) = a * (C c * E) := by
    refine ⟨by simp [E, constantCoeff_subst_exp h0], ?_⟩
    rw [Derivation.leibniz, derivative_C, smul_zero, add_zero, smul_eq_mul,
      derivative_subst (HasSubst.of_constantCoeff_zero' h0), derivative_exp,
      derivative_primitive]
    ring
  have hu := existsUnique_derivative_eq_of_trunc_eq (a * ·) c fun _ _ _ _ _ h =>
    trunc_mul_eq_of_trunc_eq rfl h
  exact ⟨fun ⟨hy, hc⟩ => hu.unique ⟨hc, hy⟩ hsol, by rintro rfl; exact ⟨hsol.2, hsol.1⟩⟩

/-- **The equation `y' = F(x, y)`**: for a power series `F ∈ A⟦x, y⟧` in two variables (variables
`0 ↦ x`, `1 ↦ y`) there is exactly one `y` with `y(0) = 0` and `y' = F(x, y)`. -/
theorem existsUnique_derivative_eq_subst (F : MvPowerSeries (Fin 2) A) :
    ∃! y : A⟦X⟧, constantCoeff y = 0 ∧ d⁄dX y = F.subst ![(X : A⟦X⟧), y] :=
  existsUnique_derivative_eq_of_trunc_eq _ 0 fun _ _ hy _ _ h => trunc_subst_pair_eq F hy h

end CommRing

end PowerSeries
