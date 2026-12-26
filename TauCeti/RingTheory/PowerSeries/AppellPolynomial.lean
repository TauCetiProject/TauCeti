/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Polynomial.AevalDerivative
public import TauCeti.Combinatorics.Enumerative.ExponentialFormula
import TauCeti.RingTheory.PowerSeries.Rescale

/-!
# The Appell polynomials of a power series

A power series `f` over a commutative semiring `R` determines a sequence of polynomials
`Pₙ = f(D) Xⁿ = ∑_{k ≤ n} (n choose k) k! fₖ X^{n-k}`, where `f(D)` is the power series `f` in the
derivative `D` (`Polynomial.aevalDerivative`) and `fₖ` is the coefficient of `tᵏ` in `f`. This is
the *Appell sequence* of `f`: over a `ℚ`-algebra it is the sequence with exponential generating
function `∑ Pₙ(x) tⁿ/n! = f(t) e^{xt}`. The Bernoulli and the Euler polynomials, of every order, are
of this form, for `f` a power of `t/(eᵗ - 1)` and of `2/(eᵗ + 1)`.

Operations on `f` become operations on the polynomials: the product `f g` gives an addition formula,
the product with `e^{yt}` is the translation by `y`, and rescaling the variable of `f` is rescaling
the variable of the polynomials. So identities between Appell sequences reduce to identities
between power series over `R`.

## Main definitions

* `PowerSeries.appellPolynomial f n`: the `n`-th Appell polynomial `f(D) Xⁿ` of `f`.

## Main statements

* `PowerSeries.appellPolynomial_eq_sum`: the explicit formula.
* `PowerSeries.coeff_appellPolynomial`, `PowerSeries.appellPolynomial_eval_zero`: the coefficients
  and the value `n! fₙ` at `0`.
* `PowerSeries.coeff_appellPolynomial_eq_eval_zero`,
  `PowerSeries.appellPolynomial_eq_sum_eval_zero`: the coefficients and the expansion in terms of
  the values at `0`.
* `PowerSeries.monic_appellPolynomial`, `PowerSeries.natDegree_appellPolynomial`: `Pₙ` is monic if
  `f₀ = 1`, and has degree `n` if `f₀ ≠ 0`.
* `PowerSeries.derivative_appellPolynomial`: `Pₙ' = n Pₙ₋₁`.
* `PowerSeries.aeval_add_appellPolynomial_mul`: the addition formula for the polynomials of `f g`
  at `x + y`.
* `PowerSeries.egf_aeval_appellPolynomial`, `PowerSeries.mk_eval_appellPolynomial`: the generating
  function `f(t) e^{xt}`, at a point of a commutative `R`-algebra and at a point of `R`.
* `Polynomial.mk_aevalDerivative_coeff_rescale_exp`: the same for the operators `φ(D)`, that is
  `φ(D) e^{Xu} = φ(u) e^{Xu}` coefficientwise in `u`.
* `PowerSeries.appellPolynomial_rescale_exp_mul`: multiplying `f` by `e^{yt}` translates by `y`.
* `PowerSeries.appellPolynomial_rescale_comp_C_mul_X`: the polynomials of `f(ct)`.
* `PowerSeries.appellPolynomial_comp_neg_X_of_rescale_neg_one`: if `f(-t) = e^{at} f(t)`, then
  `Pₙ(-X) = (-1)ⁿ Pₙ(X + a)`.

## References

* S. Roman, *The Umbral Calculus*, Academic Press, 1984, Chapter 2 (Appell sequences).
* B. Braams, `lean-COMB` (<https://github.com/bjbraams/lean-COMB>),
  `COMB/Bernoulli/HigherOrder.lean`: the explicit formula, the generating function and the addition
  formula are adapted from there.
-/

public section

open Finset TauCeti
open scoped Nat

namespace PowerSeries

section CommSemiring

variable {R : Type*} [CommSemiring R]

/-- The `n`-th **Appell polynomial** of the power series `f = ∑ fₖ tᵏ`: the power series
`f(D) = ∑ fₖ Dᵏ` in the derivative `D`, applied to `Xⁿ`. Explicitly it is
`∑_{k ≤ n} (n choose k) k! fₖ X^{n-k}`, see `PowerSeries.appellPolynomial_eq_sum`. -/
noncomputable def appellPolynomial (f : R⟦X⟧) (n : ℕ) : Polynomial R :=
  Polynomial.aevalDerivative f (Polynomial.X ^ n)

/-- The `n`-th Appell polynomial of `f` is `f(D) Xⁿ`. -/
theorem appellPolynomial_def (f : R⟦X⟧) (n : ℕ) :
    f.appellPolynomial n = Polynomial.aevalDerivative f (Polynomial.X ^ n) :=
  (rfl)

/-- The explicit formula of the Appell polynomials: `Pₙ = ∑_{k ≤ n} (n choose k) k! fₖ X^{n-k}`. -/
theorem appellPolynomial_eq_sum (f : R⟦X⟧) (n : ℕ) :
    f.appellPolynomial n = ∑ k ∈ range (n + 1),
      Polynomial.C (((n.choose k * k ! : ℕ) : R) * coeff k f) * Polynomial.X ^ (n - k) := by
  rw [appellPolynomial_def, Polynomial.aevalDerivative_X_pow]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.mul_comm]

/-- The coefficients of the Appell polynomials. -/
theorem coeff_appellPolynomial (f : R⟦X⟧) (n i : ℕ) :
    (f.appellPolynomial n).coeff i =
      if i ≤ n then ((n.choose i * (n - i)! : ℕ) : R) * coeff (n - i) f else 0 := by
  rw [appellPolynomial_eq_sum, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  by_cases hi : i ≤ n
  · rw [ite_eq_left hi, sum_eq_single_of_mem (n - i) (mem_range_succ_iff.mpr (Nat.sub_le n i))]
    · rw [Nat.sub_sub_self hi, ite_eq_left rfl, Nat.choose_symm hi]
    · intro k hk hne
      rw [mem_range_succ_iff] at hk
      exact ite_eq_right (by omega)
  · rw [ite_eq_right hi]
    exact sum_eq_zero fun k _ ↦ ite_eq_right (by omega)

/-- The value at `0` of the `n`-th Appell polynomial of `f` is `n! fₙ`. -/
@[simp]
theorem appellPolynomial_eval_zero (f : R⟦X⟧) (n : ℕ) :
    (f.appellPolynomial n).eval 0 = n ! * coeff n f := by
  simp [← Polynomial.coeff_zero_eq_eval_zero, coeff_appellPolynomial]

/-- The coefficients of the Appell polynomials, in terms of the values at `0`. -/
theorem coeff_appellPolynomial_eq_eval_zero (f : R⟦X⟧) (n i : ℕ) :
    (f.appellPolynomial n).coeff i =
      if i ≤ n then (n.choose i : R) * (f.appellPolynomial (n - i)).eval 0 else 0 := by
  rw [appellPolynomial_eval_zero, coeff_appellPolynomial, Nat.cast_mul, mul_assoc]

/-- The expansion of the Appell polynomials at `0`: `Pₙ = ∑_{k ≤ n} (n choose k) Pₖ(0) X^{n-k}`. -/
theorem appellPolynomial_eq_sum_eval_zero (f : R⟦X⟧) (n : ℕ) :
    f.appellPolynomial n = ∑ k ∈ range (n + 1),
      Polynomial.C (n.choose k * (f.appellPolynomial k).eval 0) * Polynomial.X ^ (n - k) := by
  simp only [appellPolynomial_eval_zero, appellPolynomial_eq_sum f n, Nat.cast_mul, mul_assoc]

/-- The Appell polynomial of index `0` is the constant coefficient. -/
@[simp]
theorem appellPolynomial_zero_right (f : R⟦X⟧) :
    f.appellPolynomial 0 = Polynomial.C (constantCoeff f) := by
  simp [appellPolynomial_eq_sum]

/-- The Appell polynomials of the series `1` are the powers of `X`. -/
@[simp]
theorem appellPolynomial_one_left (n : ℕ) :
    (1 : R⟦X⟧).appellPolynomial n = Polynomial.X ^ n := by
  rw [appellPolynomial_def, map_one, one_apply_eq_self]

/-- The Appell polynomials of the series `0` are `0`. -/
@[simp]
theorem appellPolynomial_zero_left (n : ℕ) : (0 : R⟦X⟧).appellPolynomial n = 0 := by
  rw [appellPolynomial_def, map_zero, LinearMap.zero_apply]

/-- The Appell polynomials are additive in the power series. -/
@[simp]
theorem appellPolynomial_add (f g : R⟦X⟧) (n : ℕ) :
    (f + g).appellPolynomial n = f.appellPolynomial n + g.appellPolynomial n := by
  simp only [appellPolynomial_def, map_add, LinearMap.add_apply]

/-- The Appell polynomials commute with scalar multiplication of the power series. -/
@[simp]
theorem appellPolynomial_smul (c : R) (f : R⟦X⟧) (n : ℕ) :
    (c • f).appellPolynomial n = c • f.appellPolynomial n := by
  simp only [appellPolynomial_def, map_smul, LinearMap.smul_apply]

/-- Mapping the coefficients of a power series maps those of its Appell polynomials. -/
theorem appellPolynomial_map {S : Type*} [CommSemiring S] (φ : R →+* S) (f : R⟦X⟧) (n : ℕ) :
    (f.map φ).appellPolynomial n = (f.appellPolynomial n).map φ := by
  simp [appellPolynomial_eq_sum, Polynomial.map_sum]

/-- The `n`-th Appell polynomial has degree at most `n`. -/
theorem natDegree_appellPolynomial_le (f : R⟦X⟧) (n : ℕ) : (f.appellPolynomial n).natDegree ≤ n :=
  Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun i hi ↦ by
    rw [coeff_appellPolynomial, ite_eq_right hi.not_ge]

/-- The Appell polynomials of a series with constant coefficient `1` are monic. -/
theorem monic_appellPolynomial {f : R⟦X⟧} (hf : constantCoeff f = 1) (n : ℕ) :
    (f.appellPolynomial n).Monic :=
  Polynomial.monic_of_natDegree_le_of_coeff_eq_one n (natDegree_appellPolynomial_le f n)
    (by simp [coeff_appellPolynomial, hf])

/-- The `n`-th Appell polynomial of a series with nonzero constant coefficient has degree `n`. -/
theorem natDegree_appellPolynomial {f : R⟦X⟧} (hf : constantCoeff f ≠ 0) (n : ℕ) :
    (f.appellPolynomial n).natDegree = n :=
  Polynomial.natDegree_eq_of_le_of_coeff_ne_zero (natDegree_appellPolynomial_le f n)
    (by simpa [coeff_appellPolynomial] using hf)

/-- **Derivative of the Appell polynomials**: `Pₙ' = n Pₙ₋₁`. At `n = 0` both sides are `0`. -/
theorem derivative_appellPolynomial (f : R⟦X⟧) (n : ℕ) :
    Polynomial.derivative (f.appellPolynomial n) =
      (n : Polynomial R) * f.appellPolynomial (n - 1) := by
  rw [appellPolynomial_def f n, appellPolynomial_def f (n - 1),
    Polynomial.derivative_aevalDerivative, Polynomial.derivative_X_pow, ← Polynomial.smul_eq_C_mul,
    map_smul, Polynomial.smul_eq_C_mul, Polynomial.C_eq_natCast]

variable {A : Type*} [CommSemiring A] [Algebra R A]

/-- The values of the Appell polynomials of `f` at `x` are the binomial convolution of the
sequence `k! fₖ` and the powers of `x`. -/
theorem aeval_appellPolynomial (f : R⟦X⟧) (x : A) (n : ℕ) :
    Polynomial.aeval x (f.appellPolynomial n) =
      hurwitzMul (fun k ↦ (k ! : A) * algebraMap R A (coeff k f)) (fun k ↦ x ^ k) n := by
  simp [appellPolynomial_eq_sum, hurwitzMul_eq_sum_cast, mul_assoc]

/-- **Addition formula of the Appell polynomials**: if `Pₙ`, `Qₙ` are the Appell polynomials of `f`
and `g`, those of `f g` take at `x + y` the values `∑_{k ≤ n} (n choose k) Pₖ(x) Qₙ₋ₖ(y)`. -/
theorem aeval_add_appellPolynomial_mul (f g : R⟦X⟧) (x y : A) (n : ℕ) :
    Polynomial.aeval (x + y) ((f * g).appellPolynomial n) =
      ∑ k ∈ range (n + 1), (n.choose k : A) * Polynomial.aeval x (f.appellPolynomial k) *
        Polynomial.aeval y (g.appellPolynomial (n - k)) := by
  -- Both the coefficients of `f g` and the powers of `x + y` are binomial convolutions.
  have hpow : (fun k ↦ (x + y) ^ k) = hurwitzMul (fun k ↦ x ^ k) fun k ↦ y ^ k := by
    ext k
    rw [hurwitzMul_eq_sum_cast, add_pow]
    exact sum_congr rfl fun i _ ↦ by ring
  have hcoeff : (fun k ↦ (k ! : A) * algebraMap R A (coeff k (f * g))) =
      hurwitzMul (fun k ↦ (k ! : A) * algebraMap R A (coeff k f))
        fun k ↦ (k ! : A) * algebraMap R A (coeff k g) := by
    ext k
    rw [hurwitzMul_eq_sum_cast, coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk, map_sum,
      mul_sum]
    refine sum_congr rfl fun i hi ↦ ?_
    rw [← Nat.choose_mul_factorial_mul_factorial (mem_range_succ_iff.mp hi), map_mul]
    push_cast
    ring
  rw [← hurwitzMul_eq_sum_cast (fun k ↦ Polynomial.aeval x (f.appellPolynomial k))
    (fun k ↦ Polynomial.aeval y (g.appellPolynomial k))]
  simp only [aeval_appellPolynomial, hpow, hcoeff]
  rw [hurwitzMul_assoc, hurwitzMul_assoc, ← hurwitzMul_assoc _ (fun k ↦ x ^ k),
    hurwitzMul_comm _ (fun k ↦ x ^ k), hurwitzMul_assoc (fun k ↦ x ^ k)]

/-- The Appell polynomials of `f(ct)` at `cX` are `cⁿ` times those of `f`. -/
theorem appellPolynomial_rescale_comp_C_mul_X (f : R⟦X⟧) (c : R) (n : ℕ) :
    ((rescale c f).appellPolynomial n).comp (Polynomial.C c * Polynomial.X) =
      Polynomial.C (c ^ n) * f.appellPolynomial n := by
  simp only [appellPolynomial_eq_sum, Polynomial.sum_comp, mul_sum]
  refine sum_congr rfl fun k hk ↦ ?_
  rw [← Nat.add_sub_cancel' (mem_range_succ_iff.mp hk)]
  simp only [coeff_rescale, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.X_comp,
    Polynomial.pow_comp, Polynomial.C_mul, Polynomial.C_pow, Nat.add_sub_cancel_left]
  ring

end CommSemiring

section Rat

variable {R : Type*}

/-- The **generating function of the Appell polynomials** of `f` at a point `x` of an algebra `A`:
`∑ Pₙ(x) tⁿ/n! = f(t) e^{xt}` in `A⟦t⟧`. -/
theorem egf_aeval_appellPolynomial [CommSemiring R] {A : Type*} [CommRing A] [Algebra ℚ A]
    [Algebra R A] (f : R⟦X⟧) (x : A) :
    egf (fun n ↦ Polynomial.aeval x (f.appellPolynomial n)) =
      f.map (algebraMap R A) * rescale x (exp A) := by
  rw [funext (aeval_appellPolynomial f x), ← egf_mul_egf, ← rescale_exp_eq_egf]
  simp only [← coeff_map, egf_factorial_mul_coeff]

/-- The generating function of the Appell polynomials of `f` at a point `x` of `R`:
`∑ Pₙ(x) tⁿ/n! = f(t) e^{xt}`. -/
theorem mk_eval_appellPolynomial [CommRing R] [Algebra ℚ R] (f : R⟦X⟧) (x : R) :
    mk (fun n ↦ algebraMap ℚ R (1 / n !) * (f.appellPolynomial n).eval x) =
      f * rescale x (exp R) := by
  have h := egf_aeval_appellPolynomial f x
  rw [Algebra.algebraMap_self, map_id, id_eq] at h
  rw [← h]
  ext n
  simp

/-- Multiplying a power series by `e^{yt}` translates its Appell polynomials by `y`. -/
theorem appellPolynomial_rescale_exp_mul [CommRing R] [Algebra ℚ R] (f : R⟦X⟧) (y : R) (n : ℕ) :
    (rescale y (exp R) * f).appellPolynomial n =
      (f.appellPolynomial n).comp (Polynomial.X + Polynomial.C y) := by
  refine congrFun (egf_injective (a₁ := (rescale y (exp R) * f).appellPolynomial)
    (a₂ := fun n ↦ (f.appellPolynomial n).comp (Polynomial.X + Polynomial.C y)) ?_) n
  have h := egf_aeval_appellPolynomial (rescale y (exp R) * f) (Polynomial.X : Polynomial R)
  simp only [Polynomial.aeval_X_left_apply] at h
  simp only [Polynomial.comp_eq_aeval, egf_aeval_appellPolynomial]
  rw [h, ← exp_mul_exp_eq_exp_add, map_mul, ← rescale_map, map_exp, Polynomial.algebraMap_eq]
  ring

/-- **Reflection of the Appell polynomials**: if `f(-t) = e^{at} f(t)`, then
`Pₙ(-X) = (-1)ⁿ Pₙ(X + a)`. -/
theorem appellPolynomial_comp_neg_X_of_rescale_neg_one [CommRing R] [Algebra ℚ R] {f : R⟦X⟧}
    {a : R} (h : rescale (-1) f = rescale a (exp R) * f) (n : ℕ) :
    (f.appellPolynomial n).comp (-Polynomial.X) =
      (-1) ^ n * (f.appellPolynomial n).comp (Polynomial.X + Polynomial.C a) := by
  have hn := appellPolynomial_rescale_comp_C_mul_X (rescale (-1) f) (-1) n
  rw [rescale_neg_one_rescale_neg_one, h, appellPolynomial_rescale_exp_mul] at hn
  simpa only [map_neg, map_one, neg_one_mul, map_pow] using hn

end Rat

end PowerSeries

namespace Polynomial

/-- **Power series in the derivative on the exponential generating series.** Coefficientwise in
`u`, the operator `φ (D)` maps `e^(X u) = ∑ₘ Xᵐ uᵐ / m!` to `φ (u) e^(X u)`. -/
theorem mk_aevalDerivative_coeff_rescale_exp {R : Type*} [CommRing R] [Algebra ℚ R]
    (φ : PowerSeries R) :
    PowerSeries.mk (fun m ↦ aevalDerivative φ
        (PowerSeries.coeff m (PowerSeries.rescale X (PowerSeries.exp R[X])))) =
      PowerSeries.map C φ * PowerSeries.rescale X (PowerSeries.exp R[X]) := by
  rw [← algebraMap_eq, ← PowerSeries.egf_aeval_appellPolynomial]
  ext1 m
  rw [PowerSeries.coeff_mk, coeff_egf, PowerSeries.coeff_rescale, PowerSeries.coeff_exp,
    mul_comm (X ^ m), ← Algebra.smul_def, ← Algebra.smul_def, map_rat_smul, aeval_X_left_apply,
    PowerSeries.appellPolynomial_def]

end Polynomial
