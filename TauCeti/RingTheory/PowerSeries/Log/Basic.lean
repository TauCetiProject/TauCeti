/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.PowerSeries.Expand
public import Mathlib.RingTheory.PowerSeries.Log
public import TauCeti.RingTheory.MvPowerSeries.Log
public import TauCeti.RingTheory.PowerSeries.Exp.Subst
public import TauCeti.RingTheory.PowerSeries.Substitution
import TauCeti.RingTheory.PowerSeries.Basic

/-!
# Formal logarithms of power series

For a power series `f` with constant coefficient one, Mathlib's `PowerSeries.logOf f` is the
formal expansion of `log f`. This file defines its formal derivative and records the
characteristic identity

`logDeriv f * f = derivative f`.

Thus over a field it is the usual quotient `f' / f`. The multiplicative identity is more general:
it needs only a commutative ring over the rationals, because the constant coefficient one makes
`f - 1` a valid substitution into the logarithm series.

The file also truncates Mathlib's formal identity `(log A).subst (exp A - 1) = X` to polynomials:
composing the truncations of the two series gives `X` below both truncation degrees. Evaluating
these polynomial identities is how the identity `log (exp x) = x` is proved at points where the
two series converge and the part of higher degree of the composites, evaluated at `x`, tends to
zero as the truncation degrees grow, for instance on the deep ideals of a `p`-adic field.
Convergence of the two series does not suffice: at `x = 2πi` over `ℂ` the series `exp x - 1` sums to
`0`, and so does the logarithm series there.

Finally, the file shows that `logOf` and substitution into `exp` are inverse bijections between
power series with constant coefficient one and power series without constant term, and that
`logOf` turns products into sums. It commutes with changes of coefficients, so it respects
congruences of coefficients modulo an ideal; for a ring of power series in a second variable `q`,
this says that the `qᵐ`-coefficients of `log f` only depend on those of `f` up to `qᵐ`.
A logarithm of the form `∑ sₙ Xⁿ / n` is recognized from the logarithmic derivative
`∑ sₙ₊₁ Xⁿ`. This computes the logarithms of `1 - c X` and of
`1 - a X + q X²`, the latter through the sequence `t` with `t₀ = 2`, `t₁ = a` and
`tₙ₊₂ = a tₙ₊₁ - q tₙ`, without factoring the quadratic. Exponentiating gives rationality of
`exp (∑ (1 + qⁿ - tₙ) Xⁿ / n)`: this is the shape of the zeta function of an elliptic curve over a
finite field with `q` elements whose point counts are `1 + qⁿ - tₙ`.

## Main definitions

* `PowerSeries.logDeriv`: the formal derivative of `PowerSeries.logOf`.

## Main results

In the rules for `log` below, the series `f` and `g` under `log` have constant coefficient one. In
`log (exp g) = g` and in the logarithmic derivative of `exp g`, the series `g` has no constant term.

* `PowerSeries.coeff_logDeriv`: the coefficient formula for the formal logarithmic derivative.
* `PowerSeries.logDeriv_mul`: the product identity characterizing the logarithmic derivative.
* `PowerSeries.derivative_logOf_mk_one_mul_one_sub_X`: `(log (1 / (1 - X)))' (1 - X) = 1`,
  where `mk 1 = ∑ Xⁿ` is the series `1 / (1 - X)`.
* `PowerSeries.logDeriv_eq_derivative_mul_inv`: the quotient form over a field.
* `PowerSeries.coeff_trunc_log_comp_trunc_exp_sub_one`: the identity `log (exp X) = X`, truncated
  to polynomials: the composite of the truncations of the two series agrees with `X` below both
  truncation degrees.
* `PowerSeries.coeff_exp_sub_one_of_ne_zero`, `PowerSeries.coeff_log_eq_neg_one_pow_div`: over a
  field, the coefficients `1 / n!` of `exp - 1` in degrees `n ≥ 1`, and `(-1) ^ (n + 1) / n` of the
  logarithm series.
* `PowerSeries.coeff_exp_sub_one_mul_pow`: over a field, the `n`-th term `xⁿ / n!` of `exp - 1`
  at `x`, which vanishes in degree zero.
* `PowerSeries.logOf_eq_mvPowerSeries_logOf`: `logOf` is the case of one variable of
  `MvPowerSeries.logOf`, from which its algebraic rules follow.
* `PowerSeries.subst_exp_logOf` and `PowerSeries.logOf_subst_exp`: `exp (log f) = f` and
  `log (exp g) = g`.
* `PowerSeries.coeff_one_logOf`, `PowerSeries.coeff_two_logOf`: the linear
  coefficient of `log f` is that of `f`, and the quadratic one is `c₂ - c₁² / 2`, for the
  coefficients `cₙ` of `f`.
* `PowerSeries.logDeriv_subst_exp`: the logarithmic derivative of `exp g` is `g'`.
* `PowerSeries.subst_exp_inj`: substitution into `exp` is injective on series without constant
  term.
* `PowerSeries.logOf_mul`: `log (f g) = log f + log g`.
* `PowerSeries.logOf_pow`: `log (f ^ n) = n log f`.
* `PowerSeries.logOf_rescale`, `PowerSeries.logOf_expand`, `PowerSeries.logOf_subst`: `log`
  commutes with rescaling, expansion and substitution of a series without constant term;
  `PowerSeries.mvPowerSeries_logOf_subst` allows a substituted series in several variables.
* `PowerSeries.map_logOf`, `PowerSeries.map_subst_exp`: the formal logarithm and substitution
  into `exp` commute with ring homomorphisms between `ℚ`-algebras.
* `PowerSeries.coeff_logOf_sub_mem`: if two series with constant coefficient one are congruent
  modulo an ideal, coefficient by coefficient, so are their logarithms.
* `PowerSeries.coeff_logOf_one_sub`: `log (1 - g) = -∑ gᵏ / k` for a series `g` with constant
  coefficient `0`, coefficient by coefficient.
* `PowerSeries.logOf_eq_mk_iff`: `log f = ∑ sₙ Xⁿ / n` exactly when `(∑ sₙ₊₁ Xⁿ) f = f'`.
* `PowerSeries.derivative_subst_exp_mk_inv_smul` and
  `PowerSeries.X_mul_derivative_subst_exp_mk_inv_smul`: the differential equations of
  `exp (∑ sₙ Xⁿ / n)` for an arbitrary sequence `s`.
* `PowerSeries.succ_mul_coeff_subst_exp_mk_inv_smul`,
  `PowerSeries.coeff_one_subst_exp_mk_inv_smul` and
  `PowerSeries.coeff_two_subst_exp_mk_inv_smul`: its coefficient recurrence and first two
  coefficients.
* `PowerSeries.logOf_one_sub_C_mul_X`, `PowerSeries.logOf_one_sub_C_mul_X_pow`, and
  `PowerSeries.logOf_one_sub_C_mul_X_add_C_mul_X_sq`: the logarithms of `1 - c X`, `1 - c X ^ j`,
  and `1 - a X + q X²`.
* `PowerSeries.subst_exp_mul_one_sub_C_mul_X`: `exp (∑ cⁿ Xⁿ / n) (1 - c X) = 1`.
* `PowerSeries.subst_exp_mul_prod_one_sub_C_mul_X`: the same for finitely many `uₖ`,
  `exp (∑ₙ (∑ₖ uₖⁿ) Xⁿ / n) ∏ₖ (1 - uₖ X) = 1`.
* `PowerSeries.subst_exp_mul_one_sub_X_mul_one_sub_C_mul_X`:
  `exp (∑ (1 + qⁿ - tₙ) Xⁿ / n) (1 - X) (1 - q X) = 1 - a X + q X²`.

## References

* [J. H. Silverman, *The Arithmetic of Elliptic Curves*][silverman2009], V.2.
-/

public section

namespace PowerSeries

variable {A : Type*} [CommRing A] [Algebra ℚ A]

/-- The **formal logarithmic derivative** of a power series: the derivative of
`PowerSeries.logOf f`. When `f` has constant coefficient one, this is characterized by
`PowerSeries.logDeriv_mul`. -/
noncomputable def logDeriv (f : A⟦X⟧) : A⟦X⟧ :=
  d⁄dX (logOf f)

/-- The formal logarithmic derivative is the derivative of the formal logarithm. -/
theorem logDeriv_def (f : A⟦X⟧) :
    logDeriv f = d⁄dX (logOf f) := by
  rw [logDeriv]

/-- Coefficients of the formal logarithmic derivative are the shifted coefficients of the formal
logarithm, multiplied by their positive degree. -/
theorem coeff_logDeriv (f : A⟦X⟧) (n : ℕ) :
    coeff n (logDeriv f) = coeff (n + 1) (logOf f) * (n + 1) := by
  rw [logDeriv, coeff_derivative]

/-- The logarithm of a power series in one variable is the case of one variable of
`MvPowerSeries.logOf`. -/
theorem logOf_eq_mvPowerSeries_logOf (f : A⟦X⟧) : logOf f = MvPowerSeries.logOf f := by
  rw [logOf_eq, MvPowerSeries.logOf_def]

/-- The formal logarithmic derivative of a power series with constant coefficient one satisfies
`(log f)' * f = f'`. -/
theorem logDeriv_mul (f : A⟦X⟧) (hf : constantCoeff f = 1) :
    logDeriv f * f = d⁄dX f := by
  rw [constantCoeff_eq] at hf
  -- `PowerSeries.derivative` is by definition the partial derivative in the unique variable.
  rw [logDeriv, logOf_eq_mvPowerSeries_logOf, derivative]
  exact MvPowerSeries.pderiv_logOf_mul hf _

/-- The derivative of `log (1 / (1 - X))`, the logarithm of the geometric series `mk 1 = ∑ Xⁿ`,
is the inverse of `1 - X`. -/
theorem derivative_logOf_mk_one_mul_one_sub_X :
    d⁄dX (logOf (mk 1 : A⟦X⟧)) * (1 - X) = 1 := by
  have hlog := logDeriv_mul (mk 1 : A⟦X⟧) (by simp)
  have hgeom : (mk 1 : A⟦X⟧) * (1 - X) = 1 := mk_one_mul_one_sub_eq_one A
  have hder := congrArg (d⁄dX) hgeom
  simp only [Derivation.leibniz, map_sub, derivative_X, Derivation.map_one_eq_zero,
    smul_eq_mul] at hder
  rw [logDeriv_def] at hlog
  linear_combination (1 - d⁄dX (logOf (mk 1 : A⟦X⟧)) * (1 - X)) * hgeom +
    (1 - X) ^ 2 * hlog + (1 - X) * hder

/-- Over a field, the formal logarithmic derivative of a power series with constant coefficient
one is the quotient `f' / f`. -/
theorem logDeriv_eq_derivative_mul_inv {k : Type*} [Field k] [Algebra ℚ k]
    (f : k⟦X⟧) (hf : constantCoeff f = 1) :
    logDeriv f = d⁄dX f * f⁻¹ := by
  have hunit : IsUnit f := isUnit_iff_constantCoeff.mpr (hf ▸ isUnit_one)
  apply hunit.mul_right_cancel
  rw [logDeriv_mul f hf, mul_assoc, f.inv_mul_cancel (by simp [hf]), mul_one]

/-- Below degrees `M` and `N`, composing the truncation of the logarithm series below degree `M`
after the truncation of `exp - 1` below degree `N` gives `X`: this is the truncated form of
`PowerSeries.subst_log_exp_sub_one`. It evaluates the identity `log (exp x) = x` at a point where
the two series converge and the part of higher degree of the composites, evaluated at `x`, tends to
zero as `M` and `N` grow. -/
theorem coeff_trunc_log_comp_trunc_exp_sub_one {M N k : ℕ} (hM : k < M) (hN : k < N) :
    ((trunc M (log A)).comp (trunc N (exp A - 1))).coeff k =
      (Polynomial.X : Polynomial A).coeff k := by
  rw [coeff_trunc_comp_trunc _ (by simp) hM hN, subst_log_exp_sub_one, Polynomial.coeff_X,
    coeff_X]

/-- Over a field, the coefficient of `exp - 1` in degree `n ≠ 0` is `1 / n!`. -/
theorem coeff_exp_sub_one_of_ne_zero {k : Type*} [Field k] [Algebra ℚ k] {n : ℕ} (hn : n ≠ 0) :
    coeff n (exp k - 1) = (n.factorial : k)⁻¹ := by
  simp [coeff_exp, coeff_one, hn]

/-- Over a field, the `n`-th term of the series `exp - 1` at `x` is `x ^ n / n!`, except in degree
zero, where it vanishes. -/
theorem coeff_exp_sub_one_mul_pow {k : Type*} [Field k] [Algebra ℚ k] (n : ℕ) (x : k) :
    coeff n (exp k - 1) * x ^ n = if n = 0 then 0 else x ^ n / (n.factorial : k) := by
  split_ifs with hn
  · simp [hn]
  · simp [coeff_exp_sub_one_of_ne_zero hn, div_eq_inv_mul]

/-- Over a field, the coefficient of the logarithm series in degree `n` is `(-1) ^ (n + 1) / n`;
in degree zero both sides vanish. -/
theorem coeff_log_eq_neg_one_pow_div {k : Type*} [Field k] [Algebra ℚ k] (n : ℕ) :
    coeff n (log k) = (-1) ^ (n + 1) / (n : k) := by
  rw [coeff_log]
  split_ifs with hn
  · simp [hn]
  · simp [-eq_ratCast]

/-! ## Logarithm and exponential as inverse operations -/

/-- The derivative of `∑ sₙ Xⁿ / n` is `∑ sₙ₊₁ Xⁿ`. The constant term `s₀` plays no role. The
coefficients `sₙ` lie in any algebra `S` over the `ℚ`-algebra `A`, which need not itself carry a
`ℚ`-module structure; the scalar `1 / n` acts through its image in `A`. -/
theorem derivative_mk_inv_smul {S : Type*} [CommRing S] [Algebra A S] (s : ℕ → S) :
    d⁄dX (mk fun n ↦ algebraMap ℚ A (n : ℚ)⁻¹ • s n) = mk fun n ↦ s (n + 1) := by
  ext n
  -- The factor `n + 1` cancels against the scalar `(n + 1)⁻¹`, already in `ℚ`.
  have hn : ((n + 1 : ℕ) : A) * algebraMap ℚ A ((n + 1 : ℕ) : ℚ)⁻¹ = 1 := by
    rw [← map_natCast (algebraMap ℚ A), ← map_mul,
      mul_inv_cancel₀ (Nat.cast_ne_zero.mpr n.succ_ne_zero), map_one]
  rw [coeff_derivative, coeff_mk, coeff_mk, ← Nat.cast_add_one]
  -- Express the factor `n + 1` as a scalar of `A`, next to `(n + 1)⁻¹`.
  rw [← nsmul_eq_mul', ← Nat.cast_smul_eq_nsmul A, smul_smul, hn, one_smul]

/-- A power series with constant coefficient one has logarithm `∑ sₙ Xⁿ / n` exactly when
`∑ sₙ₊₁ Xⁿ` is its logarithmic derivative, that is, when `(∑ sₙ₊₁ Xⁿ) * f = f'`. -/
theorem logOf_eq_mk_iff {f : A⟦X⟧} (hf : constantCoeff f = 1) (s : ℕ → A) :
    logOf f = (mk fun n ↦ (n : ℚ)⁻¹ • s n) ↔ (mk fun n ↦ s (n + 1)) * f = d⁄dX f := by
  have : HasUniqueDiv A := .of_module_rat A
  have hunit : IsUnit f := isUnit_iff_constantCoeff.mpr (hf ▸ isUnit_one)
  have hs : (mk fun n ↦ (n : ℚ)⁻¹ • s n) = mk fun n ↦ algebraMap ℚ A (n : ℚ)⁻¹ • s n := by
    simp only [algebraMap_smul]
  rw [← logDeriv_mul f hf, hs]
  refine ⟨fun h ↦ by rw [logDeriv, h, derivative_mk_inv_smul], fun h ↦ ?_⟩
  refine derivative.ext ?_ ?_
  · rw [derivative_mk_inv_smul, ← logDeriv_def]
    exact (hunit.mul_right_cancel h).symm
  · simp [constantCoeff_logOf hf]

/-- The formal exponential undoes the formal logarithm: `exp (log f) = f` when `f` has constant
coefficient one. -/
@[simp]
theorem subst_exp_logOf {f : A⟦X⟧} (hf : constantCoeff f = 1) :
    (exp A).subst (logOf f) = f := by
  rw [constantCoeff_eq] at hf
  rw [logOf_eq_mvPowerSeries_logOf, MvPowerSeries.subst_exp_logOf hf]

/-- The formal logarithm undoes the formal exponential: `log (exp g) = g` when `g` has no constant
term. -/
@[simp]
theorem logOf_subst_exp {g : A⟦X⟧} (hg : constantCoeff g = 0) :
    logOf ((exp A).subst g) = g := by
  rw [constantCoeff_eq] at hg
  rw [logOf_eq_mvPowerSeries_logOf, MvPowerSeries.logOf_subst_exp hg]

/-- The series `log f` has the same linear coefficient as `f`. -/
theorem coeff_one_logOf {f : A⟦X⟧} (hf : constantCoeff f = 1) :
    coeff 1 (logOf f) = coeff 1 f := by
  conv_rhs => rw [← subst_exp_logOf hf]
  rw [coeff_one_subst (by simp [constantCoeff_logOf hf]), coeff_exp]
  simp

/-- The quadratic coefficient of `log f` is `c₂ - c₁² / 2`, for the coefficients `cₙ` of `f`. -/
theorem coeff_two_logOf {f : A⟦X⟧} (hf : constantCoeff f = 1) :
    coeff 2 (logOf f) = coeff 2 f - (2 : ℚ)⁻¹ • coeff 1 f ^ 2 := by
  have h := coeff_two_subst (constantCoeff_logOf hf) (exp A)
  rw [subst_exp_logOf hf, coeff_one_logOf hf] at h
  simp [h, coeff_exp, Algebra.smul_def]

/-- For any sequence `s`, the series `E = exp (∑ sₙ Xⁿ / n)` satisfies
`E' = (∑ sₙ₊₁ Xⁿ) * E`. The value `s₀` does not contribute. -/
theorem derivative_subst_exp_mk_inv_smul (s : ℕ → A) :
    d⁄dX ((exp A).subst (mk fun n ↦ (n : ℚ)⁻¹ • s n)) =
      (mk fun n ↦ s (n + 1)) * (exp A).subst (mk fun n ↦ (n : ℚ)⁻¹ • s n) := by
  symm
  exact (logOf_eq_mk_iff (constantCoeff_subst_exp (by simp)) s).mp
    (logOf_subst_exp (by simp))

/-- Multiplying the differential equation of `exp (∑ sₙ Xⁿ / n)` by `X` expresses it
using the positive-degree terms of the unshifted sequence. -/
theorem X_mul_derivative_subst_exp_mk_inv_smul (s : ℕ → A) :
    X * d⁄dX ((exp A).subst (mk fun n ↦ (n : ℚ)⁻¹ • s n)) =
      (exp A).subst (mk fun n ↦ (n : ℚ)⁻¹ • s n) *
        mk (fun n ↦ if n = 0 then 0 else s n) := by
  have h : X * (mk fun n ↦ s (n + 1)) = mk (fun n ↦ if n = 0 then 0 else s n) := by
    simpa using (eq_X_mul_shift_add_const (mk fun n ↦ if n = 0 then 0 else s n)).symm
  rw [derivative_subst_exp_mk_inv_smul, ← mul_assoc, h, mul_comm]

/-- The coefficients of `E = exp (∑ sₙ Xⁿ / n)` satisfy
`(n + 1) * [X^(n + 1)] E = ∑_{j = 0}^n s (j + 1) * [X^(n - j)] E`. -/
theorem succ_mul_coeff_subst_exp_mk_inv_smul (s : ℕ → A) (n : ℕ) :
    (n + 1 : A) * coeff (n + 1) ((exp A).subst (mk fun m ↦ (m : ℚ)⁻¹ • s m)) =
      ∑ j ∈ Finset.range (n + 1), s (j + 1) *
        coeff (n - j) ((exp A).subst (mk fun m ↦ (m : ℚ)⁻¹ • s m)) := by
  have h := congrArg (coeff n) (derivative_subst_exp_mk_inv_smul s)
  rw [coeff_derivative, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h
  simpa only [coeff_mk, mul_comm] using h

/-- The linear coefficient of `exp (∑ sₙ Xⁿ / n)` is `s₁`. -/
@[simp]
theorem coeff_one_subst_exp_mk_inv_smul (s : ℕ → A) :
    coeff 1 ((exp A).subst (mk fun n ↦ (n : ℚ)⁻¹ • s n)) = s 1 := by
  simpa using succ_mul_coeff_subst_exp_mk_inv_smul s 0

/-- The quadratic coefficient of `exp (∑ sₙ Xⁿ / n)` is `(s₁² + s₂) / 2`,
with division expressed as a rational scalar action over any commutative `ℚ`-algebra. -/
@[simp]
theorem coeff_two_subst_exp_mk_inv_smul (s : ℕ → A) :
    coeff 2 ((exp A).subst (mk fun n ↦ (n : ℚ)⁻¹ • s n)) =
      (2 : ℚ)⁻¹ • (s 1 ^ 2 + s 2) := by
  have h := succ_mul_coeff_subst_exp_mk_inv_smul s 1
  calc
    _ = (2 : ℚ)⁻¹ • ((2 : ℚ) •
        coeff 2 ((exp A).subst (mk fun n ↦ (n : ℚ)⁻¹ • s n))) := by simp
    _ = _ := by
      congr 1
      simpa [Finset.sum_range_succ, two_smul, add_mul, pow_two] using h

/-- The logarithmic derivative of `exp g` is `g'` when `g` has no constant term. -/
@[simp]
theorem logDeriv_subst_exp {g : A⟦X⟧} (hg : constantCoeff g = 0) :
    logDeriv ((exp A).subst g) = d⁄dX g := by
  rw [logDeriv, logOf_subst_exp hg]

/-- The formal logarithm is injective on power series with constant coefficient one. -/
theorem logOf_inj {f g : A⟦X⟧} (hf : constantCoeff f = 1) (hg : constantCoeff g = 1) :
    logOf f = logOf g ↔ f = g := by
  rw [constantCoeff_eq] at hf hg
  rw [logOf_eq_mvPowerSeries_logOf, logOf_eq_mvPowerSeries_logOf, MvPowerSeries.logOf_inj hf hg]

/-- Substitution into the formal exponential is injective on power series without constant
term. -/
theorem subst_exp_inj {f g : A⟦X⟧} (hf : constantCoeff f = 0) (hg : constantCoeff g = 0) :
    (exp A).subst f = (exp A).subst g ↔ f = g :=
  ⟨fun h ↦ by rw [← logOf_subst_exp hf, h, logOf_subst_exp hg], fun h ↦ h ▸ rfl⟩

/-- The formal logarithm turns products into sums: `log (f g) = log f + log g` when `f` and `g`
have constant coefficient one. -/
theorem logOf_mul {f g : A⟦X⟧} (hf : constantCoeff f = 1) (hg : constantCoeff g = 1) :
    logOf (f * g) = logOf f + logOf g := by
  rw [constantCoeff_eq] at hf hg
  simp only [logOf_eq_mvPowerSeries_logOf, MvPowerSeries.logOf_mul hf hg]

/-- The formal logarithm of `1` is `0`. -/
@[simp]
theorem logOf_one : logOf (1 : A⟦X⟧) = 0 := by
  rw [logOf_eq_mvPowerSeries_logOf, MvPowerSeries.logOf_one]

/-- The formal logarithm turns finite products into sums, when every factor has constant
coefficient one. -/
theorem logOf_prod {ι : Type*} {s : Finset ι} {f : ι → A⟦X⟧}
    (hf : ∀ i ∈ s, constantCoeff (f i) = 1) :
    logOf (∏ i ∈ s, f i) = ∑ i ∈ s, logOf (f i) := by
  simp only [constantCoeff_eq] at hf
  simp only [logOf_eq_mvPowerSeries_logOf, MvPowerSeries.logOf_prod hf]

/-- The formal logarithm turns powers into multiples: `log (f ^ n) = n log f` when `f` has
constant coefficient one. -/
theorem logOf_pow {f : A⟦X⟧} (hf : constantCoeff f = 1) (n : ℕ) :
    logOf (f ^ n) = n • logOf f := by
  rw [constantCoeff_eq] at hf
  rw [logOf_eq_mvPowerSeries_logOf, logOf_eq_mvPowerSeries_logOf, MvPowerSeries.logOf_pow hf]

/-- The formal logarithm commutes with rescaling when the constant coefficient is one. -/
theorem logOf_rescale (q : A) {f : A⟦X⟧} (hf : constantCoeff f = 1) :
    logOf (rescale q f) = rescale q (logOf f) := by
  rw [constantCoeff_eq] at hf
  rw [logOf_eq_mvPowerSeries_logOf, logOf_eq_mvPowerSeries_logOf, rescale_eq, rescale_eq,
    MvPowerSeries.logOf_rescale _ hf]

/-- The formal logarithm commutes with expansion when the constant coefficient is one. -/
theorem logOf_expand (p : ℕ) (hp : p ≠ 0) {f : A⟦X⟧} (hf : constantCoeff f = 1) :
    logOf (expand p hp f) = expand p hp (logOf f) := by
  rw [constantCoeff_eq] at hf
  rw [logOf_eq_mvPowerSeries_logOf, logOf_eq_mvPowerSeries_logOf, expand,
    MvPowerSeries.logOf_expand p hp hf]

/-- The formal logarithm of a series `f` in one variable with constant coefficient one commutes with
the substitution of a series `g` in several variables for the variable of `f`. -/
theorem mvPowerSeries_logOf_subst {τ : Type*} {f : A⟦X⟧} {g : MvPowerSeries τ A}
    (hf : constantCoeff f = 1) (hg : HasSubst g) :
    MvPowerSeries.logOf (f.subst g) = (logOf f).subst g := by
  rw [constantCoeff_eq] at hf
  rw [logOf_eq_mvPowerSeries_logOf, subst_def, subst_def, MvPowerSeries.logOf_subst hg.const hf]

/-- The formal logarithm commutes with substitution of a substitutable series `g` (for instance
one without constant term): `log (f (g)) = (log f) (g)` when `f` has constant coefficient one. -/
theorem logOf_subst {f g : A⟦X⟧} (hf : constantCoeff f = 1) (hg : HasSubst g) :
    logOf (f.subst g) = (logOf f).subst g := by
  rw [logOf_eq_mvPowerSeries_logOf, mvPowerSeries_logOf_subst hf hg]

/-- The formal logarithm commutes with ring homomorphisms between `ℚ`-algebras, on power series
with constant coefficient one. -/
theorem map_logOf {B : Type*} [CommRing B] [Algebra ℚ B] (φ : A →+* B) {f : A⟦X⟧}
    (hf : constantCoeff f = 1) : map φ (logOf f) = logOf (map φ f) := by
  rw [constantCoeff_eq] at hf
  rw [logOf_eq_mvPowerSeries_logOf, logOf_eq_mvPowerSeries_logOf, map_eq_mvPowerSeries_map,
    MvPowerSeries.map_logOf φ hf]

/-- Coefficientwise ring homomorphisms commute with substituting into `PowerSeries.exp`. -/
theorem map_subst_exp {B : Type*} [CommRing B] [Algebra ℚ B] (φ : A →+* B) {a : A⟦X⟧}
    (ha : HasSubst a) :
    map φ ((exp A).subst a) = (exp B).subst (map φ a) := by
  have h : map φ ((exp A).subst a) = (map φ (exp A)).subst (map φ a) := map_subst ha _
  rw [h, map_exp]

/-- **The formal logarithm respects congruences of coefficients.** If the coefficients of two
power series with constant coefficient one are congruent modulo an ideal `I`, then so are the
coefficients of their logarithms. -/
theorem coeff_logOf_sub_mem {I : Ideal A} {f g : A⟦X⟧} (hf : constantCoeff f = 1)
    (hg : constantCoeff g = 1) (h : ∀ n, coeff n f - coeff n g ∈ I) (n : ℕ) :
    coeff n (logOf f) - coeff n (logOf g) ∈ I := by
  have hfg : map (Ideal.Quotient.mk I) f = map (Ideal.Quotient.mk I) g := by
    ext n
    simpa [Ideal.Quotient.eq] using h n
  have := congrArg (coeff n) (by rw [map_logOf _ hf, map_logOf _ hg, hfg] :
    map (Ideal.Quotient.mk I) (logOf f) = map (Ideal.Quotient.mk I) (logOf g))
  simpa [Ideal.Quotient.eq] using this

/-- If `g` has constant coefficient `0`, then `log (1 - g) = -∑ gᵏ / k`. The terms with `k > n` do
not contribute to the coefficient of `Xⁿ`. -/
theorem coeff_logOf_one_sub {g : A⟦X⟧} (hg : constantCoeff g = 0) (n : ℕ) :
    coeff n (logOf (1 - g)) =
      -∑ k ∈ Finset.range (n + 1), (k : ℚ)⁻¹ • coeff n (g ^ k) := by
  rw [constantCoeff_eq] at hg
  rw [logOf_eq_mvPowerSeries_logOf, coeff, MvPowerSeries.coeff_logOf_one_sub hg,
    Finsupp.degree_single]

/-! ## Logarithms of linear and quadratic polynomials -/

/-- The logarithm of `1 - c X` is `-∑ cⁿ Xⁿ / n`. -/
theorem logOf_one_sub_C_mul_X (c : A) :
    logOf (1 - C c * X) = mk fun n ↦ (n : ℚ)⁻¹ • -c ^ n := by
  rw [logOf_eq_mk_iff (by simp), mul_sub, mul_one, mul_comm _ (C c * X), mul_assoc]
  ext (_ | n) <;> simp [coeff_succ_X_mul, pow_succ, mul_comm]

/-- The logarithm of `1 - c X ^ j` (`j ≠ 0`) is the `j`-fold expansion of `-∑ cⁿ Xⁿ / n`. -/
theorem logOf_one_sub_C_mul_X_pow (c : A) {j : ℕ} (hj : j ≠ 0) :
    logOf (1 - C c * X ^ j) = expand j hj (mk fun n ↦ (n : ℚ)⁻¹ • -c ^ n) := by
  have hexp : expand j hj (1 - C c * X) = 1 - C c * X ^ j := by simp [expand_C]
  rw [← hexp, logOf_expand j hj (by simp), logOf_one_sub_C_mul_X]

/-- The logarithm of `1 - a X + q X²` is `-∑ tₙ Xⁿ / n`, where `t` is the sequence with `t₀ = 2`,
`t₁ = a` and `tₙ₊₂ = a tₙ₊₁ - q tₙ`. If `1 - a X + q X²` factors as `(1 - α X)(1 - β X)`, then
`tₙ = αⁿ + βⁿ`; the recurrence describes the same sequence without such a factorization. -/
theorem logOf_one_sub_C_mul_X_add_C_mul_X_sq (a q : A) {t : ℕ → A} (h₀ : t 0 = 2) (h₁ : t 1 = a)
    (h : ∀ n, t (n + 2) = a * t (n + 1) - q * t n) :
    logOf (1 - C a * X + C q * X ^ 2) = mk fun n ↦ (n : ℚ)⁻¹ • -t n := by
  rw [logOf_eq_mk_iff (by simp), mul_add, mul_sub, mul_one, mul_comm _ (C a * X),
    mul_comm _ (C q * X ^ 2), mul_assoc, mul_assoc]
  ext (_ | _ | n)
  · simp [h₁]
  · simp [coeff_succ_X_mul, coeff_X_pow_mul', coeff_X, h, h₀, h₁]
  · simp [coeff_succ_X_mul, coeff_X_pow_mul', coeff_X, h (n + 1)]

/-! ## Exponentials of power sums -/

/-- The formal identity `exp (∑ cⁿ Xⁿ / n) = (1 - c X)⁻¹`, stated without inverses. -/
theorem subst_exp_mul_one_sub_C_mul_X (c : A) :
    (exp A).subst (mk fun n ↦ (n : ℚ)⁻¹ • c ^ n) * (1 - C c * X) = 1 := by
  have hL : constantCoeff (mk fun n ↦ (n : ℚ)⁻¹ • c ^ n : A⟦X⟧) = 0 := by simp
  rw [← logOf_inj (by simp [hL]) constantCoeff_one, logOf_mul (constantCoeff_subst_exp hL)
    (by simp), logOf_subst_exp hL, logOf_one_sub_C_mul_X, logOf_one]
  ext n
  simp

/-- The formal identity `exp (∑ₙ (∑ₖ uₖⁿ) Xⁿ / n) = ∏ₖ (1 - uₖ X)⁻¹` for a finite family `u`, stated
without inverses. -/
theorem subst_exp_mul_prod_one_sub_C_mul_X {κ : Type*} (s : Finset κ) (u : κ → A) :
    (exp A).subst (mk fun n ↦ (n : ℚ)⁻¹ • ∑ k ∈ s, u k ^ n) * ∏ k ∈ s, (1 - C (u k) * X) = 1 := by
  have h : (mk fun n ↦ (n : ℚ)⁻¹ • ∑ k ∈ s, u k ^ n) =
      ∑ k ∈ s, mk fun n ↦ (n : ℚ)⁻¹ • u k ^ n := by
    ext n
    simp [Finset.smul_sum]
  rw [h, TauCeti.subst_exp_sum fun k _ ↦ .of_constantCoeff_zero' (by simp),
    ← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one fun k _ ↦ subst_exp_mul_one_sub_C_mul_X (u k)

/-- **Rationality of an exponential of power sums.** Let `t` satisfy `t₀ = 2`, `t₁ = a` and
`tₙ₊₂ = a tₙ₊₁ - q tₙ`. Then
`exp (∑ (1 + qⁿ - tₙ) Xⁿ / n) = (1 - a X + q X²) / ((1 - X) (1 - q X))`, stated without inverses.

Over a finite field with `q` elements, the zeta function of an elliptic curve with Frobenius
trace `a` has this shape, so this is its rationality once the point counts are expressed through
the trace recurrence. -/
theorem subst_exp_mul_one_sub_X_mul_one_sub_C_mul_X (a q : A) {t : ℕ → A} (h₀ : t 0 = 2)
    (h₁ : t 1 = a) (h : ∀ n, t (n + 2) = a * t (n + 1) - q * t n) :
    (exp A).subst (mk fun n ↦ (n : ℚ)⁻¹ • (1 + q ^ n - t n)) * ((1 - X) * (1 - C q * X)) =
      1 - C a * X + C q * X ^ 2 := by
  have hL : constantCoeff (mk fun n ↦ (n : ℚ)⁻¹ • (1 + q ^ n - t n) : A⟦X⟧) = 0 := by simp
  have hX : (1 - X : A⟦X⟧) = 1 - C 1 * X := by rw [map_one, one_mul]
  rw [← logOf_inj (by simp [hL]) (by simp), logOf_mul (constantCoeff_subst_exp hL) (by simp),
    logOf_mul (by simp) (by simp), logOf_subst_exp hL, hX, logOf_one_sub_C_mul_X,
    logOf_one_sub_C_mul_X, logOf_one_sub_C_mul_X_add_C_mul_X_sq a q h₀ h₁ h]
  ext n
  simp only [map_add, coeff_mk, one_pow, ← smul_add]
  congr 1
  ring

end PowerSeries
