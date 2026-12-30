/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Rat
public import Mathlib.RingTheory.Adjoin.Basic
public import Mathlib.RingTheory.Derivation.MapCoeffs
public import Mathlib.RingTheory.MvPolynomial.Basic
public import Mathlib.RingTheory.PowerSeries.Derivative
public import Mathlib.RingTheory.PowerSeries.Expand
public import TauCeti.Algebra.Module.Submodule.Saturation
import Mathlib.Algebra.CharP.Invertible
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Tactic.FieldSimp
import TauCeti.Data.Nat.Factorial.NatCast
import TauCeti.RingTheory.PowerSeries.HasseDeriv.Basic

/-!
# Derivative identities for power series

For a power series `v` over a commutative semiring and `e, n : ℕ` with `e ≠ 0`,

`e • coeff (e * (n + 1)) (v ^ (n + 1)) = coeff (e * (n + 1) - 1) (v ^ n * v')`,

and for all `e, n : ℕ` (including `e = 0`),

`e • coeff (e * (n + 1)) (v ^ (n + 1)) = coeff (e * (n + 1)) (X * (v ^ n * v'))`.

Over a ring in which `n + 1` is not a zero divisor this is the coefficient of
`X ^ (e * (n + 1) - 1)` in `(v ^ (n + 1))' = (n + 1) v ^ n v'`, divided by `n + 1`. The identity
holds over every commutative semiring because both sides are polynomials with natural-number
coefficients in the coefficients of `v`; the proof specializes the generic power series with
coefficients the variables of `MvPolynomial ℕ ℕ`.

In positive characteristic `p` the division by `n + 1` is unavailable when `p ∣ n + 1`, and this
identity is what replaces it. Applied to the inverse of a unit `u ∈ R⟦X⟧ˣ` over a commutative ring,
since `(u⁻¹)' = -(u⁻¹)² u'`, it yields the universal coefficient identity

`(e : R) * coeff (e * k) (u ^ (-k)) + coeff (e * k - 1) (u ^ (-k - 1) * u') = 0`

for `e, k ≥ 1`, which governs the behaviour of residues under a substitution `X ↦ φ` of order `e`.

Substitution by a series satisfying `a' = w(a)` intertwines the weighted derivative
`w d/dX` to the ordinary derivative. The iterated chain rule then reads the constant coefficient
of an iterated weighted derivative as a factorial-scaled coefficient after substitution.

## Main results

* `PowerSeries.derivative_subst_of_derivative_eq_subst`: the weighted chain rule for a
  substitution satisfying `a' = w(a)`.
* `PowerSeries.iterate_derivative_subst`,
  `PowerSeries.constantCoeff_iterate_of_derivative_subst`: iteration and coefficient extraction
  for an operator intertwined with the derivative by substitution.
* `PowerSeries.coeff_eq_smul_constantCoeff_of_derivative_eq`: over a `ℚ`-algebra, the coefficients
  of a family of power series on which an operator acts as the derivative.
* `PowerSeries.derivative_map`: the derivative commutes with change of coefficients;
  `PowerSeries.derivative_restrictScalars_mapAlgHom` is the form for the derivative as a
  `k`-derivation and a `k`-algebra homomorphism, and `PowerSeries.iterate_derivative_map` the one
  for iterated derivatives.
* `PowerSeries.derivative_rescale`: the chain rule `(f(a X))' = a f'(a X)` for rescaling.
* `PowerSeries.derivative_mk_inv_factorial_smul`: the derivative of an exponential generating
  series `∑ₙ (cₙ / n!) Xⁿ` shifts the sequence `c`.
* `PowerSeries.rescale_X_mul_derivative`, `PowerSeries.evalNegHom_X_mul_derivative`: rescaling
  and negating the variable commute with the Euler operator `X * d⁄dX`.
* `PowerSeries.X_mul_derivative_mul`: the product rule for the Euler operator `X * d⁄dX`.
* `PowerSeries.X_mul_derivative_multiset_prod_rescale`: if `Q G = X Q'`, the logarithmic
  derivative of `∏_{x ∈ s} Q(x t)` is `∑ₘ gₘ pₘ(s) tᵐ`, with `pₘ(s)` the power sums of `s`.
* `PowerSeries.X_mul_derivative_expand`: the Euler operator `X * d⁄dX` commutes with `X ↦ Xᵖ` up to
  the factor `p`.
* `PowerSeries.derivative_pow_char`: in characteristic `p` the derivative of a `p`-th power
  vanishes.
* `PowerSeries.constantCoeff_eq_zero_of_pow_eq_X_pow_mul`: an `n`-th root of `X ^ n F` has no
  constant term if neither `n` nor the constant coefficient of `F` is a zero divisor.
* `PowerSeries.exists_C_add_X_pow_sub_one_eq_X_mul`: if `ζ ^ a = 1` and `a` is a unit, then
  `(ζ + X) ^ a - 1` is `X` times a unit.
* `PowerSeries.iterate_derivative_coe`: iterated derivatives of a polynomial are computed as
  polynomials.
* `PowerSeries.coeff_iterate_derivative_eq_descFactorial`: the `M`-th coefficient of `f⁽ⁱ⁾` is
  `(M + i) (M + i - 1) ⋯ (M + 1)` times the `(M + i)`-th coefficient of `f`.
* `PowerSeries.iterate_derivative_eq_zero_of_natCast_eq_zero`: if a positive integer `p` vanishes
  in `R`, then `(d⁄dX)^[p] = 0` on `R⟦X⟧`.
* `PowerSeries.coeff_X_pow_mul_iterate_derivative`, `PowerSeries.coeff_X_mul_derivative`,
  `PowerSeries.coeff_sub_smul_X_mul_derivative`, `PowerSeries.sub_smul_X_mul_derivative_eq_iff`:
  coefficient action of `Xⁱ f⁽ⁱ⁾`, `X * d⁄dX`, and `f ↦ f - c • (X * d⁄dX f)`, and explicit
  characterization of formal solutions to `f - c • (X * d⁄dX f) = u` over a field.
* `PowerSeries.derivative_algebraMap_polynomial`, `PowerSeries.derivative_polynomial_smul`: the
  derivative of the image of a polynomial, and the Leibniz rule for the action of `R[X]` on
  `A⟦X⟧`.
* `PowerSeries.derivative_aeval_polynomial`: the chain rule
  `(P(X, g))' = Q(X, g) + P_Y(X, g) g'` for a polynomial `P` with coefficients in `R[X]`, where `Q`
  differentiates the coefficients of `P`.
* `PowerSeries.smul_derivative_mem_adjoin`, `PowerSeries.exists_smul_iterate_derivative_mem_adjoin`:
  if `r f′ ∈ R[X][f]`, then `R[X][f]` is stable under `r • d⁄dX`. If `R` has no zero divisors and
  `r ≠ 0`, every derivative of `f` has a nonzero `R[X]`-multiple in `R[X][f]`.
* `PowerSeries.polynomial_map_algebraMap_smul`: the actions of `R[X]` and `S[X]` on `A⟦X⟧` agree
  along a scalar tower `R → S → A`.
* `PowerSeries.algebraMap_polynomial_mem_nonZeroDivisors`: over a field, the image of a nonzero
  polynomial in `A⟦X⟧` is not a zero divisor.
* `PowerSeries.map_polynomial_smul`: a change of coefficients of `A⟦X⟧` that is compatible with the
  maps from `R` commutes with the action of `R[X]`.
* `PowerSeries.coeff_addMonoidAlgebraMap_smul`: applying an `R`-linear functional on `A` to the
  coefficients of a polynomial over `A` commutes with the action on series over `R`.
* `PowerSeries.polynomial_C_smul`, `PowerSeries.polynomial_X_smul`,
  `PowerSeries.polynomial_X_pow_smul`, `PowerSeries.polynomial_monomial_smul`: under the action
  of `R[X]` on `A⟦X⟧`, constants act as scalars, `Xʲ` as multiplication by `Xʲ`, and `a Xʲ` as
  `a` times multiplication by `Xʲ`.
* `PowerSeries.smul_derivative_mem`: a submodule over `R[X]` stable under `p • d⁄dX` contains
  `(p * r ^ 2) • x'` whenever it contains `r • x`.
* `PowerSeries.iterate_derivative_mem_saturation`: if differentiation maps an `R[X]`-submodule `N`
  into its saturation, then it maps the saturation of `N` into itself.
* `PowerSeries.derivative_mem_saturation_span_adjoin`: a criterion on generators for
  differentiation to map a submodule over a subalgebra `R[X][s]` of `A⟦X⟧` into its saturation.
* `PowerSeries.coeff_eq_zero_of_derivative_eq_zero`: in prime characteristic `p`, a series
  with zero derivative is supported on degrees divisible by `p`.
* `PowerSeries.nsmul_coeff_mul_succ_pow_succ_eq_coeff_X_mul_pow_mul_derivative`,
  `PowerSeries.nsmul_coeff_mul_succ_pow_succ_eq_coeff_pow_mul_derivative`:
  `e • coeff (e * (n + 1)) (v ^ (n + 1)) = coeff (e * (n + 1) - 1) (v ^ n * v')` for `e ≠ 0`, and
  its `X *`-shifted form for all `e`.
* `PowerSeries.coeff_succ_pow_succ_eq_coeff_pow_mul_derivative`: the `e = 1` case
  `coeff (n + 1) (v ^ (n + 1)) = coeff n (v ^ n * v')`.
* `PowerSeries.eq_of_X_mul_derivative_eq_mul`: with unique division by positive integers, a series
  with prescribed logarithmic derivative `X f' / f` is determined by its constant coefficient;
  `PowerSeries.coeff_eq_coeff_of_X_mul_derivative_eq_mul_of_lt` is the version below a given
  degree.
* `PowerSeries.X_mul_derivative_mk_eq_mul_C_mul_X_iff`: `X f' = f · u X` for `f = ∑ γₖ Xᵏ` exactly
  when `(k + 1) γ_{k+1} = u γ_k`.
* `PowerSeries.mul_coeff_val_zpow_neg_add_coeff_val_zpow_neg_sub_one_mul_derivative_eq_zero`:
  for a unit `u : R⟦X⟧ˣ` over a commutative ring and `e, k ≥ 1`,
  `(e : R) * coeff (e * k) (u ^ (-k)) + coeff (e * k - 1) (u ^ (-k - 1) * u') = 0`.
* `PowerSeries.X_pow_dvd_X_mul_derivative_sub`: `X * d⁄dX` preserves congruence modulo
  `X ^ (n + 1)`.
* `PowerSeries.coeff_X_mul_derivative_sub_C_mul`,
  `PowerSeries.X_pow_dvd_X_mul_derivative_sub_C_mul`: the shifted Euler operator
  `A ↦ X * d⁄dX A - C c * A` multiplies the `n`-th coefficient by `n - c` and preserves
  divisibility by `X ^ n`.
* `PowerSeries.xLogDeriv`, `PowerSeries.toAdd_xLogDeriv`: `X` times the logarithmic derivative,
  `u ↦ X * u' * u⁻¹`, as a homomorphism from the units of `R⟦X⟧` to the additive group of `R⟦X⟧`,
  over any commutative ring.
* `PowerSeries.X_pow_dvd_X_mul_derivative_prod_sub_mul_sum`: if `X f_i' ≡ f_i P_i` modulo `X ^ m`
  for every factor, then `X (∏ f_i)' ≡ (∏ f_i) ∑ P_i` modulo `X ^ m`.
* `PowerSeries.signedLogDerivCoeff`: signed coefficients of `u′ * u⁻¹` for unit power series
  over any commutative ring, without rational logarithms.
* `PowerSeries.signedLogDerivCoeff_mul`, `PowerSeries.signedLogDerivCoeff_prod`,
  `PowerSeries.signedLogDerivCoeff_inv`, and `PowerSeries.signedLogDerivCoeff_div`: signed
  coefficients turn products into sums, inverses into negatives, and quotients into differences.
* `PowerSeries.eq_of_mul_derivative_eq_mul`: over a commutative ring with `HasUniqueDiv`, a series
  `P` solving `u * d⁄dX P = w * P` for `u` with non-zero-divisor constant coefficient is uniquely
  determined by `constantCoeff P`.

`PowerSeries.smul_derivative_mem_adjoin` is adapted
from B. Braams, `lean-COMB`, file `COMB/DFinite/Algebraic.lean`
(<https://github.com/bjbraams/lean-COMB>).
-/

public section

namespace PowerSeries

section CommSemiring

variable {R S : Type*} [CommSemiring R] [CommSemiring S]

/-- The derivative of power series commutes with change of coefficients. -/
@[simp]
theorem derivative_map (φ : R⟦X⟧) (f : R →+* S) : d⁄dX (map f φ) = map f (d⁄dX φ) := by
  ext n
  simp [coeff_derivative]

/-- Iterated derivatives of power series commute with change of coefficients. -/
@[simp]
theorem iterate_derivative_map (φ : R⟦X⟧) (f : R →+* S) (m : ℕ) :
    (d⁄dX)^[m] (map f φ) = map f ((d⁄dX)^[m] φ) :=
  (Function.Semiconj.iterate_right (f := map f) (ga := d⁄dX) (gb := d⁄dX)
    (fun g ↦ (derivative_map g f).symm) m φ).symm

/-- The derivative, as a `k`-derivation of power series over a `k`-algebra, commutes with change of
coefficients along a `k`-algebra homomorphism. -/
theorem derivative_restrictScalars_mapAlgHom {k : Type*} [CommSemiring k] [Algebra k R]
    [Algebra k S] (φ : R →ₐ[k] S) (f : R⟦X⟧) :
    d⁄dX.restrictScalars k (mapAlgHom φ f) = mapAlgHom φ (d⁄dX.restrictScalars k f) := by
  simp only [Derivation.restrictScalars_apply, mapAlgHom_apply, derivative_map]

/-- **The chain rule for rescaling**: the derivative of `f(a X)` is `a f'(a X)`. -/
theorem derivative_rescale (φ : R⟦X⟧) (a : R) : d⁄dX (rescale a φ) = C a * rescale a (d⁄dX φ) := by
  ext n
  simp only [coeff_derivative, coeff_rescale, coeff_C_mul]
  ring

/-- Iterated derivatives of a polynomial, viewed as a power series, are computed as
polynomials. -/
theorem iterate_derivative_coe (p : Polynomial R) (m : ℕ) :
    (d⁄dX)^[m] (p : R⟦X⟧) = ((Polynomial.derivative^[m] p : Polynomial R) : R⟦X⟧) := by
  induction m with
  | zero => rfl
  | succ m ih => rw [Function.iterate_succ_apply', ih, derivative_coe,
      Function.iterate_succ_apply']

/-- The `M`-th coefficient of the `i`-th derivative is the falling factorial
`(M + i) (M + i - 1) ⋯ (M + 1)` times the `(M + i)`-th coefficient. -/
theorem coeff_iterate_derivative_eq_descFactorial (f : R⟦X⟧) (i M : ℕ) :
    coeff M ((d⁄dX)^[i] f) = (M + i).descFactorial i * coeff (M + i) f := by
  rw [coeff_iterate_derivative, Nat.add_descFactorial_eq_ascFactorial]

/-- If a positive integer `p` vanishes in `R`, then the `p`-th derivative of every series over
`R` vanishes, since every coefficient of `f⁽ᵖ⁾` is a multiple of `p!`. -/
theorem iterate_derivative_eq_zero_of_natCast_eq_zero {p : ℕ} (hp : p ≠ 0) (hpR : (p : R) = 0)
    (f : R⟦X⟧) : (d⁄dX)^[p] f = 0 := by
  rw [← factorial_smul_hasseDeriv, ← Nat.cast_smul_eq_nsmul R,
    Nat.cast_factorial_eq_zero_of_le (Nat.pos_of_ne_zero hp) hpR le_rfl, zero_smul]

/-- Multiplying the `i`-th derivative by `Xⁱ` multiplies the `M`-th coefficient by the falling
factorial `M (M - 1) ⋯ (M - i + 1)`. -/
theorem coeff_X_pow_mul_iterate_derivative (f : R⟦X⟧) (i M : ℕ) :
    coeff M (X ^ i * (d⁄dX)^[i] f) = M.descFactorial i * coeff M f := by
  rw [coeff_X_pow_mul']
  split_ifs with h
  · rw [coeff_iterate_derivative_eq_descFactorial, Nat.sub_add_cancel h]
  · rw [Nat.descFactorial_eq_zero_iff_lt.mpr (not_le.mp h), Nat.cast_zero, zero_mul]

/-- Multiplying the derivative by `X` multiplies the `n`-th coefficient by `n`. -/
theorem coeff_X_mul_derivative (f : R⟦X⟧) (n : ℕ) :
    coeff n (X * d⁄dX f) = n * coeff n f := by
  have h := coeff_X_pow_mul_iterate_derivative f 1 n
  rwa [pow_one, Function.iterate_one, Nat.descFactorial_one] at h

/-- In characteristic `p`, the derivative of a `p`-th power vanishes. In particular the Euler
operator `X * d⁄dX` kills every `p`-th power, although `f ^ p` itself may be nonzero. -/
theorem derivative_pow_char (p : ℕ) [CharP R p] (f : R⟦X⟧) : d⁄dX (f ^ p) = 0 := by
  rw [derivative_pow, ← map_natCast (C (R := R)), CharP.cast_eq_zero, map_zero, zero_mul,
    zero_mul]

/-- Rescaling commutes with the Euler operator `X * d⁄dX`. -/
theorem rescale_X_mul_derivative (a : R) (φ : R⟦X⟧) :
    rescale a (X * d⁄dX φ) = X * d⁄dX (rescale a φ) := by
  ext n
  rw [coeff_rescale, coeff_X_mul_derivative, coeff_X_mul_derivative, coeff_rescale]
  ring

/-- The product rule for the Euler operator `X * d⁄dX`, in multiplicative form. -/
theorem X_mul_derivative_mul (f g : R⟦X⟧) :
    X * d⁄dX (f * g) = X * d⁄dX f * g + f * (X * d⁄dX g) := by
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  ring

/-- The shifted coefficient identity when `n + 1` can be cancelled. -/
private theorem nsmul_coeff_mul_succ_pow_succ_eq_coeff_X_mul_pow_mul_derivative_of_hasUniqueDiv
    [HasUniqueDiv R] (v : R⟦X⟧)
    (e n : ℕ) :
    e • coeff (e * (n + 1)) (v ^ (n + 1)) = coeff (e * (n + 1)) (X * (v ^ n * d⁄dX v)) := by
  rcases eq_or_ne e 0 with rfl | he
  · simp [coeff_zero_X_mul]
  · obtain ⟨m, hm⟩ := Nat.exists_eq_add_one_of_ne_zero (mul_ne_zero he (Nat.succ_ne_zero n))
    rw [hm, coeff_succ_X_mul]
    have h := coeff_derivative (v ^ (n + 1)) m
    rw [derivative_pow, Nat.add_sub_cancel, mul_assoc, ← map_natCast (C (R := R)), coeff_C_mul,
      ← Nat.cast_add_one, ← hm] at h
    apply nsmul_right_injective (Nat.succ_ne_zero n)
    simp only [nsmul_eq_mul]
    rw [← hm, Nat.succ_eq_add_one, h]
    push_cast
    ring

/-- For a power series `v` over any commutative semiring and `e, n : ℕ`, `e` times the coefficient
of `X ^ (e * (n + 1))` in `v ^ (n + 1)` is the coefficient of `X ^ (e * (n + 1))` in
`X * (v ^ n * v')`. -/
theorem nsmul_coeff_mul_succ_pow_succ_eq_coeff_X_mul_pow_mul_derivative
    (v : R⟦X⟧) (e n : ℕ) :
    e • coeff (e * (n + 1)) (v ^ (n + 1)) = coeff (e * (n + 1)) (X * (v ^ n * d⁄dX v)) := by
  -- Specialize the identity for the generic power series over `MvPolynomial ℕ ℕ`, which has
  -- no additive torsion.
  let V : (MvPolynomial ℕ ℕ)⟦X⟧ := mk fun i ↦ MvPolynomial.X i
  let f : MvPolynomial ℕ ℕ →+* R := MvPolynomial.eval₂Hom (Nat.castRingHom R) fun i ↦ coeff i v
  have hV : map f V = v := by
    ext i
    simp [V, f]
  have h := congrArg f
    (nsmul_coeff_mul_succ_pow_succ_eq_coeff_X_mul_pow_mul_derivative_of_hasUniqueDiv V e n)
  rwa [map_nsmul, ← coeff_map, ← coeff_map, (map f).map_pow, (map f).map_mul, map_X,
    (map f).map_mul, (map f).map_pow, ← derivative_map, hV] at h

/-- For `e ≠ 0`, `e` times the coefficient of `X ^ (e * (n + 1))` in `v ^ (n + 1)` is the
coefficient of `X ^ (e * (n + 1) - 1)` in `v ^ n * v'`, over any commutative semiring. -/
theorem nsmul_coeff_mul_succ_pow_succ_eq_coeff_pow_mul_derivative (v : R⟦X⟧) {e : ℕ} (he : e ≠ 0)
    (n : ℕ) :
    e • coeff (e * (n + 1)) (v ^ (n + 1)) = coeff (e * (n + 1) - 1) (v ^ n * d⁄dX v) := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_one_of_ne_zero (mul_ne_zero he (Nat.succ_ne_zero n))
  rw [nsmul_coeff_mul_succ_pow_succ_eq_coeff_X_mul_pow_mul_derivative, hm, coeff_succ_X_mul,
    Nat.add_sub_cancel]

/-- The coefficient of `X ^ (n + 1)` in `v ^ (n + 1)` is the coefficient of `X ^ n` in
`v ^ n * v'`, over any commutative semiring. -/
theorem coeff_succ_pow_succ_eq_coeff_pow_mul_derivative (v : R⟦X⟧) (n : ℕ) :
    coeff (n + 1) (v ^ (n + 1)) = coeff n (v ^ n * d⁄dX v) := by
  simpa using nsmul_coeff_mul_succ_pow_succ_eq_coeff_pow_mul_derivative v one_ne_zero n

/-- **Uniqueness of a series with prescribed logarithmic derivative, below a given degree.** Over
a commutative semiring with unique division by positive integers, if `X f' = f P` and `X g' = g P`
hold in degrees below `n`, for a series `P` without constant term, and `f`, `g` have the same
constant coefficient, then `f` and `g` agree in degrees below `n`: comparing `k`-th coefficients
gives `k f_k = ∑_{i + j = k, j ≥ 1} f_i P_j`. -/
theorem coeff_eq_coeff_of_X_mul_derivative_eq_mul_of_lt [HasUniqueDiv R] {f g P : R⟦X⟧} {n : ℕ}
    (hP : constantCoeff P = 0) (hf : ∀ k < n, coeff k (X * d⁄dX f) = coeff k (f * P))
    (hg : ∀ k < n, coeff k (X * d⁄dX g) = coeff k (g * P))
    (h₀ : constantCoeff f = constantCoeff g) {k : ℕ} (hk : k < n) : coeff k f = coeff k g := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    rcases k with _ | k
    · simpa using h₀
    have hsum : coeff (k + 1) (g * P) = coeff (k + 1) (f * P) := by
      rw [coeff_mul, coeff_mul]
      refine Finset.sum_congr rfl fun p hp => ?_
      rcases Nat.eq_zero_or_pos p.2 with h2 | h2
      · simp [h2, hP]
      · have := Finset.mem_antidiagonal.1 hp
        rw [ih p.1 (by omega) (by omega)]
    refine nsmul_right_injective (M := R) (Nat.succ_ne_zero k) ?_
    simp only [nsmul_eq_mul]
    rw [← coeff_X_mul_derivative, ← coeff_X_mul_derivative, hf _ hk, hg _ hk, hsum]

/-- **Uniqueness of a series with prescribed logarithmic derivative.** Over a commutative
semiring with unique division by positive integers, a power series `f` with `X f' = f P`, for a
series `P` without constant term, is determined by `P` and its constant coefficient: comparing
`k`-th coefficients gives `k f_k = ∑_{i + j = k, j ≥ 1} f_i P_j`. -/
theorem eq_of_X_mul_derivative_eq_mul [HasUniqueDiv R] {f g P : R⟦X⟧} (hP : constantCoeff P = 0)
    (hf : X * d⁄dX f = f * P) (hg : X * d⁄dX g = g * P) (h₀ : constantCoeff f = constantCoeff g) :
    f = g := by
  ext k
  exact coeff_eq_coeff_of_X_mul_derivative_eq_mul_of_lt hP (fun k _ ↦ by rw [hf])
    (fun k _ ↦ by rw [hg]) h₀ k.lt_succ_self

/-- A power series `∑ γₖ Xᵏ` satisfies `X f' = f · u X` exactly when its coefficients satisfy
`(k + 1) γ_{k+1} = u γ_k`, the recursion of the divided powers `uᵏ / k!`. -/
theorem X_mul_derivative_mk_eq_mul_C_mul_X_iff {γ : ℕ → R} {u : R} :
    X * d⁄dX (mk γ) = mk γ * (C u * X) ↔ ∀ k, (k + 1) • γ (k + 1) = u * γ k := by
  have hc : ∀ k, coeff (k + 1) (mk γ * (C u * X)) = u * γ k := fun k => by
    rw [← mul_assoc, coeff_succ_mul_X, mul_comm, coeff_C_mul, coeff_mk]
  rw [PowerSeries.ext_iff]
  refine ⟨fun h k => ?_, fun h k => ?_⟩
  · rw [← hc, ← h, coeff_X_mul_derivative, coeff_mk, nsmul_eq_mul]
  · rcases k with _ | k
    · simp
    · rw [hc, ← h, coeff_X_mul_derivative, coeff_mk, nsmul_eq_mul]

open scoped Nat in
/-- The derivative of an exponential generating series `∑ₙ (cₙ / n!) Xⁿ` shifts its sequence:
it is `∑ₙ (cₙ₊₁ / n!) Xⁿ`. -/
@[simp]
theorem derivative_mk_inv_factorial_smul [Module ℚ R] (c : ℕ → R) :
    d⁄dX (mk fun n ↦ (n ! : ℚ)⁻¹ • c n) = mk fun n ↦ (n ! : ℚ)⁻¹ • c (n + 1) := by
  ext n
  rw [coeff_derivative, coeff_mk, coeff_mk, mul_comm, ← Nat.cast_succ, ← nsmul_eq_mul,
    ← Nat.cast_smul_eq_nsmul ℚ, smul_smul, Nat.factorial_succ]
  congr 1
  push_cast
  field_simp

end CommSemiring

section CommRing

variable {R : Type*} [CommRing R]

/-- Negating the variable commutes with the Euler operator `X * d⁄dX`. -/
theorem evalNegHom_X_mul_derivative (φ : R⟦X⟧) :
    evalNegHom (X * d⁄dX φ) = X * d⁄dX (evalNegHom φ) :=
  rescale_X_mul_derivative (-1) φ

/-- The Euler operator `X * d⁄dX` commutes with the expansion `X ↦ Xᵖ` up to the factor `p`. -/
theorem X_mul_derivative_expand (p : ℕ) (hp : p ≠ 0) (f : R⟦X⟧) :
    X * d⁄dX (expand p hp f) = (p : R⟦X⟧) * expand p hp (X * d⁄dX f) := by
  ext m
  rw [coeff_X_mul_derivative, ← map_natCast C p, coeff_C_mul, coeff_expand, coeff_expand]
  split_ifs with h
  · obtain ⟨j, rfl⟩ := h
    rw [Nat.mul_div_cancel_left j (Nat.pos_of_ne_zero hp), coeff_X_mul_derivative]
    push_cast
    ring
  · rw [mul_zero, mul_zero]

/-- An operator intertwined with the derivative by substitution satisfies the iterated chain
rule. -/
theorem iterate_derivative_subst {a : R⟦X⟧} {D : R⟦X⟧ → R⟦X⟧}
    (hD : ∀ f, d⁄dX (subst a f) = subst a (D f)) (f : R⟦X⟧) (n : ℕ) :
    d⁄dX^[n] (subst a f) = subst a (D^[n] f) := by
  have h : Function.Semiconj (subst a) D derivative := fun f ↦ (hD f).symm
  exact (h.iterate_right n f).symm

/-- If substitution by a series with zero constant coefficient intertwines an operator with the
ordinary derivative, the constant coefficient of its `n`-th iterate is `n !` times the `n`-th
coefficient after substitution. -/
theorem constantCoeff_iterate_of_derivative_subst {a : R⟦X⟧} {D : R⟦X⟧ → R⟦X⟧}
    (ha : constantCoeff a = 0) (hD : ∀ f, d⁄dX (subst a f) = subst a (D f))
    (f : R⟦X⟧) (n : ℕ) :
    constantCoeff (D^[n] f) = n.factorial * coeff n (subst a f) := by
  have hconst : constantCoeff (subst a (D^[n] f)) = constantCoeff (D^[n] f) := by
    rw [constantCoeff_eq, constantCoeff_subst_of_constantCoeff_zero ha,
      Algebra.algebraMap_self, RingHom.id_apply]
  rw [← hconst, ← iterate_derivative_subst hD, constantCoeff_iterate_derivative]

/-- **Taylor's formula for a family of power series** `G c` over a `ℚ`-algebra on which an operator
`T` acts as the derivative, `(G c)' = G (T c)`: the `n`-th coefficient of `G c` is the constant
coefficient of `G (Tⁿ c)` divided by `n !`. -/
theorem coeff_eq_smul_constantCoeff_of_derivative_eq [Algebra ℚ R] {C : Type*} {T : C → C}
    {G : C → R⟦X⟧} (hG : ∀ c, d⁄dX (G c) = G (T c)) (c : C) (n : ℕ) :
    coeff n (G c) = (n.factorial : ℚ)⁻¹ • constantCoeff (G (T^[n] c)) := by
  have h : Function.Semiconj G T derivative := fun c ↦ (hG c).symm
  rw [(h.iterate_right n).eq, constantCoeff_iterate_derivative, ← nsmul_eq_mul,
    ← Nat.cast_smul_eq_nsmul ℚ, smul_smul, inv_mul_cancel₀ (mod_cast n.factorial_ne_zero),
    one_smul]

/-- If `a' = w(a)`, substitution by `a` intertwines the weighted derivative `w d/dX` with the
ordinary derivative. -/
theorem derivative_subst_of_derivative_eq_subst {a w : R⟦X⟧} (ha : HasSubst a)
    (ha' : d⁄dX a = subst a w) (f : R⟦X⟧) :
    d⁄dX (subst a f) = subst a (w * d⁄dX f) := by
  rw [derivative_subst ha, ha', subst_mul ha, mul_comm]

/-- Universal coefficient identity for a unit `u : R⟦X⟧ˣ` over a commutative ring, in shifted form
for all `e, n : ℕ`:
`e • coeff (e * (n + 1)) (u⁻¹ ^ (n + 1)) + coeff (e * (n + 1)) (X * (u⁻¹ ^ (n + 2) * u')) = 0`. -/
theorem nsmul_coeff_val_inv_pow_succ_add_coeff_X_mul_val_inv_pow_add_two_mul_derivative_eq_zero
    (u : R⟦X⟧ˣ) (e n : ℕ) :
    e • coeff (e * (n + 1)) ((↑u⁻¹ : R⟦X⟧) ^ (n + 1)) +
      coeff (e * (n + 1)) (X * ((↑u⁻¹ : R⟦X⟧) ^ (n + 2) * d⁄dX (u : R⟦X⟧))) = 0 := by
  have hd : (↑u⁻¹ : R⟦X⟧) ^ (n + 2) * d⁄dX (u : R⟦X⟧) =
      -((↑u⁻¹ : R⟦X⟧) ^ n * d⁄dX (↑u⁻¹ : R⟦X⟧)) := by
    rw [(d⁄dX).leibniz_of_mul_eq_one (Units.inv_mul u), smul_eq_mul]
    ring
  rw [hd, mul_neg, map_neg, nsmul_coeff_mul_succ_pow_succ_eq_coeff_X_mul_pow_mul_derivative,
    add_neg_cancel]

/-- **Universal coefficient identity for negative powers of a unit power series.** For a commutative
ring `R`, a unit `u : R⟦X⟧ˣ`, and `e, k ≥ 1`,
`(e : R) * coeff (e * k) (u ^ (-k)) + coeff (e * k - 1) (u ^ (-k - 1) * u') = 0`. -/
theorem mul_coeff_val_zpow_neg_add_coeff_val_zpow_neg_sub_one_mul_derivative_eq_zero
    (u : R⟦X⟧ˣ) {e k : ℕ}
    (he : e ≠ 0) (hk : k ≠ 0) :
    (e : R) * coeff (e * k) (↑(u ^ (-(k : ℤ))) : R⟦X⟧) +
      coeff (e * k - 1) ((↑(u ^ (-(k : ℤ) - 1)) : R⟦X⟧) * d⁄dX (u : R⟦X⟧)) = 0 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hk
  have hk1 : (↑(u ^ (-((n + 1 : ℕ) : ℤ))) : R⟦X⟧) = (↑u⁻¹ : R⟦X⟧) ^ (n + 1) := by
    rw [zpow_neg, zpow_natCast, ← inv_pow, Units.val_pow_eq_pow_val]
  have hk2 : (↑(u ^ (-((n + 1 : ℕ) : ℤ) - 1)) : R⟦X⟧) = (↑u⁻¹ : R⟦X⟧) ^ (n + 2) := by
    rw [show -((n + 1 : ℕ) : ℤ) - 1 = -((n + 2 : ℕ) : ℤ) by push_cast; ring,
      zpow_neg, zpow_natCast, ← inv_pow, Units.val_pow_eq_pow_val]
  rw [hk1, hk2]
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_one_of_ne_zero (mul_ne_zero he (Nat.succ_ne_zero n))
  simpa [nsmul_eq_mul, hm, coeff_succ_X_mul] using
    nsmul_coeff_val_inv_pow_succ_add_coeff_X_mul_val_inv_pow_add_two_mul_derivative_eq_zero
      u e n

/-- Congruence modulo `X ^ (n + 1)` is preserved by `X * d⁄dX`. -/
theorem X_pow_dvd_X_mul_derivative_sub {a b : R⟦X⟧} {n : ℕ} (h : X ^ (n + 1) ∣ a - b) :
    X ^ (n + 1) ∣ X * d⁄dX a - X * d⁄dX b := by
  obtain ⟨c, hc⟩ := h
  refine ⟨C ((n : R) + 1) * c + X * d⁄dX c, ?_⟩
  rw [← mul_sub, ← map_sub, hc, Derivation.leibniz, derivative_X_pow, smul_eq_mul, smul_eq_mul,
    Nat.add_sub_cancel]
  push_cast
  ring

/-- The coefficients of `X * d⁄dX A - C c * A`, the shifted Euler operator `θ - c` applied to `A`,
are `(n - c) * coeff n A`. -/
theorem coeff_X_mul_derivative_sub_C_mul (c : R) (A : R⟦X⟧) (n : ℕ) :
    coeff n (X * d⁄dX A - C c * A) = (n - c) * coeff n A := by
  rw [map_sub, coeff_X_mul_derivative, coeff_C_mul, sub_mul]

/-- The shifted Euler operator `θ - c`, `A ↦ X * d⁄dX A - C c * A`, preserves divisibility by
`X ^ n`. -/
theorem X_pow_dvd_X_mul_derivative_sub_C_mul {n : ℕ} {A : R⟦X⟧} (hA : X ^ n ∣ A) (c : R) :
    X ^ n ∣ X * d⁄dX A - C c * A := by
  refine dvd_sub ?_ (dvd_mul_of_dvd_right hA _)
  rcases n with _ | n
  · exact one_dvd _
  · simpa using X_pow_dvd_X_mul_derivative_sub (a := A) (b := 0) (by rwa [sub_zero])

/-- `X` times the logarithmic derivative, `u ↦ X * u' * u⁻¹`, turns products of units into
sums. Unlike the logarithmic derivative over a `ℚ`-algebra it is defined over every commutative
ring. -/
noncomputable def xLogDeriv : R⟦X⟧ˣ →* Multiplicative R⟦X⟧ where
  toFun u := Multiplicative.ofAdd (X * d⁄dX (u : R⟦X⟧) * ↑u⁻¹)
  map_one' := by simp
  map_mul' u v := by
    rw [← ofAdd_add, Units.val_mul, mul_inv_rev, Units.val_mul, Derivation.leibniz, smul_eq_mul,
      smul_eq_mul]
    congr 1
    linear_combination (X * d⁄dX (v : R⟦X⟧) * ↑v⁻¹) * u.mul_inv +
      (X * d⁄dX (u : R⟦X⟧) * ↑u⁻¹) * v.mul_inv

/-- The defining equation of `xLogDeriv`: `xLogDeriv u = X * u' * u⁻¹`. -/
@[simp]
theorem toAdd_xLogDeriv (u : R⟦X⟧ˣ) :
    (xLogDeriv u).toAdd = X * d⁄dX (u : R⟦X⟧) * (↑u⁻¹ : R⟦X⟧) := by
  simp only [xLogDeriv, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd]

/-- The coefficient of degree `n` in the logarithmic derivative `u′ * u⁻¹` of a unit power series,
multiplied by `(-1) ^ n`. For a finite product `u = ∏ (1 + xᵢ X)`, this is the Newton power sum
`p_{n+1} = ∑ xᵢ^(n+1)`: degree `n` corresponds to power-sum index `n + 1`.
The definition does not require division by integers. -/
noncomputable def signedLogDerivCoeff (n : ℕ) (u : R⟦X⟧ˣ) : R :=
  (-1) ^ n * coeff n (d⁄dX (u : R⟦X⟧) * (↑u⁻¹ : R⟦X⟧))

/-- `signedLogDerivCoeff` is the coefficient of `u′ * u⁻¹` multiplied by the sign
`(-1) ^ n`. -/
theorem signedLogDerivCoeff_eq_coeff (n : ℕ) (u : R⟦X⟧ˣ) :
    signedLogDerivCoeff n u = (-1) ^ n * coeff n (d⁄dX (u : R⟦X⟧) * (↑u⁻¹ : R⟦X⟧)) := by
  rw [signedLogDerivCoeff]

/-- `signedLogDerivCoeff` is the signed successor coefficient of `xLogDeriv`, allowing the
coefficient and logarithmic-derivative APIs to be used interchangeably. -/
theorem signedLogDerivCoeff_eq_xLogDeriv (n : ℕ) (u : R⟦X⟧ˣ) :
    signedLogDerivCoeff n u = (-1) ^ n * coeff (n + 1) (xLogDeriv u).toAdd := by
  rw [toAdd_xLogDeriv, mul_assoc, coeff_succ_X_mul, signedLogDerivCoeff_eq_coeff]

/-- The signed logarithmic-derivative coefficients `signedLogDerivCoeff` turn products of
unit power series over a commutative ring into sums. -/
@[simp]
theorem signedLogDerivCoeff_mul (n : ℕ) (u v : R⟦X⟧ˣ) :
    signedLogDerivCoeff n (u * v) = signedLogDerivCoeff n u + signedLogDerivCoeff n v := by
  rw [signedLogDerivCoeff_eq_xLogDeriv, map_mul, toAdd_mul]
  rw [map_add, mul_add, ← signedLogDerivCoeff_eq_xLogDeriv, ← signedLogDerivCoeff_eq_xLogDeriv]

/-- The signed logarithmic-derivative coefficient of the identity unit is zero. -/
@[simp]
theorem signedLogDerivCoeff_one (n : ℕ) : signedLogDerivCoeff n (1 : R⟦X⟧ˣ) = 0 := by
  rw [signedLogDerivCoeff_eq_xLogDeriv]
  simp

/-- The signed logarithmic-derivative coefficient of an inverse unit is the negative. -/
@[simp]
theorem signedLogDerivCoeff_inv (n : ℕ) (u : R⟦X⟧ˣ) :
    signedLogDerivCoeff n u⁻¹ = -signedLogDerivCoeff n u := by
  have h : signedLogDerivCoeff n u⁻¹ + signedLogDerivCoeff n u = 0 := by
    simpa only [inv_mul_cancel, signedLogDerivCoeff_one] using
      (signedLogDerivCoeff_mul n u⁻¹ u).symm
  exact add_eq_zero_iff_eq_neg.mp h

/-- The signed logarithmic-derivative coefficient of a quotient of units is a difference. -/
@[simp]
theorem signedLogDerivCoeff_div (n : ℕ) (u v : R⟦X⟧ˣ) :
    signedLogDerivCoeff n (u / v) = signedLogDerivCoeff n u - signedLogDerivCoeff n v := by
  rw [div_eq_mul_inv, signedLogDerivCoeff_mul, signedLogDerivCoeff_inv, sub_eq_add_neg]

/-- The signed logarithmic-derivative coefficient of a finite product is the sum of its terms. -/
@[simp]
theorem signedLogDerivCoeff_prod (n : ℕ) (s : Finset ι) (f : ι → R⟦X⟧ˣ) :
    signedLogDerivCoeff n (∏ i ∈ s, f i) = ∑ i ∈ s, signedLogDerivCoeff n (f i) := by
  simp only [signedLogDerivCoeff_eq_xLogDeriv, map_prod, toAdd_prod, map_sum, Finset.mul_sum]

/-- **The logarithmic derivative of a product, modulo `X ^ m`.** If `X f_i' ≡ f_i P_i` modulo
`X ^ m` for every factor, then `X (∏ f_i)' ≡ (∏ f_i) ∑ P_i` modulo `X ^ m`. -/
theorem X_pow_dvd_X_mul_derivative_prod_sub_mul_sum {ι : Type*} {m : ℕ} {s : Finset ι}
    {f P : ι → R⟦X⟧} (h : ∀ i ∈ s, X ^ m ∣ X * d⁄dX (f i) - f i * P i) :
    X ^ m ∣ X * d⁄dX (∏ i ∈ s, f i) - (∏ i ∈ s, f i) * ∑ i ∈ s, P i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, X_mul_derivative_mul]
    have h₁ := h a (Finset.mem_insert_self a s)
    have h₂ := ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi)
    convert dvd_add (dvd_mul_of_dvd_left h₁ (∏ i ∈ s, f i)) (dvd_mul_of_dvd_right h₂ (f a))
      using 1
    ring

/-- Over a commutative ring with unique division by positive integers, a formal power series `P`
solving `u * d⁄dX P = w * P`, where `constantCoeff u` is not a zero divisor, is uniquely
determined by its constant coefficient. -/
theorem eq_of_mul_derivative_eq_mul [HasUniqueDiv R] {u P Q w : R⟦X⟧}
    (hu : constantCoeff u ∈ nonZeroDivisors R)
    (hc : constantCoeff P = constantCoeff Q) (hP : u * d⁄dX P = w * P)
    (hQ : u * d⁄dX Q = w * Q) : P = Q := by
  suffices hD : P - Q = 0 from sub_eq_zero.mp hD
  set D := P - Q
  have hD₀ : constantCoeff D = 0 := by rw [map_sub, hc, sub_self]
  have hdeq : u * d⁄dX D = w * D := by rw [map_sub, mul_sub, mul_sub, hP, hQ]
  ext n
  rw [map_zero]
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | m
    · simpa [coeff_zero_eq_constantCoeff_apply] using hD₀
    · have hm := congrArg (coeff m) hdeq
      have hrhs : coeff m (w * D) = 0 :=
        (coeff_mul m w D).trans <| Finset.sum_eq_zero fun p hp => by
          rw [Finset.mem_antidiagonal] at hp; rw [ih p.2 (by omega), mul_zero]
      have hlhs : coeff m (u * d⁄dX D) = (m + 1) • (constantCoeff u * coeff (m + 1) D) := by
        rw [coeff_mul, Finset.sum_eq_single (0, m)]
        · simp only [coeff_zero_eq_constantCoeff_apply, coeff_derivative, nsmul_eq_mul]
          push_cast; ring
        · intro p hp hne
          rw [Finset.mem_antidiagonal] at hp
          have hp0 : p.1 ≠ 0 ∨ p.2 ≠ m := not_and_or.mp (by simpa [Prod.ext_iff] using hne)
          rw [coeff_derivative, ih (p.2 + 1) (by omega), zero_mul, mul_zero]
        · simp
      rw [hlhs, hrhs] at hm
      exact (mul_left_mem_nonZeroDivisors_eq_zero_iff hu).mp
        (nsmul_right_injective m.succ_ne_zero (hm.trans (smul_zero _).symm))

/-- **An `n`-th root of `X ^ n F` has no constant term** if neither `n` nor the constant
coefficient of `F` is a zero divisor. The coefficient ring need not be reduced: the derivative of
`y ^ n = X ^ n F` gives `X (n F y') = (n F + X F') y`. -/
theorem constantCoeff_eq_zero_of_pow_eq_X_pow_mul {n : ℕ} (hn : (n : R) ∈ nonZeroDivisors R)
    {y F : R⟦X⟧} (hF : constantCoeff F ∈ nonZeroDivisors R) (h : y ^ n = X ^ n * F) :
    constantCoeff y = 0 := by
  obtain _ | m := n
  · exact mem_nonZeroDivisors_iff_right.mp hn _ (by simp)
  have h' := congrArg (d⁄dX ·) h
  simp only [Derivation.leibniz, Derivation.leibniz_pow, derivative_X, smul_eq_mul,
    nsmul_eq_mul, Nat.add_sub_cancel, mul_one] at h'
  have hy : X * (((m + 1 : ℕ) : R⟦X⟧) * F * d⁄dX y) =
      (((m + 1 : ℕ) : R⟦X⟧) * F + X * d⁄dX F) * y :=
    X_pow_mul_cancel (k := m) (by
      linear_combination y * h' - ((m + 1 : ℕ) : R⟦X⟧) * d⁄dX y * h)
  refine mem_nonZeroDivisors_iff_right.mp (mul_mem hn hF) _ ?_
  simpa [mul_comm] using (congrArg constantCoeff hy).symm

/-- If `ζ ^ a = 1` and `a` is a unit, then `(ζ + X) ^ a - 1` is `X` times a unit power series with
constant coefficient `a ζ ^ (a - 1)`. -/
theorem exists_C_add_X_pow_sub_one_eq_X_mul {ζ : R} {a : ℕ}
    (ha : IsUnit (a : R)) (hζ : ζ ^ a = 1) : ∃ v : R⟦X⟧,
      IsUnit v ∧ constantCoeff v = a * ζ ^ (a - 1) ∧ (C ζ + X) ^ a - 1 = X * v := by
  obtain ⟨v, hv⟩ : X ∣ (C ζ + X) ^ a - 1 := X_dvd_iff.2 (by simp [hζ])
  have hvc : constantCoeff v = a * ζ ^ (a - 1) := by
    -- Both sides are the constant coefficient of the derivative of `(ζ + X) ^ a - 1`.
    simpa [eq_comm] using congrArg (fun f ↦ constantCoeff (d⁄dX f)) hv
  refine ⟨v, isUnit_iff_constantCoeff.2 ?_, hvc, hv⟩
  rcases eq_or_ne a 0 with rfl | ha0
  · simpa [hvc] using ha
  · exact hvc ▸ ha.mul ((IsUnit.of_pow_eq_one hζ ha0).pow _)

end CommRing

/-- The `n`-th coefficient of `f - c • (X * d⁄dX f)` is `(1 - c * n) • coeff n f`. -/
theorem coeff_sub_smul_X_mul_derivative {R A : Type*} [Ring R] [CommRing A] [Module R A]
    (c : R) (f : A⟦X⟧) (n : ℕ) :
    coeff n (f - c • (X * d⁄dX f)) = (1 - c * n) • coeff n f := by
  rw [map_sub, coeff_smul, coeff_X_mul_derivative, ← nsmul_eq_mul, sub_smul, one_smul,
    mul_smul, Nat.cast_smul_eq_nsmul]

/-- For a field `K` and `c : K` such that `1 - c * k ≠ 0` for all `k : ℕ`, a series `f : A⟦X⟧`
solves `f - c • (X * d⁄dX f) = u` if and only if its `k`-th coefficient is
`(1 - c * k)⁻¹ • coeff k u`. -/
theorem sub_smul_X_mul_derivative_eq_iff {K A : Type*} [Field K] [CommRing A] [Module K A]
    {f u : A⟦X⟧} {c : K} (hc : ∀ k : ℕ, (1 : K) - c * k ≠ 0) :
    f - c • (X * d⁄dX f) = u ↔ f = mk fun k => (1 - c * k)⁻¹ • coeff k u := by
  simp only [PowerSeries.ext_iff, coeff_sub_smul_X_mul_derivative, coeff_mk]
  exact forall_congr' fun k => (eq_inv_smul_iff₀ (hc k)).symm

section Algebra

variable {R A : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A]

/-- The image of a polynomial under `PowerSeries.algebraPolynomial` is differentiated as a
polynomial. -/
@[simp]
theorem derivative_algebraMap_polynomial (p : Polynomial R) :
    d⁄dX (algebraMap (Polynomial R) A⟦X⟧ p) =
      algebraMap (Polynomial R) A⟦X⟧ (Polynomial.derivative p) := by
  rw [algebraMap_apply', algebraMap_apply', derivative_map, derivative_coe]

/-- Iterated derivatives of the image of a polynomial under `PowerSeries.algebraPolynomial`. -/
theorem iterate_derivative_algebraMap_polynomial (p : Polynomial R) (m : ℕ) :
    (d⁄dX)^[m] (algebraMap (Polynomial R) A⟦X⟧ p) =
      algebraMap (Polynomial R) A⟦X⟧ (Polynomial.derivative^[m] p) := by
  induction m with
  | zero => rfl
  | succ m ih => rw [Function.iterate_succ_apply', ih, derivative_algebraMap_polynomial,
      Function.iterate_succ_apply']

/-- The Leibniz rule for the action of `R[X]` on `A⟦X⟧` given by
`PowerSeries.algebraPolynomial`. -/
theorem derivative_polynomial_smul (p : Polynomial R) (f : A⟦X⟧) :
    d⁄dX (p • f) = Polynomial.derivative p • f + p • d⁄dX f := by
  rw [Algebra.smul_def, Algebra.smul_def, Algebra.smul_def, Derivation.leibniz,
    derivative_algebraMap_polynomial, smul_eq_mul, smul_eq_mul, mul_comm f, add_comm]

/-- A constant polynomial acts on `A⟦X⟧` through `PowerSeries.algebraPolynomial` as the
corresponding scalar. -/
@[simp]
theorem polynomial_C_smul (a : R) (f : A⟦X⟧) : (Polynomial.C a : Polynomial R) • f = a • f := by
  rw [Algebra.smul_def, Algebra.smul_def, algebraMap_apply', Polynomial.coe_C, map_C,
    algebraMap_apply]

/-- The polynomial `Xʲ` acts on `A⟦X⟧` through `PowerSeries.algebraPolynomial` as multiplication
by the power series `Xʲ`. -/
@[simp]
theorem polynomial_X_pow_smul (j : ℕ) (f : A⟦X⟧) :
    (Polynomial.X ^ j : Polynomial R) • f = X ^ j * f := by
  rw [Algebra.smul_def, algebraMap_apply', Polynomial.coe_pow, Polynomial.coe_X, map_pow, map_X]

/-- The polynomial `X` acts on `A⟦X⟧` through `PowerSeries.algebraPolynomial` as multiplication
by the power series `X`. -/
@[simp]
theorem polynomial_X_smul (f : A⟦X⟧) : (Polynomial.X : Polynomial R) • f = X * f := by
  simpa using polynomial_X_pow_smul (R := R) 1 f

/-- The monomial `a Xʲ` acts on `A⟦X⟧` through `PowerSeries.algebraPolynomial` as the scalar `a`
times multiplication by the power series `Xʲ`. -/
@[simp]
theorem polynomial_monomial_smul (j : ℕ) (a : R) (f : A⟦X⟧) :
    (Polynomial.monomial j a : Polynomial R) • f = a • (X ^ j * f) := by
  rw [← Polynomial.C_mul_X_pow_eq_monomial, mul_smul, polynomial_X_pow_smul, polynomial_C_smul]

/-- Along a scalar tower `R → S → A`, a polynomial over `R` acts on `A⟦X⟧` as its image in
`S[X]` does. -/
theorem polynomial_map_algebraMap_smul {S : Type*} [CommSemiring S] [Algebra R S] [Algebra S A]
    [IsScalarTower R S A] (q : Polynomial R) (f : A⟦X⟧) :
    q.map (algebraMap R S) • f = q • f := by
  rw [Algebra.smul_def, Algebra.smul_def, algebraMap_apply', algebraMap_apply',
    ← Polynomial.polynomial_map_coe, ← Polynomial.polynomial_map_coe, Polynomial.map_map,
    ← IsScalarTower.algebraMap_eq]

/-- A change of coefficients `σ : A → B` that is compatible with the maps from `R` commutes with the
action of `R[X]` on power series. -/
theorem map_polynomial_smul {R A B : Type*} [CommSemiring R] [CommSemiring A] [CommSemiring B]
    [Algebra R A] [Algebra R B] (σ : A →+* B)
    (hσ : ∀ r, σ (algebraMap R A r) = algebraMap R B r) (P : Polynomial R) (f : A⟦X⟧) :
    map σ (P • f) = P • map σ f := by
  rw [Algebra.smul_def, Algebra.smul_def, _root_.map_mul, algebraMap_apply', algebraMap_apply']
  congr 1
  ext n
  simp [hσ]

/-- Applying an `R`-linear functional on `A` to the coefficients of a polynomial over `A` commutes
with the action on power series over `R`. -/
theorem coeff_addMonoidAlgebraMap_smul {R A : Type*} [CommSemiring R] [CommSemiring A]
    [Algebra R A] (l : A →ₗ[R] R) (P : Polynomial A) (f : R⟦X⟧) (n : ℕ) :
    coeff n ((AddMonoidAlgebra.map (l : A →+ R) P : Polynomial R) • f) =
      l (coeff n (P • map (algebraMap R A) f)) := by
  simp only [Algebra.smul_def, algebraMap_apply', coeff_mul, map_sum]
  refine Finset.sum_congr rfl fun ij _ ↦ ?_
  simp only [coeff_map, Polynomial.coeff_coe, AddMonoidAlgebra.coeff_map, Finsupp.mapRange_apply,
    AddMonoidHom.coe_ofClass, Algebra.algebraMap_self_apply]
  rw [mul_comm (P.coeff _), ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm (coeff _ f)]

/-- Nonzero polynomials over the base field act injectively on power series over any
commutative algebra. -/
instance {k K : Type*} [Field k] [CommRing K] [Algebra k K] :
    Module.IsTorsionFree (Polynomial k) K⟦X⟧ where
  isSMulRegular p hp := by
    have hp' : (p : k⟦X⟧) ≠ 0 := by simpa using hp.ne_zero
    have hu := (isUnit_divided_by_X_pow_order hp').map (map (algebraMap k K))
    intro f g hfg
    simp only [Algebra.smul_def, algebraMap_apply'] at hfg
    rw [← X_pow_order_mul_divXPowOrder (f := (p : k⟦X⟧))] at hfg
    simp only [map_mul, map_pow, map_X, mul_assoc] at hfg
    exact hu.mul_right_injective (X_pow_mul_injective hfg)

/-- The image of a nonzero polynomial over a field `k` is not a zero divisor among the power series
over any commutative `k`-algebra. -/
theorem algebraMap_polynomial_mem_nonZeroDivisors {k K : Type*} [Field k] [CommRing K] [Algebra k K]
    {p : Polynomial k} (hp : p ≠ 0) :
    algebraMap (Polynomial k) K⟦X⟧ p ∈ nonZeroDivisors K⟦X⟧ :=
  mem_nonZeroDivisors_iff_right.2 fun x hx ↦ by
    rwa [mul_comm x, ← Algebra.smul_def, smul_eq_zero_iff_right hp] at hx

/-- The subalgebra `R[X][s]` is stable under `r • d⁄dX` if it contains `r • g′` for every
generator `g ∈ s`. -/
theorem smul_derivative_mem_adjoin {s : Set A⟦X⟧} {r : Polynomial R}
    (hs : ∀ g ∈ s, r • d⁄dX g ∈ Algebra.adjoin (Polynomial R) s) {y : A⟦X⟧}
    (hy : y ∈ Algebra.adjoin (Polynomial R) s) :
    r • d⁄dX y ∈ Algebra.adjoin (Polynomial R) s := by
  induction hy using Algebra.adjoin_induction with
  | mem g hg => exact hs g hg
  | algebraMap q =>
    rw [derivative_algebraMap_polynomial]
    exact Subalgebra.smul_mem _ (Subalgebra.algebraMap_mem _ _) r
  | add x y _ _ hx hy => rw [map_add, smul_add]; exact add_mem hx hy
  | mul x y hx hy hDx hDy =>
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, smul_add, ← mul_smul_comm,
      ← mul_smul_comm]
    exact add_mem (mul_mem hx hDy) (mul_mem hy hDx)

/-- Let `B = R[X][s]` be the subalgebra of `A⟦X⟧` generated by a set `s`, let `N` be the `B`-span of
a set `t`, and let `M` be a submonoid of `R[X]`. If some `c ∈ M` satisfies `c • g' ∈ B` for all
`g ∈ s`, and the derivative of every element of `t` has a multiple by an element of `M` in `N`, then
so does the derivative of every element of `N`. -/
theorem derivative_mem_saturation_span_adjoin {M : Submonoid (Polynomial R)} {s t : Set A⟦X⟧}
    {c : Polynomial R} (hc : c ∈ M)
    (hs : ∀ g ∈ s, c • d⁄dX g ∈ Algebra.adjoin (Polynomial R) s)
    (ht : ∀ v ∈ t, d⁄dX v ∈ Submodule.saturation M
      ((Submodule.span (Algebra.adjoin (Polynomial R) s) t).restrictScalars (Polynomial R)))
    {y : A⟦X⟧} (hy : y ∈ Submodule.span (Algebra.adjoin (Polynomial R) s) t) :
    d⁄dX y ∈ Submodule.saturation M
      ((Submodule.span (Algebra.adjoin (Polynomial R) s) t).restrictScalars (Polynomial R)) := by
  set B := Algebra.adjoin (Polynomial R) s
  set N := Submodule.span B t
  induction hy using Submodule.span_induction with
  | mem y hy => exact ht y hy
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add y z _ _ hy hz => rw [map_add]; exact Submodule.add_mem _ hy hz
  | smul a y hy hy' =>
    rw [Subalgebra.smul_def, smul_eq_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul, mul_comm y]
    refine Submodule.add_mem _ (Submodule.smul_mem_saturation_restrictScalars a hy')
      (Submodule.mem_saturation_iff.mpr ⟨c, hc, ?_⟩)
    rw [← smul_mul_assoc]
    exact N.smul_mem ⟨_, smul_derivative_mem_adjoin hs a.property⟩ hy

end Algebra

section AlgebraCommRing

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]

/-- If a submodule `S` over `R[X]` is stable under `p • d⁄dX` and contains `r • x`, then it
contains `(p * r ^ 2) • x'`. When `R` has no zero divisors and `p` and `r` are nonzero,
the new multiplier is also nonzero. -/
theorem smul_derivative_mem {S : Submodule (Polynomial R) A⟦X⟧} {p : Polynomial R}
    (hS : ∀ y ∈ S, p • d⁄dX y ∈ S) {r : Polynomial R} {x : A⟦X⟧} (hx : r • x ∈ S) :
    (p * r ^ 2) • d⁄dX x ∈ S := by
  have key : (p * r ^ 2) • d⁄dX x =
      r • (p • d⁄dX (r • x)) - (p * Polynomial.derivative r) • (r • x) := by
    rw [derivative_polynomial_smul]
    module
  rw [key]
  exact S.sub_mem (S.smul_mem _ (hS _ hx)) (S.smul_mem _ hx)

/-- Let `N` be a submodule of `A⟦X⟧` over `R[X]` and `M` a submonoid of `R[X]`. If the derivative
of every element of `N` has a multiple by an element of `M` in `N`, then so do all derivatives of
every series that itself has such a multiple. -/
theorem iterate_derivative_mem_saturation {M : Submonoid (Polynomial R)}
    {N : Submodule (Polynomial R) A⟦X⟧} (hN : ∀ y ∈ N, d⁄dX y ∈ Submodule.saturation M N)
    {y : A⟦X⟧} (hy : y ∈ Submodule.saturation M N) (m : ℕ) :
    (d⁄dX)^[m] y ∈ Submodule.saturation M N := by
  induction m with
  | zero => exact hy
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    obtain ⟨r, hr, hry⟩ := Submodule.mem_saturation_iff.mp ih
    refine Submodule.mem_saturation_of_smul_mem dvd_rfl hr ?_
    -- `r y' = (r y)' - r' y`, and both terms lie in the saturation.
    rw [← add_sub_cancel_left (Polynomial.derivative r • (d⁄dX)^[m] y) (r • d⁄dX _),
      ← derivative_polynomial_smul]
    exact Submodule.sub_mem _ (hN _ hry) (Submodule.smul_mem _ _ ih)

/-- Suppose `R` has no zero divisors. If a submodule is stable under a nonzero polynomial
multiple of differentiation and contains a nonzero polynomial multiple of a series,
it contains such a multiple of each of its derivatives. -/
theorem exists_smul_iterate_derivative_mem [NoZeroDivisors R]
    {S : Submodule (Polynomial R) A⟦X⟧} {p : Polynomial R} (hp : p ≠ 0)
    (hS : ∀ y ∈ S, p • d⁄dX y ∈ S) {a : Polynomial R} (ha : a ≠ 0)
    {f : A⟦X⟧} (hf : a • f ∈ S) (m : ℕ) :
    ∃ s : Polynomial R, s ≠ 0 ∧ s • (d⁄dX)^[m] f ∈ S := by
  have : Nontrivial (Polynomial R) := ⟨⟨a, 0, ha⟩⟩
  simpa only [Submodule.mem_saturation_iff, mem_nonZeroDivisors_iff_ne_zero] using
    iterate_derivative_mem_saturation (M := nonZeroDivisors (Polynomial R)) (N := S)
      (fun y hy ↦ Submodule.mem_saturation_iff.mpr ⟨p, mem_nonZeroDivisors_of_ne_zero hp, hS y hy⟩)
      (y := f) (Submodule.mem_saturation_iff.mpr ⟨a, mem_nonZeroDivisors_of_ne_zero ha, hf⟩) m

/-- **The chain rule for a polynomial in a power series**: for `P(X, Y)` with coefficients in
`R[X]` and `g ∈ A⟦X⟧`, `(P(X, g))' = Q(X, g) + P_Y(X, g) g'`, where `Q` differentiates every
coefficient of `P` (Mathlib's `Derivation.mapCoeffs` for `Polynomial.derivative'`, read as a
polynomial through `PolynomialModule.equivPolynomial`). -/
theorem derivative_aeval_polynomial (g : A⟦X⟧)
    (P : Polynomial (Polynomial R)) :
    d⁄dX (Polynomial.aeval g P) =
      Polynomial.aeval g (PolynomialModule.equivPolynomial (Polynomial.derivative'.mapCoeffs P)) +
        Polynomial.aeval g (Polynomial.derivative P) * d⁄dX g := by
  rw [PolynomialModule.aeval_equivPolynomial, ← smul_eq_mul]
  exact Polynomial.derivative'.apply_aeval_eq'
    ((derivative (R := A)).restrictScalars R) (Algebra.linearMap _ _)
    (fun p ↦ (derivative_algebraMap_polynomial (A := A) p).symm) g P

/-- If `R` has no zero divisors and a nonzero `r ∈ R[X]` satisfies `r • f′ ∈ R[X][f]`, then
every derivative `f⁽ᵐ⁾` has a nonzero `R[X]`-multiple in `R[X][f]`. -/
theorem exists_smul_iterate_derivative_mem_adjoin [NoZeroDivisors R] {f : A⟦X⟧}
    {r : Polynomial R} (hr : r ≠ 0) (hrf : r • d⁄dX f ∈ Algebra.adjoin (Polynomial R) {f})
    (m : ℕ) :
    ∃ s : Polynomial R, s ≠ 0 ∧ s • (d⁄dX)^[m] f ∈ Algebra.adjoin (Polynomial R) {f} := by
  have : Nontrivial (Polynomial R) := ⟨⟨r, 0, hr⟩⟩
  exact exists_smul_iterate_derivative_mem
    (S := Subalgebra.toSubmodule (Algebra.adjoin (Polynomial R) {f})) hr
    (fun _ hy ↦ smul_derivative_mem_adjoin (by simpa using hrf) hy) one_ne_zero
    (by rw [one_smul]; exact Algebra.self_mem_adjoin_singleton _ _) m

/-- **Logarithmic derivative of `∏ Q(x t)`**: if `Q G = X Q'`, then for a multiset `s` of roots,
`t F' = F · ∑ₘ gₘ pₘ(s) tᵐ` for `F = ∏_{x ∈ s} Q(x t)`, where `pₘ(s)` is the `m`-th power sum. -/
theorem X_mul_derivative_multiset_prod_rescale {Q G : R⟦X⟧}
    (hG : Q * G = X * d⁄dX Q) (s : Multiset A) :
    X * d⁄dX (s.map fun x => rescale x (Q.map (algebraMap R A))).prod =
      (s.map fun x => rescale x (Q.map (algebraMap R A))).prod *
        mk fun m => algebraMap R A (coeff m G) * (s.map (· ^ m)).sum := by
  induction s using Multiset.induction_on with
  | empty => ext m; simp
  | cons x s ih =>
    have h₁ : X * d⁄dX (Q.map (algebraMap R A)) =
        Q.map (algebraMap R A) * G.map (algebraMap R A) := by
      simpa [derivative_map] using (congrArg (map (algebraMap R A)) hG).symm
    have hx : X * d⁄dX (rescale x (Q.map (algebraMap R A))) =
        rescale x (Q.map (algebraMap R A)) * rescale x (G.map (algebraMap R A)) := by
      rw [derivative_rescale, ← mul_assoc, mul_comm X, ← rescale_X, ← map_mul, h₁, map_mul]
    have hH : (mk fun m => algebraMap R A (coeff m G) * ((x ::ₘ s).map (· ^ m)).sum) =
        rescale x (G.map (algebraMap R A)) +
          mk fun m => algebraMap R A (coeff m G) * (s.map (· ^ m)).sum := by
      ext m
      simp only [Multiset.map_cons, Multiset.sum_cons, coeff_mk, map_add, coeff_rescale, coeff_map]
      ring
    rw [Multiset.map_cons, Multiset.prod_cons, Derivation.leibniz, smul_eq_mul, smul_eq_mul, hH]
    linear_combination rescale x (Q.map (algebraMap R A)) * ih +
      (s.map fun x => rescale x (Q.map (algebraMap R A))).prod * hx

end AlgebraCommRing

/-- In prime characteristic, a series with zero derivative has no coefficients outside the
multiples of the characteristic. -/
theorem coeff_eq_zero_of_derivative_eq_zero {R : Type*} [CommRing R] {p : ℕ}
    [Fact p.Prime] [CharP R p] {f : PowerSeries R}
    (hf : derivative f = 0) {n : ℕ} (hn : ¬ p ∣ n) : coeff n f = 0 := by
  have hn0 : n ≠ 0 := fun h ↦ hn (h ▸ dvd_zero p)
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hn0
  have h := congrArg (coeff m) hf
  simp only [coeff_derivative, map_zero] at h
  exact (CharP.isUnit_natCast_iff (R := R) (Fact.out : p.Prime)).mpr hn |>.mul_right_eq_zero.mp
    (by simpa [Nat.cast_add, Nat.cast_one, mul_comm] using h)

end PowerSeries
