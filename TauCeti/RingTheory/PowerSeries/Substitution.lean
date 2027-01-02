/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Algebraic.Defs
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
public import Mathlib.RingTheory.PowerSeries.Binomial
public import Mathlib.RingTheory.PowerSeries.Derivative
public import Mathlib.RingTheory.PowerSeries.PiTopology
public import Mathlib.RingTheory.PowerSeries.Substitution
public import Mathlib.RingTheory.PowerSeries.Trunc
public import TauCeti.RingTheory.PowerSeries.Jet.Basic
-- Proof-only: lowest homogeneous components of powers.
import TauCeti.RingTheory.MvPowerSeries.Order
-- Proof-only: coefficients of `H(a) - H(b)`.
import TauCeti.RingTheory.MvPowerSeries.Substitution
-- Proof-only: algebra maps out of `R⟦X⟧` agree with `aeval` on polynomials.
import TauCeti.RingTheory.PowerSeries.Basic
import TauCeti.RingTheory.PowerSeries.Evaluation
import TauCeti.RingTheory.PowerSeries.Order
import Mathlib.RingTheory.MvPowerSeries.NoZeroDivisors
import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# Power series substitution: nilpotent series, orders, algebra maps, and the binomial series

Mathlib substitutes a power series `b` with nilpotent constant coefficient into a power series
`f` through `PowerSeries.subst b f`, and records the side condition on `b` as
`PowerSeries.HasSubst b`.

Over a ring without zero divisors, substituting a series `φ` of zero constant coefficient
multiplies orders: `ord (f (φ)) = ord φ * ord f`. Mathlib records only the inequality
`PowerSeries.le_order_subst`. The equality shows that substitution of a nonzero such `φ` is
injective, which is what extends it to Laurent series by passing to fraction fields. Injectivity
of polynomial evaluation means such a `φ` is transcendental; over a field `K` it follows that the
power series algebraic over `K` are the constants.

Substitution of series of zero constant coefficient is compatible with congruences modulo
powers of `X`, in both the substituted series and the series substituted into. This makes
truncation modulo `X ^ n` compatible with composition of formal coordinates. Substituting a
multivariate series `φ` of zero constant coefficient into `f = c Xⁿ + ⋯` gives
`f (φ) = c φ₁ ^ n + ⋯` in lowest degree, where `φ₁` is the linear part of `φ`. In one variable
this reads `[Xⁿ] f (a) = c a₁ ^ n`, and symmetrically `[Xⁿ] f (a) = f₁ c` when `a = c Xⁿ + ⋯` and
`f = f₁ X + ⋯` have no constant terms; together these compare the lowest terms of the two sides of
an equation `f ∘ g = h ∘ f`. For a family of
series substituted into a multivariate series `G`, a perturbation `X ^ m * r` of the entry `a s`
is invisible below degree `m` and acts in degree `m` through the coefficient of `Xₛ` alone;
this drives degree-by-degree solutions of equations such as `G(f(X), X) = 0`.

Substitution at a nilpotent series depends on only finitely many coefficients. The substituted
series may be multivariate, with coefficients in an algebra over the coefficient ring. At a
nilpotent constant it is the constant series obtained by evaluating a finite polynomial truncation.
This connects formal identities with polynomial maps on nilpotent elements.

An algebra map on power series whose value at `X` has nilpotent constant coefficient is the
corresponding substitution, without any continuity hypothesis. Over a field, every algebra
endomorphism of the power series ring has this form. In particular, a perturbation `X + h` of `X`
with `h ^ 2 = 0` substitutes by the first-order Taylor formula `f (X + h) = f + h f'`, since the
right-hand side is multiplicative in `f` by the Leibniz rule.

The coefficients of `f (X * M)` satisfy a shift recurrence: the coefficient of degree `n + 1` is
`[X^n](M * g (X * M))`, the coefficient of degree `n` of the product of `M` with `g (X * M)`, where
`g = (f - f(0)) / X` is the shift of `f`. This proves functional equations of generating functions
such as `M = C (X * M)` coefficientwise.

This file also records that the substitution `X ↦ (1 + X) ^ u - 1`, for a binomial series
`(1 + X) ^ u`, is legitimate: it is the change of variable relating the power-series coordinates
of a completed group algebra attached to two topological generators.

## Main results

* `PowerSeries.coeff_subst_eq_sum_range`, `PowerSeries.coeff_subst_eq_sum_range_of_lt`: finite
  coefficient formulas when the inner series has zero constant coefficient.
* `PowerSeries.coeff_mul_subst_eq_sum_range`: a finite coefficient formula for a weighted
  substitution `g * f(q)`.
* `Continuous.powerSeries_subst`: substitution is jointly continuous in coefficientwise
  continuous families whose inner series have zero constant coefficient.
* `PowerSeries.HasSubst.C`: a nilpotent constant can be substituted.
* `PowerSeries.HasSubst.sub_one`: `f - 1` can be substituted when `constantCoeff f = 1`.
* `PowerSeries.map_subst_map_of_comp_eq`: substitution commutes with coefficient maps in a
  commutative square of ring homomorphisms.
* `PowerSeries.constantCoeff_subst_of_constantCoeff_zero'`: univariate `PowerSeries.constantCoeff`
  form of `constantCoeff_subst_of_constantCoeff_zero`.
* `PowerSeries.subst_ne_zero_of_constantCoeff_eq_zero`: substituting a series of zero constant
  coefficient into a series with nonzero constant coefficient gives a nonzero series.
* `PowerSeries.subst_one`: substitution preserves the constant series one.
* `PowerSeries.subst_X_add_C_mul_X_pow`: substituting `a` into `X + e Xᵏ` gives `a + e aᵏ`.
* `PowerSeries.subst_eq_aeval_trunc_of_pow_eq_zero`: substitution at a series with a vanishing
  power is evaluation of a finite truncation.
* `PowerSeries.subst_C_eq_C_aeval_trunc`: substitution at a nilpotent constant is the constant
  series obtained by evaluating a finite truncation.
* `PowerSeries.order_subst`: `ord (f (φ)) = ord φ * ord f` when `φ` has zero constant
  coefficient.
* `PowerSeries.subst_eq_zero_iff` and `PowerSeries.substAlgHom_injective`: substitution of a
  nonzero substitutable `q` (of zero constant coefficient) over a faithful algebra without zero
  divisors has trivial kernel and is injective.
* `PowerSeries.toNat_order_ne_zero`: such a `φ` has positive integer order.
* `PowerSeries.transcendental_of_constantCoeff_eq_zero`: such a `φ` is transcendental over the
  coefficients.
* `PowerSeries.isIntegrallyClosedIn`: a field `K` is integrally closed in `K⟦X⟧`.
* `PowerSeries.subst_polynomial_smul`: `(p • f) (a) = p (a) * f (a)` for the action of a polynomial
  `p` on a series `f`.
* `PowerSeries.coeff_one_subst`: linear coefficients multiply under substitution.
* `PowerSeries.coeff_two_subst`: the quadratic coefficient of a substitution.
* `PowerSeries.coeff_subst_of_le_order`: the coefficient of degree `d * n` when the inner and
  outer series have orders at least `d > 0` and `n`, respectively.
* `PowerSeries.coeff_succ_subst_X_mul`: the `(n + 1)`-st coefficient of `f (X * M)` is
  `[X^n](M * g (X * M))`, where `g` is the shift of `f`.
* `PowerSeries.X_pow_dvd_subst`: substitution preserves divisibility by `X ^ n`.
* `PowerSeries.dvd_subst_sub_C_constantCoeff`: `f (a)` is congruent to the constant coefficient
  of `f` modulo `a`; in particular `a ∣ f (a)` when `f (0) = 0`.
* `PowerSeries.jetSubstAlgHom`: substitution of a zero-constant series descends to finite jets.
* `PowerSeries.jetSubstAlgHom_comp`: composition of these maps is substitution by the composite
  series.
* `PowerSeries.X_pow_dvd_subst_sub_subst_of_forall_dvd`: substitution of families into a
  multivariate series respects congruence modulo `X ^ n` of the substituted families.
* `PowerSeries.X_pow_dvd_subst_sub_subst`: its one-variable case.
* `PowerSeries.homogeneousComponent_subst_of_le_order`: if `f` has order at least `n`, the
  degree-`n` homogeneous component of `f (φ)` is `c φ₁ ^ n`, for `c` the coefficient of `Xⁿ` in
  `f` and `φ₁` the linear part of `φ`.
* `PowerSeries.hasSubst_subst_X`: the family `i ↦ g(Xᵢ)` can be substituted.
* `PowerSeries.coeff_subst_eq_sum_range_degree`: the coefficient of `X^d` in `f (a)`, for `a` of
  zero constant coefficient, is the finite sum `∑_{n ≤ |d|} fₙ [X^d] aⁿ`.
* `PowerSeries.coeff_subst_mem`: if `f` and `a` have coefficients in a subring, so does `f (a)`.
* `PowerSeries.HasSubst.smul_rescale`: a rescaling `c • a (M X)` of a substitutable series is
  substitutable.
* `PowerSeries.rescale_subst`, `PowerSeries.subst_smul_eq_subst_rescale`: rescaling commutes with
  substitution, `f (a) (c X) = f (a (c X))` and `f (c a) = f (c X) (a)`.
* `PowerSeries.rescale_subst_eq_subst_inv_smul_rescale`, `PowerSeries.inv_smul_rescale_subst`:
  over a field, normalized rescaling `χ ↦ M⁻¹ χ (M X)` commutes with composition of series without
  constant term.

* `PowerSeries.homogeneousComponent_subst_left_eq_C_mul_X_pow`,
  `PowerSeries.homogeneousComponent_subst_right_eq_C_mul_X_pow`: for `φ = X + ⋯`, the degree-`n`
  parts of `f (φ)` and of `φ (f)` are `c Xⁿ` when `f` has order at least `n` (and `n ≥ 1` for
  `φ (f)`), for `c` the coefficient of `Xⁿ` in `f`.
* `PowerSeries.coeff_subst_update_add_X_pow_mul`: perturbing one entry `a s` of a substituted
  family by `X ^ m * r` changes coefficients only from degree `m` on, and in degree `m` only
  through the linear term `Xₛ` of the multivariate series.
* `PowerSeries.coeff_add_X_pow_mul_subst`: if `a` has zero constant coefficient, perturbing the
  outer series `f` by `X ^ n * u` changes the coefficient of degree `n` of `f (a)` by
  `u(0) a₁ ^ n`, where `a₁` is the linear coefficient of `a`.
* `PowerSeries.exists_subst_add_X_pow_mul`: perturbing a zero-constant input by `X ^ m * r`
  gives a difference `X ^ m * s` with `s(0) = f₁ r(0)`.
* `PowerSeries.coe_inv_eq_subst_of_coe_eq_subst`: if a unit `u` is `f (a)` for a unit `f`, then
  `u⁻¹ = f⁻¹ (a)`.
* `PowerSeries.subst_map_algebraMap`: mapping the coefficients of `f` to `S` before substituting
  a series over `S` does not change `f (a)`.
* `PowerSeries.algHom_eq_substAlgHom`: an algebra map from `R⟦X⟧` to power series over `S` sending
  `X` to a substitutable series is a substitution.
* `PowerSeries.algHom_subst`: an algebra homomorphism `ψ` between rings of power series satisfies
  `ψ (f (a)) = f (ψ a)` when both `a` and `ψ a` can be substituted.
* `PowerSeries.subst_add_of_sq_eq_zero`: `f (a + h) = f (a) + h f' (a)` when `h ^ 2 = 0`, and
  its special case `PowerSeries.subst_X_add_of_sq_eq_zero`, `f (X + h) = f + h f'`.
* `AlgHom.apply_eq_subst`: over a field, every algebra endomorphism of `K⟦X⟧` is substitution by
  its value at `X`.
* `TauCeti.hasSubst_binomialSeries_sub_one`: `(1 + X) ^ u - 1` can be substituted.
-/

public section

namespace PowerSeries

/-- When the inner series has zero constant coefficient, the coefficient of degree `n` of a
substitution depends only on the first `n + 1` coefficients of the outer series. -/
theorem coeff_subst_eq_sum_range {R S : Type*} [CommRing R] [CommRing S]
    [Algebra R S] (f : R⟦X⟧) {g : S⟦X⟧} (hg : constantCoeff g = 0) (n : ℕ) :
    coeff n (f.subst g) = ∑ k ∈ Finset.range (n + 1), coeff k f • coeff n (g ^ k) := by
  rw [coeff_subst' (.of_constantCoeff_zero' hg)]
  refine finsum_eq_sum_of_support_subset _ fun k hk ↦ ?_
  rw [Function.mem_support] at hk
  simp only [Finset.coe_range, Set.mem_Iio]
  by_contra h
  exact hk (by rw [coeff_pow_eq_zero_of_lt hg (by omega : n < k), smul_zero])

/-- When the inner series has zero constant coefficient, the coefficient of degree `n` of a
substitution equals the finite sum over `Finset.range N` for any `N > n`. -/
theorem coeff_subst_eq_sum_range_of_lt {R S : Type*} [CommRing R] [CommRing S]
    [Algebra R S] (f : R⟦X⟧) {g : S⟦X⟧} (hg : constantCoeff g = 0) {n N : ℕ} (hn : n < N) :
    coeff n (f.subst g) = ∑ k ∈ Finset.range N, coeff k f • coeff n (g ^ k) := by
  rw [coeff_subst_eq_sum_range f hg n]
  refine Finset.sum_subset (Finset.range_subset_range.mpr hn) fun k _ hk ↦ ?_
  rw [Finset.mem_range] at hk
  rw [coeff_pow_eq_zero_of_lt hg (by omega : n < k), smul_zero]

/-- A finite coefficient formula for a weighted substitution: if `q` has zero constant
coefficient, then the coefficient of `Xⁿ` in `g * f(q)` only involves the first `n + 1`
coefficients of `f`, acting as scalars on the coefficient ring of `g` and `q`.

Adapted from `coeff_mul_subst_eq_sum_range` in the lean-DLMF project
(<https://github.com/bjbraams/lean-DLMF>), file
`DLMFMathlib/RingTheory/PowerSeries/LagrangeBurmann.lean`. -/
theorem coeff_mul_subst_eq_sum_range {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    (g : S⟦X⟧) (f : R⟦X⟧) {q : S⟦X⟧} (hq : constantCoeff q = 0) (n : ℕ) :
    coeff n (g * f.subst q) = ∑ k ∈ Finset.range (n + 1), coeff k f • coeff n (g * q ^ k) := by
  set P : S⟦X⟧ := ∑ k ∈ Finset.range (n + 1), coeff k f • q ^ k
  have hdvd : X ^ (n + 1) ∣ f.subst q - P := by
    rw [X_pow_dvd_iff]
    intro m hm
    simp only [P, map_sub, coeff_subst_eq_sum_range_of_lt f hq hm, map_sum, coeff_smul, sub_self]
  obtain ⟨s, hs⟩ := hdvd
  -- Expose the truncation plus an X^(n+1) tail, whose degree-n coefficient vanishes.
  rw [show f.subst q = P + X ^ (n + 1) * s by rw [← hs]; ring, mul_add, map_add,
    mul_left_comm, coeff_X_pow_mul', ite_eq_right (by omega), add_zero, Finset.mul_sum, map_sum]
  exact Finset.sum_congr rfl fun k _ => by rw [mul_smul_comm, coeff_smul]

/-- When the inner series has zero constant coefficient, composing the truncation of the outer
series below degree `M` with the truncation of the inner series below degree `N` computes the
substitution below both truncation degrees. -/
theorem coeff_trunc_comp_trunc {R : Type*} [CommRing R] (f : R⟦X⟧) {g : R⟦X⟧}
    (hg : constantCoeff g = 0) {M N k : ℕ} (hM : k < M) (hN : k < N) :
    ((trunc M f).comp (trunc N g)).coeff k = coeff k (f.subst g) := by
  -- Below degree `N`, powers of the truncation of `g` agree with powers of `g`.
  have hpow (n : ℕ) : ((trunc N g) ^ n).coeff k = coeff k (g ^ n) := by
    rw [← Polynomial.coeff_coe, Polynomial.coe_pow, ← coeff_coe_trunc_of_lt hN, trunc_trunc_pow,
      coeff_coe_trunc_of_lt hN]
  rw [coeff_subst_eq_sum_range f hg, Polynomial.comp, eval₂_trunc_eq_sum_range,
    Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul, hpow, smul_eq_mul]
  -- The coefficient of `X ^ k` in `g ^ n` vanishes for `n > k`.
  refine (Finset.sum_subset (Finset.range_subset_range.mpr hM) fun n _ hn ↦ ?_).symm
  rw [coeff_pow_eq_zero_of_lt hg (by grind : k < n), mul_zero]

/-- A nilpotent constant can be substituted into a power series. -/
theorem HasSubst.C {R : Type*} [CommRing R] {x : R} (hx : IsNilpotent x) :
    HasSubst (C x) := by
  simpa only [HasSubst, ← constantCoeff_eq, constantCoeff_C] using hx

/-- If `f` has constant coefficient `1`, then `f - 1` has zero constant coefficient and can be
substituted into any power series. -/
theorem HasSubst.sub_one {R : Type*} [CommRing R] {f : R⟦X⟧} (hf : constantCoeff f = 1) :
    HasSubst (f - 1) :=
  .of_constantCoeff_zero' (by simp [hf])

/-- Substituting into the zero series gives zero, even without a substitutability hypothesis. -/
@[simp]
theorem subst_zero {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    {τ : Type*} (a : MvPowerSeries τ S) : (0 : R⟦X⟧).subst a = 0 := by
  simpa only [subst_def, MvPolynomial.coe_zero, map_zero] using
    (MvPowerSeries.subst_coe (a := fun _ : Unit ↦ a) (0 : MvPolynomial Unit R))

/-- Substitution preserves the constant series one. -/
@[simp]
theorem subst_one {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    {τ : Type*} (a : MvPowerSeries τ S) : (1 : R⟦X⟧).subst a = 1 := by
  simpa only [subst_def, MvPolynomial.coe_one, map_one] using
    (MvPowerSeries.subst_coe (a := fun _ : Unit ↦ a) (1 : MvPolynomial Unit R))

/-- Substituting `X ^ b` into `X ^ a` multiplies the exponents. -/
theorem subst_X_pow_X_pow {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    (a : ℕ) {b : ℕ} (hb : b ≠ 0) :
    (X ^ a : R⟦X⟧).subst (X ^ b : S⟦X⟧) = X ^ (a * b) := by
  simp [subst_pow (.X_pow hb), subst_X (.X_pow hb), ← pow_mul, Nat.mul_comm]

/-- Substituting `a` into `X + e Xᵏ` gives `a + e aᵏ`. -/
theorem subst_X_add_C_mul_X_pow {R τ : Type*} [CommRing R] {a : MvPowerSeries τ R}
    (ha : HasSubst a) (e : R) (k : ℕ) :
    subst a (X + C e * X ^ k) = a + MvPowerSeries.C e * a ^ k := by
  rw [subst_add ha, subst_mul ha, subst_pow ha, subst_X ha, subst_C]

/-- The `(n + 1)`-st coefficient of `f (X * M)` is the `n`-th coefficient of `M * g (X * M)`,
where `g = (f - f(0)) / X` is the shift of `f`. -/
theorem coeff_succ_subst_X_mul {R : Type*} [CommRing R] (M f : R⟦X⟧) (n : ℕ) :
    coeff (n + 1) (f.subst (X * M)) =
      coeff n (M * (mk fun p => coeff (p + 1) f).subst (X * M)) := by
  have hP : HasSubst (X * M) := HasSubst.of_constantCoeff_zero' (by simp)
  conv_lhs => rw [f.eq_X_mul_shift_add_const]
  rw [subst_add hP, subst_mul hP, subst_X hP, subst_C, mul_assoc, map_add, coeff_succ_X_mul,
    add_eq_left]
  exact (coeff_C _ _).trans (ite_eq_right_iff.2 fun h => absurd h n.succ_ne_zero)

section Nilpotent

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]

/-- Substituting a possibly multivariate series over an `R`-algebra whose `n`th power vanishes
uses only the coefficients below `n`. -/
theorem subst_eq_aeval_trunc_of_pow_eq_zero {τ : Type*} {a : MvPowerSeries τ S} {n : ℕ}
    (hn : a ^ n = 0) (f : R⟦X⟧) :
    f.subst a = Polynomial.aeval a (trunc n f) := by
  have ha : HasSubst a := IsNilpotent.map ⟨n, hn⟩ MvPowerSeries.constantCoeff
  conv_lhs => rw [eq_X_pow_mul_shift_add_trunc n f]
  rw [subst_add ha, subst_mul ha, subst_pow ha, subst_X ha, hn, zero_mul, zero_add,
    subst_coe ha]

/-- A nilpotent constant in an `R`-algebra substitutes by algebra evaluation of a finite
truncation. -/
theorem subst_C_eq_C_aeval_trunc {x : S} {n : ℕ} (hn : x ^ n = 0) (f : R⟦X⟧) :
    f.subst (C x) = C (Polynomial.aeval x (trunc n f)) := by
  rw [subst_eq_aeval_trunc_of_pow_eq_zero (n := n) (by rw [← map_pow, hn, map_zero])]
  simpa only [IsScalarTower.toAlgHom_apply, algebraMap_eq] using
    Polynomial.aeval_algHom_apply (IsScalarTower.toAlgHom R S S⟦X⟧) x (trunc n f)

end Nilpotent

/-- A nonzero power series of zero constant coefficient has positive integer order, so it
multiplies orders under substitution by a positive integer. -/
theorem toNat_order_ne_zero {R : Type*} [Semiring R] {φ : R⟦X⟧} (hφ : constantCoeff φ = 0)
    (hφ₀ : φ ≠ 0) : φ.order.toNat ≠ 0 := by
  rw [Ne, ENat.toNat_eq_zero, not_or, order_eq_top]
  exact ⟨order_ne_zero_iff_constCoeff_eq_zero.mpr hφ, hφ₀⟩

variable {R : Type*} [CommRing R] [NoZeroDivisors R] {φ : R⟦X⟧}

/-- Substituting a power series `φ` of zero constant coefficient multiplies orders:
`ord (f (φ)) = ord φ * ord f`. -/
theorem order_subst (hφ : constantCoeff φ = 0) (f : R⟦X⟧) :
    PowerSeries.order (f.subst φ) = φ.order * f.order := by
  have ha : HasSubst φ := .of_constantCoeff_zero' hφ
  rcases eq_or_ne f 0 with rfl | hf
  · rw [← coe_substAlgHom ha, map_zero, order_zero, ENat.mul_top]
    exact order_ne_zero_iff_constCoeff_eq_zero.mpr hφ
  have : Nontrivial R := have := nontrivial_of_ne f 0 hf; (C (R := R)).domain_nontrivial
  -- Write `f = X ^ m * g` with `m = ord f`; then `g (φ)` has the nonzero constant coefficient
  -- of `g`, so it has order zero.
  have hg : PowerSeries.order (f.divXPowOrder.subst φ) = 0 := by
    rw [← not_ne_iff, order_ne_zero_iff_constCoeff_eq_zero]
    have h := constantCoeff_subst_of_constantCoeff_zero hφ f.divXPowOrder
    rw [Algebra.algebraMap_self_apply] at h
    -- `h` is stated with the multivariate constant coefficient, which is the univariate one
    rw [show constantCoeff (f.divXPowOrder.subst φ) = f.divXPowOrder.constantCoeff from h]
    exact constantCoeff_divXPowOrder_eq_zero_iff.not.mpr hf
  nth_rw 1 [← X_pow_order_mul_divXPowOrder (f := f)]
  rw [subst_mul ha, subst_pow ha, subst_X ha, order_mul, order_pow, hg, add_zero, nsmul_eq_mul,
    coe_toNat_order hf, mul_comm]

/-- Substituting a nonzero multivariate power series `q` of zero constant coefficient over a
faithful `R`-algebra without zero divisors into `R⟦X⟧` sends only `0` to `0`. -/
theorem subst_eq_zero_iff {R S : Type*} [CommRing R] [CommRing S] [NoZeroDivisors S]
    [Algebra R S] [FaithfulSMul R S] {σ : Type*} {q : MvPowerSeries σ S}
    (hq : MvPowerSeries.constantCoeff q = 0) (hq₀ : q ≠ 0) {f : R⟦X⟧} :
    f.subst q = 0 ↔ f = 0 := by
  have hs : HasSubst q := .of_constantCoeff_zero hq
  refine ⟨fun hf ↦ ?_, fun hf ↦ by simp [hf]⟩
  by_contra hf₀
  nth_rw 1 [← f.X_pow_order_mul_divXPowOrder] at hf
  rw [subst_mul hs, subst_pow hs, subst_X hs] at hf
  rcases mul_eq_zero.mp hf with hpow | hg
  · exact pow_ne_zero _ hq₀ hpow
  · have hc := congrArg MvPowerSeries.constantCoeff hg
    rw [map_zero, constantCoeff_subst_of_constantCoeff_zero hq,
      map_eq_zero_iff _ (FaithfulSMul.algebraMap_injective R S)] at hc
    exact (constantCoeff_divXPowOrder_eq_zero_iff.not.mpr hf₀) hc

/-- Substituting a nonzero substitutable multivariate power series `q` over a faithful `R`-algebra
without zero divisors into `R⟦X⟧` is injective. -/
theorem substAlgHom_injective {R S : Type*} [CommRing R] [CommRing S] [NoZeroDivisors S]
    [Algebra R S] [FaithfulSMul R S] {σ : Type*} {q : MvPowerSeries σ S}
    (hq : HasSubst q) (hq₀ : q ≠ 0) :
    Function.Injective (substAlgHom (R := R) hq) :=
  (injective_iff_map_eq_zero _).mpr fun _ hf ↦ by
    rw [coe_substAlgHom] at hf
    exact (subst_eq_zero_iff hq.eq_zero hq₀).mp hf

/-- A nonzero power series `φ` of zero constant coefficient is transcendental over the
coefficients: evaluating a polynomial at `φ` is substituting `φ` into it, which is injective. -/
theorem transcendental_of_constantCoeff_eq_zero (hφ : constantCoeff φ = 0) (hφ₀ : φ ≠ 0) :
    Transcendental R φ := by
  rintro ⟨q, hq, hq0⟩
  rw [← subst_coe (.of_constantCoeff_zero' hφ), subst_eq_zero_iff hφ hφ₀,
    Polynomial.coe_eq_zero_iff] at hq0
  exact hq hq0

section Algebra

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]

omit [Algebra R S] in
/-- Substitution by an admissible series commutes with any coefficient map. -/
theorem map_subst' (φ : R →+* S) {a : R⟦X⟧}
    (ha : HasSubst a) (f : R⟦X⟧) :
    map φ (f.subst a) = (map φ f).subst (map φ a) := by
  -- PowerSeries.map is MvPowerSeries.map with the variable type specialized to Unit.
  exact map_subst ha (h := φ) f

omit [Algebra R S] in
/-- Substitution commutes with coefficient maps in a commutative square `τ ∘ ι = ι' ∘ σ` of ring
homomorphisms: for a series `a` that can be substituted, applying `σ` to the coefficients,
substituting `a` and applying `ι'` is the same as applying `ι` and then `τ` to the coefficients and
substituting the image of `a` under `ι'`. -/
theorem map_subst_map_of_comp_eq {R' S' : Type*} [CommRing R'] [CommRing S'] {ι : R →+* S}
    {ι' : R' →+* S'} {σ : R →+* R'} {τ : S →+* S'} (h : τ.comp ι = ι'.comp σ) {a : R'⟦X⟧}
    (ha : HasSubst a) (f : R⟦X⟧) :
    map ι' ((map σ f).subst a) = (map τ (map ι f)).subst (map ι' a) := by
  rw [map_subst' _ ha, ← RingHom.comp_apply (map ι'), ← map_comp, ← h, map_comp,
    RingHom.comp_apply]

/-- Substitution is semilinear for the action of polynomials through
`PowerSeries.algebraPolynomial`: `(p • f) (a) = p (a) * f (a)`. -/
theorem subst_polynomial_smul {R S T τ : Type*} [CommSemiring R] [CommRing S] [CommRing T]
    [Algebra R S] [Algebra R T] [Algebra S T] [IsScalarTower R S T] {a : MvPowerSeries τ T}
    (ha : HasSubst a) (p : Polynomial R) (f : S⟦X⟧) :
    (p • f).subst a = Polynomial.aeval a p * f.subst a := by
  rw [Algebra.smul_def, subst_mul ha, algebraMap_apply', ← Polynomial.polynomial_map_coe,
    subst_coe ha, Polynomial.aeval_map_algebraMap]

/-- A variant of `constantCoeff_subst_of_constantCoeff_zero` using `PowerSeries.constantCoeff`
instead of `MvPowerSeries.constantCoeff`. -/
theorem constantCoeff_subst_of_constantCoeff_zero' {a : S⟦X⟧} (ha : constantCoeff a = 0)
    (f : R⟦X⟧) : constantCoeff (f.subst a) = algebraMap R S (constantCoeff f) := by
  rw [constantCoeff_eq, constantCoeff_subst_of_constantCoeff_zero (by rwa [← constantCoeff_eq])]

/-- Substituting a series `a` of zero constant coefficient into a series whose constant
coefficient has nonzero image gives a nonzero series, since the substitution keeps the constant
coefficient. -/
theorem subst_ne_zero_of_constantCoeff_eq_zero {a : S⟦X⟧} (ha : constantCoeff a = 0) {f : R⟦X⟧}
    (hf : algebraMap R S (constantCoeff f) ≠ 0) : f.subst a ≠ 0 := fun h => hf <| by
  rw [← constantCoeff_subst_of_constantCoeff_zero' ha, h, map_zero]

/-- The linear coefficient of `f (a)`, for `a` of zero constant coefficient, is the product of
the linear coefficients of `f` and `a`. -/
theorem coeff_one_subst {a : S⟦X⟧} (ha : constantCoeff a = 0) (f : R⟦X⟧) :
    coeff 1 (f.subst a) = algebraMap R S (coeff 1 f) * coeff 1 a := by
  obtain ⟨b, rfl⟩ := X_dvd_iff.mpr ha
  rw [coeff_subst' (.of_constantCoeff_zero' ha), finsum_eq_single _ 1, pow_one, Algebra.smul_def]
  -- `(X * b) ^ d` has no linear term unless `d = 1`
  rintro (_ | _ | d) hd
  · simp
  · exact absurd rfl hd
  · simp [mul_pow, coeff_X_pow_mul']

/-- The quadratic coefficient of `f (a)`, for `a` of zero constant coefficient:
`coeff 2 (f (a)) = coeff 1 f • coeff 2 a + coeff 2 f • coeff 1 a ^ 2`. -/
theorem coeff_two_subst {a : S⟦X⟧} (ha : constantCoeff a = 0) (f : R⟦X⟧) :
    coeff 2 (f.subst a) = coeff 1 f • coeff 2 a + coeff 2 f • coeff 1 a ^ 2 := by
  -- the square of `a` contributes only the square of its linear coefficient
  have hsq : coeff 2 (a ^ 2) = coeff 1 a ^ 2 :=
    coeff_pow_mul_of_le_order (n := 1) (one_le_order_iff_constCoeff_eq_zero.mpr ha) 2
  rw [coeff_subst_eq_sum_range f ha]
  simp [Finset.sum_range_succ, hsq, coeff_one]

/-- If `f` and `a` have orders at least `n` and `d > 0`, respectively, then only the degree-`n`
term of `f` contributes to the coefficient of `f (a)` in degree `d * n`. -/
theorem coeff_subst_of_le_order (f : R⟦X⟧) {a : S⟦X⟧} {d n : ℕ}
    (hd : 0 < d) (ha : (d : ℕ∞) ≤ a.order) (hf : (n : ℕ∞) ≤ f.order) :
    coeff (d * n) (f.subst a) = algebraMap R S (coeff n f) * coeff d a ^ n := by
  have ha₀ := one_le_order_iff_constCoeff_eq_zero.mp ((Nat.one_le_cast.mpr hd).trans ha)
  rw [coeff_subst' (.of_constantCoeff_zero' ha₀), finsum_eq_single _ n, Algebra.smul_def]
  · rw [coeff_pow_mul_of_le_order ha n]
  intro i hi
  rcases lt_or_gt_of_ne hi with hlt | hgt
  · rw [coeff_of_lt_order i ((Nat.cast_lt.mpr hlt).trans_le hf), zero_smul]
  · have hpow : ((d * i : ℕ) : ℕ∞) ≤ (a ^ i).order := by
      simpa only [nsmul_eq_mul, Nat.cast_mul, mul_comm] using
        (nsmul_le_nsmul_right ha i).trans (le_order_pow a i)
    rw [coeff_of_lt_order _ ((Nat.cast_lt.mpr (Nat.mul_lt_mul_of_pos_left hgt hd)).trans_le hpow),
      smul_zero]

/-- **The lowest coefficient of a substitution into a series of large order.** If `f` has order
at least `n` and `a` has zero constant coefficient, then the coefficient of `Xⁿ` in `f (a)` is
`c a₁ ^ n`, where `c` is the coefficient of `Xⁿ` in `f` and `a₁` is the linear coefficient of
`a`. -/
theorem coeff_subst_eq_mul_pow {a : S⟦X⟧} (ha : constantCoeff a = 0) {f : R⟦X⟧} {n : ℕ}
    (hn : n ≤ f.order) : coeff n (f.subst a) = algebraMap R S (coeff n f) * coeff 1 a ^ n := by
  simpa using f.coeff_subst_of_le_order (d := 1) Nat.one_pos
    (one_le_order_iff_constCoeff_eq_zero.mpr ha) hn

/-- **The lowest coefficient of a substitution of a series of large order.** If `f` and `a` have
zero constant coefficient and `a` has order at least `n`, then the coefficient of `Xⁿ` in `f (a)`
is `f₁ c`, where `f₁` is the linear coefficient of `f` and `c` is the coefficient of `Xⁿ` in
`a`. -/
theorem coeff_subst_eq_mul {a : S⟦X⟧} (ha : constantCoeff a = 0) {f : R⟦X⟧}
    (hf : constantCoeff f = 0) {n : ℕ} (hn : n ≤ a.order) :
    coeff n (f.subst a) = algebraMap R S (coeff 1 f) * coeff n a := by
  rw [coeff_subst' (.of_constantCoeff_zero' ha), finsum_eq_single _ 1, pow_one, Algebra.smul_def]
  rintro (_ | _ | d) hd
  · simp [hf]
  · exact absurd rfl hd
  -- `a ^ (d + 2)` is divisible by `Xⁿ * X`, so it has no `Xⁿ` term
  · have hdvd : X ^ (n + 1) ∣ a ^ (d + 2) := by
      rw [pow_succ]
      refine (mul_dvd_mul (X_pow_dvd_iff.mpr fun m hm ↦ coeff_of_lt_order m
        ((Nat.cast_lt.mpr hm).trans_le hn)) (X_dvd_iff.mpr ha)).trans ⟨a ^ d, by ring⟩
    rw [X_pow_dvd_iff.mp hdvd n (Nat.lt_succ_self n), smul_zero]

/-- If a unit `u` is the substitution `f (a)` of a unit `f`, then its inverse is the substitution
`f⁻¹ (a)` of the inverse. -/
theorem coe_inv_eq_subst_of_coe_eq_subst {τ : Type*} {a : MvPowerSeries τ S} (ha : HasSubst a)
    {f : R⟦X⟧ˣ} {u : (MvPowerSeries τ S)ˣ} (hu : (u : MvPowerSeries τ S) = (f : R⟦X⟧).subst a) :
    ((u⁻¹ : (MvPowerSeries τ S)ˣ) : MvPowerSeries τ S) = ((f⁻¹ : R⟦X⟧ˣ) : R⟦X⟧).subst a := by
  refine Units.inv_eq_of_mul_eq_one_right ?_
  rw [hu, ← coe_substAlgHom ha, ← map_mul, Units.mul_inv, map_one]

/-- Substituting a series over an `R`-algebra `S`, in any variables, into a series over `R`, one may
first map the coefficients of the latter to `S`. -/
theorem subst_map_algebraMap {τ : Type*} {a : MvPowerSeries τ S} (ha : HasSubst a) (f : R⟦X⟧) :
    (map (algebraMap R S) f).subst a = f.subst a := by
  rw [map_algebraMap_eq_subst_X, subst_comp_subst_apply HasSubst.X' ha, subst_X ha]

/-- An `R`-algebra map `σ` from `R⟦X⟧` to power series over `S`, in any variables, such that `σ X`
can be substituted is the substitution `f ↦ f (σ X)`. No continuity hypothesis is needed. -/
theorem algHom_eq_substAlgHom {τ : Type*} {σ : R⟦X⟧ →ₐ[R] MvPowerSeries τ S} (hσ : HasSubst (σ X)) :
    σ = substAlgHom hσ := by
  classical
  have hpoly (g : Polynomial R) : σ (g : R⟦X⟧) = substAlgHom hσ (g : R⟦X⟧) := by
    rw [algHom_coe_eq_aeval, algHom_coe_eq_aeval, substAlgHom_X]
  refine AlgHom.ext fun f ↦ MvPowerSeries.ext fun n ↦ ?_
  -- high powers of `σ X` have no terms at the exponents below `n`
  obtain ⟨m, key⟩ : ∃ m, ∀ g, MvPowerSeries.coeff n (σ X ^ m * g) = 0 := by
    obtain ⟨k, hk⟩ := hσ
    refine ⟨k + n.degree, fun g ↦ ?_⟩
    rw [MvPowerSeries.coeff_mul]
    refine Finset.sum_eq_zero fun p hp ↦ ?_
    rw [MvPowerSeries.coeff_eq_zero_of_constantCoeff_nilpotent hk, zero_mul]
    exact Nat.add_le_add_left
      (Finsupp.degree_mono (le_self_add.trans_eq (Finset.mem_antidiagonal.mp hp))) k
  -- The maps agree on the polynomial truncation. The remaining multiple of `X ^ m` has
  -- zero coefficient at `n` after either map is applied.
  rw [eq_X_pow_mul_shift_add_trunc m f]
  simp only [map_add, map_mul, map_pow, substAlgHom_X, key, zero_add]
  rw [hpoly]

/-- **Algebra homomorphisms commute with substitution**: for an `R`-algebra homomorphism `ψ` between
rings of power series, in any variables, and a series `a` such that both `a` and `ψ a` can be
substituted, the image of `f (a)` under `ψ` is `f (ψ a)`. No continuity hypothesis is needed. -/
theorem algHom_subst {τ υ T : Type*} [CommRing T] [Algebra R T]
    (ψ : MvPowerSeries τ S →ₐ[R] MvPowerSeries υ T) {a : MvPowerSeries τ S} (ha : HasSubst a)
    (hψ : HasSubst (ψ a)) (f : R⟦X⟧) :
    ψ (f.subst a) = f.subst (ψ a) := by
  have hX : ψ.comp (substAlgHom ha) X = ψ a := by rw [AlgHom.comp_apply, substAlgHom_X]
  have h := congr($(algHom_eq_substAlgHom (σ := ψ.comp (substAlgHom ha)) (hX ▸ hψ)) f)
  rwa [AlgHom.comp_apply, coe_substAlgHom, coe_substAlgHom, hX] at h

/-- The first-order Taylor formula: substituting a square-zero perturbation `a + h` of a
substitutable series `a` gives `f (a + h) = f (a) + h f' (a)`. -/
theorem subst_add_of_sq_eq_zero {a h : S⟦X⟧} (ha : HasSubst a) (hh : h ^ 2 = 0) (f : R⟦X⟧) :
    f.subst (a + h) = f.subst a + h * (d⁄dX f).subst a := by
  -- `g ↦ g (a) + h g' (a)` is an algebra map, multiplicative by the Leibniz rule and `h ^ 2 = 0`,
  -- and it sends `X` to `a + h`, so it is the substitution of `a + h`.
  let T : R⟦X⟧ →ₐ[R] S⟦X⟧ :=
    { toFun g := substAlgHom ha g + h * substAlgHom ha (d⁄dX g)
      map_one' := by simp
      map_mul' g₁ g₂ := by
        simp only [map_mul, Derivation.leibniz, smul_eq_mul, map_add]
        linear_combination (-(substAlgHom ha (d⁄dX g₁) * substAlgHom ha (d⁄dX g₂))) * hh
      map_zero' := by simp
      map_add' g₁ g₂ := by
        simp only [map_add]
        ring
      commutes' r := by
        simp only [Derivation.map_algebraMap, map_zero, mul_zero, add_zero, AlgHom.commutes] }
  have hT (g : R⟦X⟧) : T g = g.subst a + h * (d⁄dX g).subst a := by
    simp [T, coe_substAlgHom]
  have hTX : T X = a + h := by rw [hT, derivative_X, subst_X ha, subst_one, mul_one]
  have hσ := congr($(algHom_eq_substAlgHom (σ := T) (hTX ▸ ha.add (.map ⟨2, hh⟩ _))) f)
  rw [coe_substAlgHom, hTX, hT] at hσ
  exact hσ.symm

/-- The first-order Taylor formula at `X`: substituting a square-zero perturbation `X + h` of
`X` gives `f (X + h) = f + h f'`. -/
theorem subst_X_add_of_sq_eq_zero {h : S⟦X⟧} (hh : h ^ 2 = 0) (f : S⟦X⟧) :
    f.subst (X + h) = f + h * d⁄dX f := by
  rw [subst_add_of_sq_eq_zero HasSubst.X' hh, X_subst, X_subst]

/-- Substituting a series of zero constant coefficient preserves divisibility by `X ^ n`. -/
theorem X_pow_dvd_subst {a : S⟦X⟧} (ha : constantCoeff a = 0) {n : ℕ} {f : R⟦X⟧}
    (hf : X ^ n ∣ f) : X ^ n ∣ f.subst a := by
  have ha' : HasSubst a := .of_constantCoeff_zero' ha
  obtain ⟨g, rfl⟩ := hf
  rw [subst_mul ha', subst_pow ha', subst_X ha']
  exact (pow_dvd_pow_of_dvd (X_dvd_iff.mpr ha) n).mul_right _

/-- Modulo the substituted series `a`, in any variables, the substitution `f (a)` is the constant
coefficient of `f`. -/
theorem dvd_subst_sub_C_constantCoeff {τ : Type*} {a : MvPowerSeries τ S} (ha : HasSubst a)
    (f : R⟦X⟧) : a ∣ f.subst a - MvPowerSeries.C (algebraMap R S (constantCoeff f)) := by
  obtain ⟨g, hg⟩ : X ∣ f - C (constantCoeff f) := X_dvd_iff.mpr (by simp)
  have hC : MvPowerSeries.C (algebraMap R S (constantCoeff f)) =
      substAlgHom ha (C (constantCoeff f)) := by
    simpa [algebraMap_apply, MvPowerSeries.algebraMap_apply] using
      ((substAlgHom ha).commutes (constantCoeff f)).symm
  rw [hC, ← coe_substAlgHom ha, ← map_sub, hg, map_mul, substAlgHom_X]
  exact dvd_mul_right _ _

/-- A series `a`, in any variables, divides `f (a)` when `f` has zero constant coefficient. -/
theorem dvd_subst_of_constantCoeff_eq_zero {τ : Type*} {a : MvPowerSeries τ S} (ha : HasSubst a)
    {f : R⟦X⟧} (hf : constantCoeff f = 0) : a ∣ f.subst a := by
  simpa [hf] using dvd_subst_sub_C_constantCoeff ha f

open scoped Polynomial

/-- Substitution by a series of zero constant coefficient descends to each finite jet algebra. -/
noncomputable def jetSubstAlgHom (N : ℕ) (a : R⟦X⟧) (ha : constantCoeff a = 0) :
    AdjoinRoot (Polynomial.X ^ N : R[X]) →ₐ[R] AdjoinRoot (Polynomial.X ^ N : R[X]) :=
  AlgHom.liftOfSurjective (jet R N) jet_surjective
    ((jet R N).comp (substAlgHom (.of_constantCoeff_zero' ha))) fun f hf ↦ by
      rw [RingHom.mem_ker]
      -- The kernel exposes the `toRingHom` projection, so `AlgHom.comp_apply` cannot
      -- rewrite it. Expose the definitionally equal algebra-hom application instead.
      change (jet R N) ((substAlgHom (.of_constantCoeff_zero' ha)) f) = 0
      rw [coe_substAlgHom, jet_eq_zero_iff]
      exact X_pow_dvd_subst ha (jet_eq_zero_iff.mp hf)

@[simp]
theorem jetSubstAlgHom_jet (N : ℕ) (a : R⟦X⟧) (ha : constantCoeff a = 0) (f : R⟦X⟧) :
    jetSubstAlgHom N a ha (jet R N f) = jet R N (f.subst a) := by
  simp [jetSubstAlgHom, coe_substAlgHom]

/-- The root is sent to the jet of the substituted series. -/
@[simp]
theorem jetSubstAlgHom_root (N : ℕ) (a : R⟦X⟧) (ha : constantCoeff a = 0) :
    jetSubstAlgHom N a ha (AdjoinRoot.root (Polynomial.X ^ N : R[X])) = jet R N a := by
  rw [← jet_X, jetSubstAlgHom_jet, subst_X (.of_constantCoeff_zero' ha)]

/-- Substitution by `X` induces the identity on every jet algebra. -/
@[simp]
theorem jetSubstAlgHom_X {R : Type*} [CommRing R] (N : ℕ) :
    jetSubstAlgHom N (X : R⟦X⟧) constantCoeff_X = AlgHom.id R _ :=
  AdjoinRoot.algHom_ext (by simp)

/-- Composing truncated substitutions is substitution by the composite series. -/
theorem jetSubstAlgHom_comp {R : Type*} [CommRing R] (N : ℕ) (a b : R⟦X⟧)
    (ha : constantCoeff a = 0) (hb : constantCoeff b = 0) :
    (jetSubstAlgHom N b hb).comp (jetSubstAlgHom N a ha) =
      jetSubstAlgHom N (a.subst b)
        (by simp [constantCoeff_subst_of_constantCoeff_zero' hb, ha]) :=
  AdjoinRoot.algHom_ext (by simp)

section JetBaseChange

open scoped TensorProduct

variable {N M : ℕ}

/-- Substitution by any series vanishing at zero respects truncation to shorter jets. -/
theorem algHomOfDvd_jetSubstAlgHom (h : N ≤ M) (a : R⟦X⟧) (ha : constantCoeff a = 0)
    (x : AdjoinRoot (Polynomial.X ^ M : R[X])) :
    AdjoinRoot.algHomOfDvd R (Polynomial.X ^ M : R[X]) (Polynomial.X ^ N)
      (pow_dvd_pow Polynomial.X h) (jetSubstAlgHom M a ha x) = jetSubstAlgHom N a ha
      (AdjoinRoot.algHomOfDvd R _ _ (pow_dvd_pow Polynomial.X h) x) := by
  obtain ⟨f, rfl⟩ := jet_surjective x
  rw [jetSubstAlgHom_jet, algHomOfDvd_jet h, algHomOfDvd_jet h, jetSubstAlgHom_jet]

omit [Algebra R S] in
/-- Changing coefficients carries jet substitution to substitution by the image series. -/
theorem map_jetSubstAlgHom (φ : R →+* S) (a : R⟦X⟧) (ha : constantCoeff a = 0)
    (x : AdjoinRoot (Polynomial.X ^ N : R[X])) :
    AdjoinRoot.map φ (Polynomial.X ^ N : R[X]) (Polynomial.X ^ N : S[X]) (by simp)
      (jetSubstAlgHom N a ha x) =
      jetSubstAlgHom N (map φ a) (by rw [constantCoeff_map, ha, map_zero])
      (AdjoinRoot.map φ _ _ (by simp) x) := by
  obtain ⟨f, rfl⟩ := jet_surjective x
  rw [jetSubstAlgHom_jet, map_jet, map_jet, jetSubstAlgHom_jet]
  rw [map_subst' φ (.of_constantCoeff_zero' ha)]

/-- Extending scalars on jets intertwines substitution by the original and mapped series. -/
theorem jetSubstAlgHom_tensorXPowAlgEquiv (a : R⟦X⟧) (ha : constantCoeff a = 0)
    (x : AdjoinRoot (Polynomial.X ^ N : R[X]) ⊗[R] S) :
    jetSubstAlgHom N (map (algebraMap R S) a) (by rw [constantCoeff_map, ha, map_zero])
        (AdjoinRoot.tensorXPowAlgEquiv R S N x) =
      AdjoinRoot.tensorXPowAlgEquiv R S N
        (Algebra.TensorProduct.map (jetSubstAlgHom N a ha) (AlgHom.id R S) x) := by
  induction x using TensorProduct.inductionOn with
  | tmul x y =>
    obtain ⟨f, rfl⟩ := jet_surjective x
    have hm : HasSubst (map (algebraMap R S) a) :=
      .of_constantCoeff_zero' (by rw [constantCoeff_map, ha, map_zero])
    simp only [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, jetSubstAlgHom_jet,
      tensorXPowAlgEquiv_jet_tmul, subst_mul hm, subst_C]
    rw [map_subst' (algebraMap R S) (.of_constantCoeff_zero' ha), PowerSeries.C_apply]
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]

end JetBaseChange

/-- Substitution into a multivariate series respects congruence modulo `X ^ n` of the substituted
families: if `a s ≡ b s` modulo `X ^ n` for every `s`, then `G (a) ≡ G (b)` modulo `X ^ n`. -/
theorem X_pow_dvd_subst_sub_subst_of_forall_dvd {σ : Type*} (G : MvPowerSeries σ R)
    {a b : σ → S⟦X⟧} (ha : MvPowerSeries.HasSubst a) (hb : MvPowerSeries.HasSubst b) {n : ℕ}
    (hab : ∀ s, X ^ n ∣ a s - b s) :
    X ^ n ∣ G.subst a - G.subst b := by
  -- Modulo `X ^ n` the two families agree, hence so do the monomials `aᵈ` and `bᵈ`.
  have hq (s : σ) : Ideal.Quotient.mk (Ideal.span {X ^ n}) (a s) =
      Ideal.Quotient.mk (Ideal.span {X ^ n}) (b s) :=
    Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton.mpr (hab s))
  have hd (d : σ →₀ ℕ) :
      X ^ n ∣ (d.prod fun s k ↦ a s ^ k) - d.prod fun s k ↦ b s ^ k := by
    rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq, map_finsuppProd, map_finsuppProd]
    simp only [map_pow, hq]
  refine X_pow_dvd_iff.mpr fun m hm ↦ ?_
  rw [coeff_def Finsupp.single_eq_same, MvPowerSeries.coeff_subst_sub_subst ha hb]
  exact finsum_eq_zero_of_forall_eq_zero fun d ↦ by
    rw [← coeff_def Finsupp.single_eq_same, X_pow_dvd_iff.mp (hd d) m hm, smul_zero]

/-- Substitution respects congruence modulo `X ^ n` of the substituted series: if `a ≡ b` modulo
`X ^ n`, then `f (a) ≡ f (b)` modulo `X ^ n`. For `n ≠ 0` the congruence forces `b` to have
zero constant coefficient as well, so only `a` needs it. This is the one-variable case of
`PowerSeries.X_pow_dvd_subst_sub_subst_of_forall_dvd`. -/
theorem X_pow_dvd_subst_sub_subst {a b : S⟦X⟧} (ha : constantCoeff a = 0)
    {n : ℕ} (hab : X ^ n ∣ a - b) (f : R⟦X⟧) :
    X ^ n ∣ f.subst a - f.subst b := by
  rcases n.eq_zero_or_pos with rfl | hn
  · simp
  have hb : constantCoeff b = 0 := by
    have := X_dvd_iff.mp ((dvd_pow_self X hn.ne').trans hab)
    rwa [map_sub, ha, zero_sub, neg_eq_zero] at this
  have ha' : HasSubst a := .of_constantCoeff_zero' ha
  have hb' : HasSubst b := .of_constantCoeff_zero' hb
  simpa only [subst_def] using
    X_pow_dvd_subst_sub_subst_of_forall_dvd f ha'.const hb'.const fun _ ↦ hab

/-- **The lowest homogeneous component of a substitution.** If `φ` is a multivariate power
series of zero constant coefficient and `f` has order at least `n`, then the degree-`n` homogeneous
component of `f (φ)` is `c φ₁ ^ n`, where `c` is the coefficient of `Xⁿ` in `f` and `φ₁` is the
linear part of `φ`. -/
theorem homogeneousComponent_subst_of_le_order {σ : Type*} {φ : MvPowerSeries σ S}
    (hφ : MvPowerSeries.constantCoeff φ = 0) {f : R⟦X⟧} {n : ℕ} (hn : n ≤ f.order) :
    MvPowerSeries.homogeneousComponent n (f.subst φ) =
      MvPowerSeries.C (algebraMap R S (coeff n f)) *
        MvPowerSeries.homogeneousComponent 1 φ ^ n := by
  have hφ' : HasSubst φ := .of_constantCoeff_zero hφ
  obtain ⟨g, rfl⟩ : X ^ n ∣ f :=
    X_pow_dvd_iff.mpr fun m hm ↦ coeff_of_lt_order m ((Nat.cast_lt.mpr hm).trans_le hn)
  -- `f (φ) = φ ^ n * g (φ)`, and the degree-zero component of `g (φ)` is its constant term
  have hmul := MvPowerSeries.homogeneousComponent_mul_of_le_order (p := n) (q := 0)
    (MvPowerSeries.le_order_pow_of_constantCoeff_eq_zero n hφ)
    (zero_le (a := (g.subst φ : MvPowerSeries σ S).order))
  have hpow := MvPowerSeries.homogeneousComponent_pow_of_le_order (p := 1)
    (MvPowerSeries.one_le_order_iff_constCoeff_eq_zero.mpr hφ) n
  simp only [add_zero, mul_one] at hmul hpow
  rw [subst_mul hφ', subst_pow hφ', subst_X hφ', hmul, hpow]
  simp [mul_comm, constantCoeff_subst_of_constantCoeff_zero hφ, coeff_mul_X_pow']

/-- The family `i ↦ g(Xᵢ)` of a series `g` of zero constant coefficient can be substituted into
series in finitely many variables. -/
theorem hasSubst_subst_X {σ : Type*} [Finite σ] {g : R⟦X⟧} (hg : constantCoeff g = 0) :
    MvPowerSeries.HasSubst fun i : σ ↦ g.subst (MvPowerSeries.X i : MvPowerSeries σ S) :=
  MvPowerSeries.hasSubst_of_constantCoeff_zero fun i ↦
    constantCoeff_subst_eq_zero (MvPowerSeries.constantCoeff_X (R := S) i) g hg

/-- The coefficient of `X^d` in `f (a)`, for `a` of zero constant coefficient, is the finite sum
`∑_{n ≤ |d|} fₙ [X^d] aⁿ`: the powers `aⁿ` with `n > |d|` have order greater than `|d|`. This is the
finite form of Mathlib's `PowerSeries.coeff_subst`. -/
theorem coeff_subst_eq_sum_range_degree {τ : Type*} {a : MvPowerSeries τ S}
    (ha : MvPowerSeries.constantCoeff a = 0) (f : R⟦X⟧) (d : τ →₀ ℕ) :
    MvPowerSeries.coeff d (f.subst a) =
      ∑ n ∈ Finset.range (d.degree + 1), coeff n f • MvPowerSeries.coeff d (a ^ n) := by
  rw [coeff_subst (.of_constantCoeff_zero ha)]
  refine finsum_eq_sum_of_support_subset _ fun n hn ↦ ?_
  rw [Finset.coe_range, Set.mem_Iio, Nat.lt_succ_iff]
  by_contra! h
  refine hn ?_
  dsimp only
  rw [MvPowerSeries.coeff_of_lt_order, smul_zero]
  exact (Nat.cast_lt.mpr h).trans_le (MvPowerSeries.le_order_pow_of_constantCoeff_eq_zero n ha)

/-- If `f` and the substitutable series `a` have coefficients in a subring `A`, then so does
`f (a)`: it is the image of the substitution computed over `A`. -/
theorem coeff_subst_mem {τ : Type*} {A : Subring S} {a : MvPowerSeries τ S} (ha : HasSubst a)
    (ha' : ∀ d, MvPowerSeries.coeff d a ∈ A) {f : S⟦X⟧} (hf : ∀ n, coeff n f ∈ A)
    (d : τ →₀ ℕ) : MvPowerSeries.coeff d (f.subst a) ∈ A := by
  obtain ⟨aA, rfl⟩ : ∃ aA, MvPowerSeries.map A.subtype aA = a :=
    ⟨_, MvPowerSeries.map_toSubring a A ha'⟩
  obtain ⟨fA, rfl⟩ : ∃ fA, map A.subtype fA = f := ⟨_, map_toSubring f A hf⟩
  have haA : HasSubst aA := by
    rwa [HasSubst, MvPowerSeries.constantCoeff_map, IsNilpotent.map_iff A.subtype_injective] at ha
  rw [← map_subst haA, MvPowerSeries.coeff_map]
  exact Subtype.mem _

/-- A rescaling `c • a (M X)` of a substitutable series is substitutable. -/
theorem HasSubst.smul_rescale {a : S⟦X⟧} (ha : HasSubst a) (c M : S) :
    HasSubst (c • rescale M a) :=
  HasSubst.smul' c (show IsNilpotent (constantCoeff (rescale M a)) by
    rwa [← coeff_zero_eq_constantCoeff_apply, coeff_rescale, pow_zero, one_mul,
      coeff_zero_eq_constantCoeff_apply])

/-- Rescaling the variable commutes with substitution: `f (a) (c X) = f (a (c X))`. -/
theorem rescale_subst {a : S⟦X⟧} (ha : HasSubst a) (c : S) (f : R⟦X⟧) :
    rescale c (f.subst a) = f.subst (rescale c a) := by
  rw [rescale_eq_subst, rescale_eq_subst, subst_comp_subst_apply ha (HasSubst.smul_X' c)]

/-- Substituting `c • a` into `f` is substituting `a` into the rescaling `f (c X)`. -/
theorem subst_smul_eq_subst_rescale {τ : Type*} {a : MvPowerSeries τ S} (ha : HasSubst a) (c : R)
    (f : R⟦X⟧) : f.subst (c • a) = (rescale c f).subst a := by
  rw [rescale_eq_subst, subst_comp_subst_apply (HasSubst.smul_X' c) ha, subst_smul ha, subst_X ha]

/-- The degree-`n` part of `f (φ)` is `a Xⁿ` when `f` has order at least `n` and coefficient `a`
of `Xⁿ`, and `φ = X + ⋯`. -/
theorem homogeneousComponent_subst_left_eq_C_mul_X_pow {f : R⟦X⟧} {φ : S⟦X⟧} {n : ℕ}
    (hn : n ≤ f.order) (hφ : constantCoeff φ = 0) (hφ₁ : coeff 1 φ = 1) :
    MvPowerSeries.homogeneousComponent n (f.subst φ) =
      MvPowerSeries.C (algebraMap R S (coeff n f)) * MvPowerSeries.X () ^ n := by
  rw [homogeneousComponent_subst_of_le_order hφ hn,
    MvPowerSeries.homogeneousComponent_one_eq_C_mul_X]
  simp [← coeff_def, hφ₁]

/-- The degree-`n` part of `φ (f)` is `a Xⁿ` when `f` has order at least `n ≥ 1` and coefficient
`a` of `Xⁿ`, and `φ = c + X + ⋯`: the constant term `c` only contributes in degree `0`, and the
terms of `φ` of degree at least two contribute in degree at least `2 n`. -/
theorem homogeneousComponent_subst_right_eq_C_mul_X_pow {f : S⟦X⟧} {φ : R⟦X⟧} {n : ℕ}
    (hn₀ : n ≠ 0) (hn : n ≤ f.order) (hφ₁ : coeff 1 φ = 1) :
    MvPowerSeries.homogeneousComponent n (φ.subst f) =
      MvPowerSeries.C (coeff n f) * MvPowerSeries.X () ^ n := by
  have hf₀ : constantCoeff f = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply]
    exact coeff_of_lt_order 0 ((Nat.cast_lt.mpr (Nat.pos_of_ne_zero hn₀)).trans_le hn)
  have hS : HasSubst f := .of_constantCoeff_zero' hf₀
  have h₂ : (2 : ℕ∞) ≤ (φ - X - C (constantCoeff φ)).order := nat_le_order _ 2 fun i hi ↦ by
    interval_cases i <;> simp [hφ₁]
  have hrest : ((n + 1 : ℕ) : ℕ∞) ≤ ((φ - X - C (constantCoeff φ)).subst f).order := by
    refine le_trans ?_ (le_order_subst _ hS _)
    rw [← order_eq_order]
    calc ((n + 1 : ℕ) : ℕ∞) ≤ (n : ℕ∞) * 2 := by exact_mod_cast (by omega : n + 1 ≤ n * 2)
      _ ≤ _ := mul_le_mul' hn h₂
  have hCs : (C (constantCoeff φ)).subst f =
      MvPowerSeries.C (algebraMap R S (constantCoeff φ)) := by
    rw [← coe_substAlgHom hS, ← MvPowerSeries.algebraMap_apply]
    exact (substAlgHom hS).commutes (constantCoeff φ)
  have hsplit : φ.subst f = (φ - X - C (constantCoeff φ)).subst f + f.subst X +
      MvPowerSeries.C (algebraMap R S (constantCoeff φ)) := by
    rw [subst_sub hS, subst_sub hS, subst_X hS, X_subst, hCs]
    ring
  rw [hsplit, map_add, map_add, MvPowerSeries.homogeneousComponent_of_lt_order_eq_zero
    ((Nat.cast_lt.mpr (Nat.lt_succ_self _)).trans_le hrest), _root_.zero_add,
    homogeneousComponent_subst_left_eq_C_mul_X_pow hn constantCoeff_X coeff_one_X,
    Algebra.algebraMap_self, RingHom.id_apply,
    MvPowerSeries.homogeneousComponent_C_of_ne_zero hn₀, add_zero]

end Algebra

section Perturbation

variable {R S σ : Type*} [CommRing R] [CommRing S] [Algebra R S]

/-- Two series of zero constant coefficient can be substituted as a pair. -/
theorem hasSubst_pair {f g : S⟦X⟧} (hf : constantCoeff f = 0) (hg : constantCoeff g = 0) :
    MvPowerSeries.HasSubst ![f, g] :=
  MvPowerSeries.hasSubst_of_constantCoeff_zero fun s ↦ by
    fin_cases s <;> simp [← constantCoeff_eq, hf, hg]

/-- Perturbing the entry `a s` of a substituted family `a` by `X ^ m * r` leaves the
coefficients of degree below `m` unchanged, and changes the coefficient of degree `m` by
`r(0)` times the coefficient of `Xₛ` in `G`. This is the one-variable case of
`MvPowerSeries.le_order_subst_update_add_sub`. -/
theorem coeff_subst_update_add_X_pow_mul [DecidableEq σ] (G : MvPowerSeries σ R)
    {a : σ → S⟦X⟧} (ha : MvPowerSeries.HasSubst a) (ha₀ : ∀ t, constantCoeff (a t) = 0) (s : σ)
    (r : S⟦X⟧) {m n : ℕ} (hm : m ≠ 0) (hn : n ≤ m) :
    coeff n (G.subst (Function.update a s (a s + X ^ m * r))) = coeff n (G.subst a) +
      if n = m then
        algebraMap R S (MvPowerSeries.coeff (Finsupp.single s 1) G) * constantCoeff r
      else 0 := by
  have he : (m : ℕ∞) ≤ (X ^ m * r : S⟦X⟧).order := by simp
  rw [order_eq_order] at he
  have h := MvPowerSeries.coeff_of_lt_order (d := Finsupp.single () n)
    ((show ((Finsupp.single () n).degree : ℕ∞) < ((m + 1 : ℕ) : ℕ∞) by
      rw [Finsupp.degree_single]
      exact_mod_cast Nat.lt_succ_of_le hn).trans_le
      (MvPowerSeries.le_order_subst_update_add_sub G ha ha₀ s hm he))
  rw [map_sub, map_sub, MvPowerSeries.coeff_smul, sub_eq_zero, sub_eq_iff_eq_add'] at h
  rw [← coeff_def Finsupp.single_eq_same] at h
  rw [h, coeff_X_pow_mul']
  by_cases hnm : n = m
  · simp [hnm]
  · simp [hnm, show ¬m ≤ n by omega]

/-- If `a` has zero constant coefficient, perturbing the outer series `f` by `X ^ n * u` changes the
coefficient of degree `n` of `f (a)` by `u(0) a₁ ^ n`, where `a₁` is the linear coefficient of `a`.
-/
theorem coeff_add_X_pow_mul_subst (f u : R⟦X⟧) {a : S⟦X⟧} (ha : constantCoeff a = 0) (n : ℕ) :
    coeff n ((f + X ^ n * u).subst a) =
      coeff n (f.subst a) + algebraMap R S (constantCoeff u) * coeff 1 a ^ n := by
  rw [subst_add (.of_constantCoeff_zero' ha), map_add,
    coeff_subst_eq_mul_pow (f := X ^ n * u) ha (by simp)]
  simp [coeff_X_pow_mul']

/-- Perturbing an input of zero constant coefficient by `X ^ m * r`, for `m ≠ 0`, changes
`f` by `X ^ m * s`, where `s(0)` is the linear coefficient of `f` times `r(0)`. -/
theorem exists_subst_add_X_pow_mul (f : R⟦X⟧) {a : S⟦X⟧} (ha : constantCoeff a = 0)
    (r : S⟦X⟧) {m : ℕ} (hm : m ≠ 0) :
    ∃ s : S⟦X⟧, f.subst (a + X ^ m * r) = f.subst a + X ^ m * s ∧
      constantCoeff s = algebraMap R S (coeff 1 f) * constantCoeff r := by
  have hcoeff (n : ℕ) (hn : n ≤ m) :
      coeff n (f.subst (a + X ^ m * r)) = coeff n (f.subst a) +
        if n = m then algebraMap R S (coeff 1 f) * constantCoeff r else 0 := by
    have h := coeff_subst_update_add_X_pow_mul f (a := fun _ : Unit => a)
      (MvPowerSeries.hasSubst_of_constantCoeff_zero fun _ => ha) (fun _ => ha) () r hm hn
    have hup : Function.update (fun _ : Unit => a) () (a + X ^ m * r) =
        fun _ => a + X ^ m * r := by
      funext i
      cases i
      simp
    rw [hup, ← subst_def, ← subst_def,
      ← coeff_def Finsupp.single_eq_same] at h
    exact h
  obtain ⟨s, hs⟩ : X ^ m ∣ f.subst (a + X ^ m * r) - f.subst a := by
    apply X_pow_dvd_iff.mpr
    intro n hn
    rw [map_sub, hcoeff n hn.le, ite_eq_right hn.ne, add_zero, sub_self]
  refine ⟨s, ?_, ?_⟩
  · linear_combination hs
  · have h := congrArg (coeff m) hs
    rw [map_sub, hcoeff m le_rfl, ite_eq_left rfl, coeff_X_pow_mul', ite_eq_left le_rfl,
      Nat.sub_self, coeff_zero_eq_constantCoeff_apply] at h
    linear_combination -h

end Perturbation

section Field

variable {K : Type*} [Field K]

/-- **Rescaling a substitution.** For `χ` without constant term, rescaling `f (χ)` by `M` is
substituting the normalized rescaling `M⁻¹ χ (M X)` into the rescaling `f (M X)`. -/
theorem rescale_subst_eq_subst_inv_smul_rescale {χ : K⟦X⟧} (hχ : constantCoeff χ = 0) (M : K)
    (f : K⟦X⟧) : rescale M (f.subst χ) = (rescale M f).subst (M⁻¹ • rescale M χ) := by
  set φ := M⁻¹ • rescale M χ
  have hMφ : rescale M χ = M • φ := by
    rcases eq_or_ne M 0 with rfl | hM
    · simp [hχ]
    · rw [smul_inv_smul₀ hM]
  rw [rescale_subst (.of_constantCoeff_zero' hχ), hMφ,
    subst_smul_eq_subst_rescale ((HasSubst.of_constantCoeff_zero' hχ).smul_rescale M⁻¹ M)]

/-- **Normalized rescaling of a composite.** For `ψ` without constant term, the normalized
rescaling `M⁻¹ (χ (ψ)) (M X)` of a composite is the composite of the normalized rescalings. -/
theorem inv_smul_rescale_subst {ψ : K⟦X⟧} (hψ : constantCoeff ψ = 0) (M : K) (χ : K⟦X⟧) :
    M⁻¹ • rescale M (χ.subst ψ) = (M⁻¹ • rescale M χ).subst (M⁻¹ • rescale M ψ) := by
  rw [rescale_subst_eq_subst_inv_smul_rescale hψ,
    subst_smul ((HasSubst.of_constantCoeff_zero' hψ).smul_rescale M⁻¹ M)]

end Field

end PowerSeries

open scoped PowerSeries PowerSeries.WithPiTopology in
/-- Substitution is jointly continuous for coefficientwise continuous families, provided the
inner series always has zero constant coefficient. No discrete coefficient topology is needed. -/
theorem Continuous.powerSeries_subst {A R S : Type*} [TopologicalSpace A]
    [CommRing R] [TopologicalSpace R] [CommRing S] [TopologicalSpace S]
    [IsTopologicalRing S] [Algebra R S] [ContinuousSMul R S]
    {f : A → R⟦X⟧} {g : A → S⟦X⟧} (hf : Continuous f) (hg : Continuous g)
    (hg₀ : ∀ a, PowerSeries.constantCoeff (g a) = 0) :
    Continuous fun a ↦ (f a).subst (g a) := by
  refine continuous_iff_continuousAt.mpr fun a ↦
    (PowerSeries.WithPiTopology.tendsto_iff_coeff_tendsto _ _ _ _).mpr fun n ↦ ?_
  simp_rw [PowerSeries.coeff_subst_eq_sum_range _ (hg₀ _)]
  exact (continuous_finsetSum _ fun k _ ↦
    ((PowerSeries.WithPiTopology.continuous_coeff R k).comp hf).smul
      ((PowerSeries.WithPiTopology.continuous_coeff S n).comp (hg.pow k))).continuousAt

section Field

open PowerSeries

/-- Over a field `K`, every `K`-algebra endomorphism of `K⟦X⟧` sends `X` to a series of zero
constant coefficient. -/
theorem AlgHom.constantCoeff_apply_X {K : Type*} [Field K] (σ : K⟦X⟧ →ₐ[K] K⟦X⟧) :
    constantCoeff (σ X) = 0 := by
  by_contra hc
  -- If the constant coefficient were `c ≠ 0`, the unit `X - c` would map to a nonunit.
  have hu : IsUnit (X - C (constantCoeff (σ X)) : K⟦X⟧) := by
    simpa [isUnit_iff_constantCoeff] using hc
  have hσ : σ (X - C (constantCoeff (σ X))) = σ X - C (constantCoeff (σ X)) := by
    rw [map_sub, ← algebraMap_eq, AlgHom.commutes]
  simpa [hσ, isUnit_iff_constantCoeff] using hu.map σ

/-- Over a field `K`, every `K`-algebra endomorphism `σ` of `K⟦X⟧` is the substitution
`f ↦ f (σ X)`. -/
theorem AlgHom.apply_eq_subst {K : Type*} [Field K] (σ : K⟦X⟧ →ₐ[K] K⟦X⟧) (f : K⟦X⟧) :
    σ f = f.subst (σ X) := by
  let hσ : HasSubst (σ X) := .of_constantCoeff_zero' σ.constantCoeff_apply_X
  rw [← coe_substAlgHom hσ, ← algHom_eq_substAlgHom hσ]

/-- A field `K` is integrally closed in `K⟦X⟧`: the power series algebraic over `K` are the
constants. A series `f` algebraic over `K` gives the algebraic series `f - C (constantCoeff f)`
of zero constant coefficient, which therefore vanishes. -/
instance PowerSeries.isIntegrallyClosedIn (K : Type*) [Field K] : IsIntegrallyClosedIn K K⟦X⟧ :=
  isIntegrallyClosedIn_iff.mpr ⟨(algebraMap K K⟦X⟧).injective, fun {f} hf ↦
    ⟨constantCoeff f, Eq.symm <| sub_eq_zero.mp <| not_not.mp fun hne ↦
      transcendental_of_constantCoeff_eq_zero (by simp) hne
        (hf.sub isIntegral_algebraMap).isAlgebraic⟩⟩

end Field

namespace TauCeti

open PowerSeries

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]

/-- The binomial series `(1 + X) ^ u - 1` has constant coefficient zero, so power series can be
substituted into it. -/
theorem hasSubst_binomialSeries_sub_one [BinomialRing R] (u : R) :
    HasSubst (binomialSeries S u - 1) :=
  HasSubst.of_constantCoeff_zero' (by simp)

end TauCeti
