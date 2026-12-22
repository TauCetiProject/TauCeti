/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.MvPolynomial.MonomialOrder
public import TauCeti.RingTheory.MvPolynomial.Homogeneous.Anisotropic
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.SetTheory.Cardinal.Order
import TauCeti.RingTheory.MvPolynomial.MonomialOrder

/-!
# Anisotropic forms over purely transcendental extensions

An anisotropic form over `R` stays anisotropic over the polynomial ring `R[T]` in any set of
variables, and over the purely transcendental extension `R(T)` (Elman--Karpenko--Merkurjev,
Lemma 7.15, for quadratic forms). The form may have any degree. The base `R` is an arbitrary
commutative semiring; it is a commutative ring for `R(T)`, the total ring of fractions of `R[T]`
(the rational function field when `R` is a domain), which may be any model of it. Finite bases are
included.

For a homogeneous form `f` of degree `n` and a vector `p` of polynomials of degree at most `d`
for a monomial order, the coefficient of `f(p)` at `n • d` is the value of `f` at the vector of
coefficients of `p` at `d`. Taking for `d` the largest degree of a coordinate of a nonzero zero `p`
gives a nonzero zero of `f` over the base.

## Main results

* `MvPolynomial.IsHomogeneous.coeff_aeval_nsmul`: for a homogeneous `f` of degree `n`, the
  coefficient of `f(p)` at `n • d` is `f` evaluated at the coefficients of `p` at `d`.
* `MvPolynomial.IsHomogeneous.anisotropic_map_algebraMap_mvPolynomial_iff`,
  `MvPolynomial.IsHomogeneous.anisotropic_map_algebraMap_polynomial_iff`: a form is anisotropic
  over `R[T]`, in any set of variables, or over `R[t]`, exactly when it is anisotropic over `R`.
* `MvPolynomial.IsHomogeneous.anisotropic_map_algebraMap_isFractionRing_mvPolynomial_iff`,
  `MvPolynomial.IsHomogeneous.anisotropic_map_algebraMap_isFractionRing_polynomial_iff`: the same
  over the total rings of fractions `R(T)` of `R[T]` and `R(t)` of `R[t]`, such as `RatFunc R` for
  a domain `R`.

## References

* R. Elman, N. Karpenko, A. Merkurjev, *The Algebraic and Geometric Theory of Quadratic Forms*,
  Lemma 7.15.
-/

public section

open scoped MonomialOrder Polynomial

namespace MvPolynomial

variable {σ τ R : Type*}

section CommSemiring

variable [CommSemiring R] {f : MvPolynomial σ R} {n : ℕ}

/-- **The leading coefficient of a form at a polynomial vector**: let `f` be homogeneous of degree
`n`, `m` a monomial order and `p` a vector of polynomials of degree at most `d`. Then the
coefficient of `f(p)` at `n • d` is the value of `f` at the vector of coefficients of `p` at `d`. -/
theorem IsHomogeneous.coeff_aeval_nsmul (hf : f.IsHomogeneous n) (m : MonomialOrder τ)
    {p : σ → MvPolynomial τ R} {d : τ →₀ ℕ} (hp : ∀ i, m.degree (p i) ≼[m] d) :
    (MvPolynomial.aeval p f).coeff (n • d) = eval (fun i ↦ (p i).coeff d) f := by
  rw [aeval_def, eval₂_eq, eval_eq, coeff_sum]
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  -- every exponent `a` of `f` has total degree `n`, so `n • d = ∑ i, a i • d`
  have hn : a.degree = n := by
    by_contra h
    exact mem_support_iff.mp ha (hf.coeff_eq_zero h)
  rw [Finsupp.degree_apply] at hn
  have hpow (i : σ) : m.degree (p i ^ a i) ≼[m] a i • d := by
    refine (m.degree_pow_le _).trans ?_
    rw [map_nsmul, map_nsmul]
    exact nsmul_le_nsmul_right (hp i) _
  rw [algebraMap_eq, coeff_C_mul, ← hn, Finset.sum_smul,
    m.coeff_prod_sum_of_degree_le _ _ _ fun i _ ↦ hpow i]
  simp_rw [m.coeff_pow_nsmul_of_degree_le (hp _)]

/-- **Anisotropy over polynomial rings**: a form in finitely many variables over a commutative
semiring `R` is anisotropic over the polynomial ring `R[T]`, in any set `τ` of variables, exactly
when it is anisotropic over `R` (Elman--Karpenko--Merkurjev, Lemma 7.15, for quadratic forms). -/
theorem IsHomogeneous.anisotropic_map_algebraMap_mvPolynomial_iff [Finite σ]
    (hf : f.IsHomogeneous n) :
    (map (algebraMap R (MvPolynomial τ R)) f).Anisotropic ↔ f.Anisotropic := by
  refine ⟨.of_map (C_injective τ R), fun h ↦ anisotropic_iff.mpr fun p hp ↦ ?_⟩
  -- A lexicographic monomial order on `τ`: it needs a linear order whose reverse is well founded.
  obtain ⟨_, _⟩ := exists_wellFoundedGT τ
  let m : MonomialOrder τ := .lex
  have := Fintype.ofFinite σ
  classical
  by_contra hne
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hne
  -- the largest degree `d` of a coordinate of `p`, attained at a nonzero coordinate `p i`
  obtain ⟨i, hi, hmax⟩ := Finset.exists_max_image {k | p k ≠ 0}
    (fun k ↦ m.toSyn (m.degree (p k))) ⟨j, by simpa using hj⟩
  have hd (k : σ) : m.degree (p k) ≼[m] m.degree (p i) := by
    by_cases hk : p k = 0
    · simp [hk, m.degree_zero]
    · exact hmax k (by simpa using hk)
  -- the coefficients of `p` at `d` form a zero of `f`, nonzero at `i`
  rw [eval_map, ← aeval_def] at hp
  have hc := h.eq_zero (by rw [← hf.coeff_aeval_nsmul m hd, hp, AddMonoidAlgebra.coeff_zero,
    FunLike.coe_zero, Pi.zero_apply])
  exact (by simpa using hi : p i ≠ 0)
    (m.coeff_degree_eq_zero_iff.mp (by simpa using congr_fun hc i))

/-- **Anisotropy over a polynomial ring in one variable**: a form in finitely many variables is
anisotropic over `R[t]` exactly when it is anisotropic over `R`. -/
theorem IsHomogeneous.anisotropic_map_algebraMap_polynomial_iff [Finite σ]
    (hf : f.IsHomogeneous n) : (map (algebraMap R R[X]) f).Anisotropic ↔ f.Anisotropic := by
  rw [(uniqueAlgEquiv R Unit).anisotropic_map_algebraMap_iff,
    hf.anisotropic_map_algebraMap_mvPolynomial_iff]

end CommSemiring

section CommRing

variable [CommRing R] {f : MvPolynomial σ R} {n : ℕ}

/-- **Anisotropic forms stay anisotropic over purely transcendental extensions**: a form in
finitely many variables over a commutative ring `R` is anisotropic over the total ring of fractions
`L = R(T)` of `R[T]` (the rational function field when `R` is a domain), in any set `τ` of
variables, exactly when it is anisotropic over `R` (Elman--Karpenko--Merkurjev, Lemma 7.15, for
quadratic forms). -/
theorem IsHomogeneous.anisotropic_map_algebraMap_isFractionRing_mvPolynomial_iff [Finite σ]
    (hf : f.IsHomogeneous n) (τ L : Type*) [CommRing L] [Algebra R L]
    [Algebra (MvPolynomial τ R) L] [IsScalarTower R (MvPolynomial τ R) L]
    [IsFractionRing (MvPolynomial τ R) L] :
    (map (algebraMap R L) f).Anisotropic ↔ f.Anisotropic := by
  rw [IsScalarTower.algebraMap_eq R (MvPolynomial τ R), ← map_map,
    (hf.map _).anisotropic_map_algebraMap_iff, hf.anisotropic_map_algebraMap_mvPolynomial_iff]

/-- **Anisotropic forms stay anisotropic over a rational function field in one variable**: a form
in finitely many variables is anisotropic over the total ring of fractions `L = R(t)` of `R[t]`,
such as `RatFunc R` for a domain `R`, exactly when it is anisotropic over `R`. -/
theorem IsHomogeneous.anisotropic_map_algebraMap_isFractionRing_polynomial_iff [Finite σ]
    (hf : f.IsHomogeneous n) (L : Type*) [CommRing L] [Algebra R L] [Algebra R[X] L]
    [IsScalarTower R R[X] L] [IsFractionRing R[X] L] :
    (map (algebraMap R L) f).Anisotropic ↔ f.Anisotropic := by
  rw [IsScalarTower.algebraMap_eq R R[X], ← map_map, (hf.map _).anisotropic_map_algebraMap_iff,
    hf.anisotropic_map_algebraMap_polynomial_iff]

end CommRing

end MvPolynomial
