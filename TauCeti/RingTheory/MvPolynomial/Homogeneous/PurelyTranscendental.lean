/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.RatFunc.Basic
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
commutative semiring; it is a commutative ring for `R(T)`, the total ring of fractions of `R[T]`,
and a domain for the field `RatFunc R` of rational functions in one variable. Finite bases are
included.

For a homogeneous form `f` of degree `n` and a vector `p` of polynomials of degree at most `d`
for a monomial order, the coefficient of `f(p)` at `n • d` is the value of `f` at the vector of
coefficients of `p` at `d`. Taking for `d` the largest degree of a coordinate of a nonzero zero `p`
gives a nonzero zero of `f` over the base.

## Main results

* `MvPolynomial.IsHomogeneous.coeff_eval_map_algebraMap_nsmul`: for a homogeneous `f` of degree
  `n`, the coefficient of `f(p)` at `n • d` is `f` evaluated at the coefficients of `p` at `d`.
* `MvPolynomial.IsHomogeneous.anisotropic_map_algebraMap_mvPolynomial_iff`,
  `MvPolynomial.IsHomogeneous.anisotropic_map_algebraMap_polynomial_iff`: a form is anisotropic
  over `R[T]`, in any set of variables, or over `R[t]`, exactly when it is anisotropic over `R`.
* `MvPolynomial.IsHomogeneous.anisotropic_map_algebraMap_fractionRing_mvPolynomial_iff`,
  `MvPolynomial.IsHomogeneous.anisotropic_map_algebraMap_ratFunc_iff`: the same over the rational
  function fields `R(T)` and `R(t)`.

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
theorem IsHomogeneous.coeff_eval_map_algebraMap_nsmul (hf : f.IsHomogeneous n)
    (m : MonomialOrder τ) {p : σ → MvPolynomial τ R} {d : τ →₀ ℕ}
    (hp : ∀ i, m.degree (p i) ≼[m] d) :
    (eval p (map (algebraMap R (MvPolynomial τ R)) f)).coeff (n • d) =
      eval (fun i ↦ (p i).coeff d) f := by
  rw [eval_map, eval₂_eq, eval_eq, coeff_sum]
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  -- every exponent `a` of `f` has total degree `n`, so `n • d = ∑ i, a i • d`
  have hn : ∑ i ∈ a.support, a i = n := by
    by_contra h
    exact mem_support_iff.mp ha (hf.coeff_eq_zero h)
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
  let : LinearOrder τ := @OrderDual.instLinearOrder τ (IsWellOrder.linearOrder WellOrderingRel)
  have : WellFoundedGT τ := ⟨(WellOrderingRel.isWellOrder (α := τ)).wf.apply⟩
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
  have hc := h.eq_zero (by rw [← hf.coeff_eval_map_algebraMap_nsmul m hd, hp]; rfl)
  exact (by simpa using hi : p i ≠ 0) (m.leadingCoeff_eq_zero_iff.mp (congr_fun hc i))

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
finitely many variables over a commutative ring `R` is anisotropic over the rational function
field `R(T)`, the total ring of fractions of `R[T]`, in any set `τ` of variables, exactly when it
is anisotropic over `R` (Elman--Karpenko--Merkurjev, Lemma 7.15, for quadratic forms). -/
theorem IsHomogeneous.anisotropic_map_algebraMap_fractionRing_mvPolynomial_iff [Finite σ]
    (hf : f.IsHomogeneous n) :
    (map (algebraMap R (FractionRing (MvPolynomial τ R))) f).Anisotropic ↔ f.Anisotropic := by
  rw [IsScalarTower.algebraMap_eq R (MvPolynomial τ R), ← map_map,
    (hf.map _).anisotropic_map_algebraMap_iff, hf.anisotropic_map_algebraMap_mvPolynomial_iff]

/-- **Anisotropic forms stay anisotropic over a rational function field**: a form in finitely
many variables over a domain `R` is anisotropic over `R(t)` exactly when it is anisotropic
over `R`. -/
theorem IsHomogeneous.anisotropic_map_algebraMap_ratFunc_iff [IsDomain R] [Finite σ]
    (hf : f.IsHomogeneous n) :
    (map (algebraMap R (RatFunc R)) f).Anisotropic ↔ f.Anisotropic := by
  rw [IsScalarTower.algebraMap_eq R R[X], ← map_map, (hf.map _).anisotropic_map_algebraMap_iff,
    hf.anisotropic_map_algebraMap_polynomial_iff]

end CommRing

end MvPolynomial
