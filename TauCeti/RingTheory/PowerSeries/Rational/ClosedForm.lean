/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.PowerSeries.Rational.ExceptionalCorrection
import TauCeti.Algebra.LinearRecurrence.ClosedForm
import TauCeti.Algebra.Polynomial.BigOperators
import TauCeti.Algebra.Polynomial.Degree.Operations
import TauCeti.Algebra.Polynomial.LinearFactor.Basic
import TauCeti.Algebra.Polynomial.Reverse
import TauCeti.LinearAlgebra.Eigenspace.Aeval
import TauCeti.RingTheory.PowerSeries.LinearRecurrence
import TauCeti.RingTheory.PowerSeries.Rational.LowestTerms
import TauCeti.RingTheory.PowerSeries.Trunc

/-!
# Closed forms of the coefficients of rational power series

Let `K` be a field, let `s` be a finite set of nonzero elements of `K`, and let
`Q = ∏ γ ∈ s, (1 - γ X) ^ m γ`. This file describes the coefficients `f(n)` of the fractions with
denominator `Q` by closed forms `∑ γ ∈ s, p γ (n) * γ ^ n` with polynomials `p γ`.

In characteristic zero the coefficients of the fractions of `P` by `Q` with `deg P < deg Q` are
exactly the sequences of this form with `deg (p γ) < m γ`. For every other numerator, there is still
exactly one closed form that holds for all large `n`. It gives the coefficients of the fraction of
`P % Q` by `Q`, so the indices `n` at which it fails are those at which the quotient `P / Q` has a
nonzero coefficient, that is, the elements of the exceptional set of `f`. The degrees of the `p γ`
show how far the fraction can be reduced: for `j ≤ m γ`, the factor `(1 - γ X) ^ j` can be cancelled
if and only if `deg (p γ) < m γ - j`. This criterion and the bound `deg (p γ) < m γ` hold over every
domain of characteristic zero. The existence of the closed form does not: `1 / (1 - X)³` has the
coefficients `(n + 1) (n + 2) / 2`, which no polynomial with integer coefficients gives.

For example, `X / (1 - X)²` has the coefficients `f(n) = n`, with `p 1 = X` of degree `1 = m 1 - 1`,
and is in lowest terms. The fraction `(1 - X) / (1 - X)²` has the coefficients `f(n) = 1`, with
`p 1 = 1` of degree `0`, and is not.

Characteristic zero is needed for the existence of the closed form and for its uniqueness: over a
field with two elements, `X² - X` vanishes at every natural number, and the coefficients of
`1 / (1 - X)³` have least period `4` while `n ↦ p(n)` has period `2` for every polynomial `p`.

## Main results

* `PowerSeries.exists_degree_lt_iff_exists_eq_sum_eval_mul_pow`: the closed form of the
  coefficients of the fractions with a numerator of degree less than that of `Q`.
* `PowerSeries.exists_eventually_eq_sum_eval_mul_pow_iff`: for every fraction with denominator `Q`,
  existence and uniqueness of the closed form that holds for all large `n`.
* `PowerSeries.eventually_eq_sum_eval_mul_pow_iff`,
  `PowerSeries.setOf_ne_sum_eval_mul_pow_eq_support_exceptionalCorrection`: the indices at which
  this closed form fails are the elements of the exceptional set.
* `PowerSeries.one_sub_C_mul_X_pow_dvd_iff_degree_lt`,
  `PowerSeries.isCoprime_iff_forall_degree_eq`: cancellation of a power of a factor, and lowest
  terms, in terms of the degrees of the `p γ`.

## References

* R. P. Stanley, *Enumerative Combinatorics, Volume 1*, 2nd ed., Theorem 4.1.1, pp. 535–536,
  Corollary 4.2.1, p. 539, and Proposition 4.2.2, pp. 539–540 of the author's version.
* The statements are adapted from AxiomMath/EnumerativeCombinatorics (Colin Defant, Apache 2.0),
  commit `21382f1a5df31de0b713e59fd2bd0f8318cd6bfa`, directory
  `EnumerativeCombinatorics/RationalSeries`: `tfae_mk_mul_eq_satisfiesRecurrence_expPolySum` in
  `ExpPolySum.lean`, `existsUnique_expPolySum_isGreatest_ne_max'_support_exceptionalCorrection` in
  `ExceptionalSet.lean`, and `tfae_isCoprime_not_exists_shorter_recurrence_degree_eq` in
  `MinimalRecurrence.lean`, whose proof also cancels a common factor by lowering one exponent.
-/

public section

open Filter
open scoped Polynomial

namespace PowerSeries

/-- The polynomials `∏ γ ∈ s, (X - γ) ^ m γ` and `Q = ∏ γ ∈ s, (1 - γ X) ^ m γ` are reflections of
each other. So the first one, evaluated at the shift of sequences, annihilates `f` if and only if
`∑ f(n) Xⁿ` is a proper fraction with denominator `Q`. -/
private theorem aeval_prod_X_sub_C_pow_eq_zero_iff {R : Type*} [CommRing R] [IsDomain R]
    {s : Finset R} {m : R → ℕ} {f : ℕ → R} {Q : R[X]} (hs : ∀ γ ∈ s, γ ≠ 0)
    (hQ : Q = ∏ γ ∈ s, (1 - Polynomial.C γ * Polynomial.X) ^ m γ) :
    Polynomial.aeval (LinearMap.funLeft R R Nat.succ)
        (∏ γ ∈ s, (Polynomial.X - Polynomial.C γ) ^ m γ) f = 0 ↔
      ∃ A : R[X], A.degree < Q.degree ∧ mk f * (Q : R⟦X⟧) = A := by
  have hdeg : Q.degree = (∑ γ ∈ s, m γ : ℕ) := by
    rw [hQ, Polynomial.degree_prod, Nat.cast_sum]
    refine Finset.sum_congr rfl fun γ hγ ↦ ?_
    have h := Polynomial.natDegree_one_sub_C_mul_X_pow (hs γ hγ) 1
    rw [pow_one] at h
    rw [Polynomial.degree_pow, Polynomial.degree_eq_natDegree
      (Polynomial.one_sub_C_mul_X_ne_zero γ), h, Nat.cast_one, nsmul_one]
  have hrefl : (∏ γ ∈ s, (Polynomial.X - Polynomial.C γ) ^ m γ).reflect (∑ γ ∈ s, m γ) = Q := by
    rw [Polynomial.reflect_prod _ _ _ fun γ _ ↦ by simp, hQ]
    simp only [Polynomial.reflect_X_sub_C_pow]
  have h := aeval_funLeft_succ_tail_eq_zero_iff_exists_degree_lt
    (Polynomial.natDegree_prod_X_sub_C_pow s (fun γ ↦ γ) m).le f 0
  simpa only [add_zero, hrefl, hdeg, mul_comm] using h

variable {K : Type*} [Field K] {s : Finset K} {m : K → ℕ} {f : ℕ → K} {P Q : K[X]} {p : K → K[X]}

/-- **Closed form of the coefficients of a proper fraction**: over a field of characteristic zero,
let `Q = ∏ γ ∈ s, (1 - γ X) ^ m γ` with nonzero `γ`. Then `∑ f(n) Xⁿ` is a fraction with denominator
`Q` and a numerator of smaller degree if and only if there are polynomials `p γ`, of degree less
than `m γ`, with `f(n) = ∑ γ ∈ s, p γ (n) * γ ^ n` for all `n`. -/
theorem exists_degree_lt_iff_exists_eq_sum_eval_mul_pow [CharZero K]
    (hs : ∀ γ ∈ s, γ ≠ 0) (hQ : Q = ∏ γ ∈ s, (1 - Polynomial.C γ * Polynomial.X) ^ m γ) :
    (∃ R : K[X], R.degree < Q.degree ∧ mk f * (Q : K⟦X⟧) = R) ↔
      ∃ p : K → K[X], (∀ γ ∈ s, (p γ).degree < m γ) ∧
        ∀ n, f n = ∑ γ ∈ s, (p γ).eval (n : K) * γ ^ n := by
  rw [← aeval_prod_X_sub_C_pow_eq_zero_iff hs hQ,
    TauCeti.aeval_funLeft_succ_prod_X_sub_C_pow_eq_zero_iff hs]

/-- Subtracting from `f` the coefficients of the quotient `P / Q` leaves the coefficients of the
proper fraction of `P % Q` by `Q`. -/
private theorem mk_sub_coeff_div_mul_coe (hf : mk f * (Q : K⟦X⟧) = P) :
    mk (fun n ↦ f n - (P / Q).coeff n) * (Q : K⟦X⟧) = (P % Q : K[X]) := by
  rw [← add_coe_exceptionalCorrection_mul_coe hf]
  congr 1
  ext n
  simp [sub_eq_add_neg]

/-- Let `∑ f(n) Xⁿ` be the fraction of `P` by a nonzero polynomial `Q`, and let `s` consist of
nonzero elements. The closed form `f(n) = ∑ γ ∈ s, p γ (n) * γ ^ n` holds for all large `n` if and
only if, for every `n`, the difference of its two sides is the coefficient of `X ^ n` in the
quotient `P / Q`. This holds in every characteristic, for every denominator `Q ≠ 0`, and without a
bound on the degrees of the `p γ`. -/
theorem eventually_eq_sum_eval_mul_pow_iff (hs : ∀ γ ∈ s, γ ≠ 0) (hQ : Q ≠ 0)
    (hf : mk f * (Q : K⟦X⟧) = P) :
    (∀ᶠ n in atTop, f n = ∑ γ ∈ s, (p γ).eval (n : K) * γ ^ n) ↔
      ∀ n, f n = (P / Q).coeff n + ∑ γ ∈ s, (p γ).eval (n : K) * γ ^ n := by
  have hL : ∀ᶠ n in atTop, (P / Q).coeff n = 0 := eventually_atTop.2
    ⟨(P / Q).natDegree + 1, fun n hn ↦ Polynomial.coeff_eq_zero_of_natDegree_lt hn⟩
  refine ⟨fun h ↦ ?_, fun h ↦ hL.mono fun n hn ↦ by rw [h n, hn, zero_add]⟩
  obtain ⟨N, hN⟩ := eventually_atTop.1 (h.and hL)
  let g (n : ℕ) : K := f n - (P / Q).coeff n
  let e (n : ℕ) : K := ∑ γ ∈ s, (p γ).eval (n : K) * γ ^ n
  let k (γ : K) : ℕ := (p γ).natDegree + 1
  let A : K[X] := ∏ γ ∈ s, (Polynomial.X - Polynomial.C γ) ^ k γ
  have hA : A.coeff 0 ≠ 0 := by
    rw [Polynomial.coeff_zero_prod]
    exact Finset.prod_ne_zero_iff.2 fun γ hγ ↦ by
      simp [Polynomial.coeff_zero_eq_eval_zero, hs γ hγ]
  -- Both `g` and `e` are annihilated by a polynomial in the shift, with nonzero constant term. So
  -- `g - e` is, and it vanishes from `N` on.
  have hg : Polynomial.aeval (LinearMap.funLeft K K Nat.succ) Q.reverse g = 0 := by
    rw [Polynomial.reverse]
    refine (aeval_funLeft_succ_reflect_tail_eq_zero_iff le_rfl (mk_sub_coeff_div_mul_coe hf) 0).2 ?_
    rw [add_zero, ← Polynomial.degree_eq_natDegree hQ]
    exact Polynomial.degree_mod_lt P hQ
  have he : Polynomial.aeval (LinearMap.funLeft K K Nat.succ) A e = 0 :=
    TauCeti.aeval_funLeft_succ_sum_eval_mul_pow_eq_zero
      (fun γ _ ↦ Polynomial.degree_le_natDegree.trans_lt (by exact_mod_cast Nat.lt_succ_self _))
      fun γ hγ ↦ Finset.dvd_prod_of_mem (fun γ ↦ (Polynomial.X - Polynomial.C γ) ^ k γ) hγ
  have h₀ : g - e = 0 := by
    refine TauCeti.eq_zero_of_aeval_funLeft_succ_eq_zero (p := Q.reverse * A) (n₀ := N)
      (fun x hx ↦ (smul_eq_zero.1 hx).resolve_left ?_) (fun n hn ↦ ?_) ?_
    · rw [Polynomial.mul_coeff_zero, Polynomial.coeff_zero_reverse]
      exact mul_ne_zero (Polynomial.leadingCoeff_ne_zero.2 hQ) hA
    · simp [g, e, (hN n hn).1, (hN n hn).2]
    · rw [map_sub, Module.End.aeval_apply_eq_zero_of_dvd (dvd_mul_right _ _) hg,
        Module.End.aeval_apply_eq_zero_of_dvd (dvd_mul_left _ _) he, sub_zero]
  exact fun n ↦ sub_eq_iff_eq_add'.1 (congrFun (sub_eq_zero.1 h₀) n)

/-- **The exceptional set and the closed form**: let `∑ f(n) Xⁿ` be the fraction of `P` by a nonzero
polynomial `Q`, and let `s` consist of nonzero elements. If the closed form
`f(n) = ∑ γ ∈ s, p γ (n) * γ ^ n` holds for all large `n`, then the indices at which it fails are
exactly the elements of the exceptional set. By
`Polynomial.isGreatest_support_exceptionalCorrection`, the last of them is `deg P - deg Q` if
`deg Q ≤ deg P`. -/
theorem setOf_ne_sum_eval_mul_pow_eq_support_exceptionalCorrection (hs : ∀ γ ∈ s, γ ≠ 0)
    (hQ : Q ≠ 0) (hf : mk f * (Q : K⟦X⟧) = P)
    (hp : ∀ᶠ n in atTop, f n = ∑ γ ∈ s, (p γ).eval (n : K) * γ ^ n) :
    {n | f n ≠ ∑ γ ∈ s, (p γ).eval (n : K) * γ ^ n} =
      (Polynomial.exceptionalCorrection P Q).support := by
  ext n
  simp [(eventually_eq_sum_eval_mul_pow_iff hs hQ hf).1 hp n]

section CharZero

variable [CharZero K]

/-- **The eventual closed form of the coefficients of a rational series**: over a field of
characteristic zero, let `∑ f(n) Xⁿ` be the fraction of `P` by `Q = ∏ γ ∈ s, (1 - γ X) ^ m γ`, with
nonzero `γ`. There are polynomials `p γ`, of degree less than `m γ`, such that
`f(n) = ∑ γ ∈ s, p γ (n) * γ ^ n` for all large `n`, and they are the only polynomials, of any
degree, for which this holds. -/
theorem exists_eventually_eq_sum_eval_mul_pow_iff (hs : ∀ γ ∈ s, γ ≠ 0)
    (hQ : Q = ∏ γ ∈ s, (1 - Polynomial.C γ * Polynomial.X) ^ m γ) (hf : mk f * (Q : K⟦X⟧) = P) :
    ∃ p : K → K[X], (∀ γ ∈ s, (p γ).degree < m γ) ∧ ∀ q : K → K[X],
      (∀ᶠ n in atTop, f n = ∑ γ ∈ s, (q γ).eval (n : K) * γ ^ n) ↔ ∀ γ ∈ s, q γ = p γ := by
  have hQ₀ : Q ≠ 0 := hQ ▸ Finset.prod_ne_zero_iff.2 fun γ _ ↦
    pow_ne_zero _ (Polynomial.one_sub_C_mul_X_ne_zero γ)
  obtain ⟨p, hdeg, hp⟩ := (exists_degree_lt_iff_exists_eq_sum_eval_mul_pow hs hQ).1
    ⟨P % Q, Polynomial.degree_mod_lt P hQ₀, mk_sub_coeff_div_mul_coe hf⟩
  have hp' := (eventually_eq_sum_eval_mul_pow_iff hs hQ₀ hf).2 fun n ↦ sub_eq_iff_eq_add'.1 (hp n)
  refine ⟨p, hdeg, fun q ↦ ?_⟩
  rw [← TauCeti.eventually_sum_eval_mul_pow_eq_iff hs]
  exact eventually_congr (hp'.mono fun n hn ↦ by rw [hn, eq_comm])

end CharZero

section Domain

variable {R : Type*} [CommRing R] [IsDomain R] [CharZero R] {s : Finset R} {m : R → ℕ} {f : ℕ → R}
  {P Q : R[X]} {p : R → R[X]}

/-- Over a domain of characteristic zero, if the coefficients of the fraction of `P` by
`Q = ∏ γ ∈ s, (1 - γ X) ^ m γ`, with nonzero `γ`, have the closed form `∑ γ ∈ s, p γ (n) * γ ^ n`
for all large `n`, then every `p γ` has degree less than `m γ`. -/
theorem degree_lt_of_eventually_eq_sum_eval_mul_pow (hs : ∀ γ ∈ s, γ ≠ 0)
    (hQ : Q = ∏ γ ∈ s, (1 - Polynomial.C γ * Polynomial.X) ^ m γ) (hf : mk f * (Q : R⟦X⟧) = P)
    (hp : ∀ᶠ n in atTop, f n = ∑ γ ∈ s, (p γ).eval (n : R) * γ ^ n) {γ : R} (hγ : γ ∈ s) :
    (p γ).degree < m γ := by
  -- Over the fraction field, the closed form of `f` is unique, and there is one with these degrees.
  let φ : R →+* FractionRing R := algebraMap R (FractionRing R)
  have hφ : Function.Injective φ := IsFractionRing.injective R (FractionRing R)
  let m' : FractionRing R → ℕ := Function.extend φ m 0
  let p' : FractionRing R → (FractionRing R)[X] := Function.extend φ (fun γ ↦ (p γ).map φ) 0
  have hm' (γ : R) : m' (φ γ) = m γ := hφ.extend_apply _ _ γ
  have hp' (γ : R) : p' (φ γ) = (p γ).map φ := hφ.extend_apply _ _ γ
  obtain ⟨q, hq, h⟩ := exists_eventually_eq_sum_eval_mul_pow_iff (s := s.map ⟨φ, hφ⟩) (m := m')
    (f := fun n ↦ φ (f n)) (P := P.map φ) (Q := Q.map φ)
    (by simpa [map_eq_zero_iff φ hφ] using hs)
    (by simp [hQ, Polynomial.map_prod, hm'])
    (by
      have := congrArg (PowerSeries.map φ) hf
      rwa [map_mul, ← Polynomial.polynomial_map_coe, ← Polynomial.polynomial_map_coe] at this)
  have hγ' : φ γ ∈ s.map ⟨φ, hφ⟩ := Finset.mem_map_of_mem ⟨φ, hφ⟩ hγ
  have hpq := (h p').1 (hp.mono fun n hn ↦ by simp [hn, hp']) _ hγ'
  rw [← Polynomial.degree_map_eq_of_injective hφ, ← hp', hpq, ← hm']
  exact hq _ hγ'

/-- Over a domain of characteristic zero, let the coefficients of the fraction of `P` by
`Q = ∏ γ ∈ s, (1 - γ X) ^ m γ`, with nonzero `γ`, have the closed form `∑ γ ∈ s, p γ (n) * γ ^ n`
for all large `n`, and let `γ ∈ s` and `j ≤ m γ`. The factor `(1 - γ X) ^ j` of `Q` divides `P`, so
that it can be cancelled, if and only if `p γ` has degree less than `m γ - j`. -/
theorem one_sub_C_mul_X_pow_dvd_iff_degree_lt (hs : ∀ γ ∈ s, γ ≠ 0)
    (hQ : Q = ∏ γ ∈ s, (1 - Polynomial.C γ * Polynomial.X) ^ m γ) (hf : mk f * (Q : R⟦X⟧) = P)
    (hp : ∀ᶠ n in atTop, f n = ∑ γ ∈ s, (p γ).eval (n : R) * γ ^ n) {γ : R} (hγ : γ ∈ s) {j : ℕ}
    (hj : j ≤ m γ) :
    (1 - Polynomial.C γ * Polynomial.X) ^ j ∣ P ↔ (p γ).degree < (m γ - j : ℕ) := by
  classical
  let D : R[X] := (1 - Polynomial.C γ * Polynomial.X) ^ j
  -- Cancelling `D` from `Q` lowers the exponent of `γ` by `j`.
  let m' (δ : R) : ℕ := m δ - if γ = δ then j else 0
  let Q' : R[X] := ∏ δ ∈ s, (1 - Polynomial.C δ * Polynomial.X) ^ m' δ
  have hQQ' : Q = D * Q' := by
    have hm' (δ : R) : m δ = (if γ = δ then j else 0) + m' δ := by grind
    simp only [hQ, hm', pow_add, Finset.prod_mul_distrib, pow_ite, pow_zero, Finset.prod_ite_eq,
      hγ, ite_true, D, Q']
  have hm' : m' γ = m γ - j := by simp [m']
  have hD : D ≠ 0 := pow_ne_zero j (Polynomial.one_sub_C_mul_X_ne_zero γ)
  rw [← hm']
  constructor
  · rintro ⟨P', rfl⟩
    rw [hQQ', mul_coe_mul_eq_coe_mul_iff hD] at hf
    exact degree_lt_of_eventually_eq_sum_eval_mul_pow hs rfl hf hp hγ
  · intro h
    have hdeg : ∀ δ ∈ s, (p δ).degree < m' δ := fun δ hδ ↦ by
      obtain rfl | hne := eq_or_ne δ γ
      · exact h
      · rw [show m' δ = m δ by simp [m', hne.symm]]
        exact degree_lt_of_eventually_eq_sum_eval_mul_pow hs hQ hf hp hδ
    -- The series of the closed form is a fraction with denominator `Q'`, and it differs from
    -- `∑ f(n) Xⁿ` by a polynomial `L`.
    let e (n : ℕ) : R := ∑ δ ∈ s, (p δ).eval (n : R) * δ ^ n
    obtain ⟨A, -, hA⟩ := (aeval_prod_X_sub_C_pow_eq_zero_iff (f := e) hs rfl).1 <|
      TauCeti.aeval_funLeft_succ_sum_eval_mul_pow_eq_zero hdeg fun δ hδ ↦
        Finset.dvd_prod_of_mem (fun δ ↦ (Polynomial.X - Polynomial.C δ) ^ m' δ) hδ
    obtain ⟨N, hN⟩ := eventually_atTop.1 hp
    obtain ⟨L, hL⟩ := (exists_coe_eq_iff (φ := mk f - mk e)).2
      ⟨N, fun n hn ↦ by rw [map_sub, coeff_mk, coeff_mk, hN n hn, sub_self]⟩
    refine ⟨L * Q' + A, Polynomial.coe_injective R ?_⟩
    rw [← hf, hQQ', mul_coe_mul_eq_coe_mul_iff hD, Polynomial.coe_add, Polynomial.coe_mul, hL, ← hA]
    ring

end Domain

/-- **Minimality criterion by degrees**: over a field of characteristic zero, let `∑ f(n) Xⁿ` be the
fraction of `P` by `Q = ∏ γ ∈ s, (1 - γ X) ^ m γ`, with nonzero `γ` and positive `m γ`, and let
`f(n) = ∑ γ ∈ s, p γ (n) * γ ^ n` for all large `n`. Then the fraction is in lowest terms if and
only if every `p γ` has the largest possible degree, `m γ - 1`. -/
theorem isCoprime_iff_forall_degree_eq [CharZero K] (hs : ∀ γ ∈ s, γ ≠ 0) (hm : ∀ γ ∈ s, m γ ≠ 0)
    (hQ : Q = ∏ γ ∈ s, (1 - Polynomial.C γ * Polynomial.X) ^ m γ) (hf : mk f * (Q : K⟦X⟧) = P)
    (hp : ∀ᶠ n in atTop, f n = ∑ γ ∈ s, (p γ).eval (n : K) * γ ^ n) :
    IsCoprime P Q ↔ ∀ γ ∈ s, (p γ).degree = (m γ - 1 : ℕ) := by
  rw [hQ, IsCoprime.prod_right_iff]
  refine forall₂_congr fun γ hγ ↦ ?_
  have hirr : Irreducible (1 - Polynomial.C γ * Polynomial.X) :=
    Polynomial.irreducible_of_degree_eq_one <|
      (Polynomial.degree_eq_iff_natDegree_eq_of_pos one_pos).2 <| by
        simpa using Polynomial.natDegree_one_sub_C_mul_X_pow (hs γ hγ) 1
  rw [IsCoprime.pow_right_iff (Nat.pos_of_ne_zero (hm γ hγ)), isCoprime_comm,
    hirr.coprime_iff_not_dvd, ← pow_one (1 - Polynomial.C γ * Polynomial.X),
    one_sub_C_mul_X_pow_dvd_iff_degree_lt hs hQ hf hp hγ (Nat.pos_of_ne_zero (hm γ hγ)), not_lt]
  have h : (p γ).degree ≤ (m γ - 1 : ℕ) := by
    rw [← Polynomial.mem_degreeLE, ← Polynomial.degreeLT_succ_eq_degreeLE, Polynomial.mem_degreeLT,
      Nat.sub_add_cancel (Nat.pos_of_ne_zero (hm γ hγ))]
    exact degree_lt_of_eventually_eq_sum_eval_mul_pow hs hQ hf hp hγ
  exact ⟨h.antisymm, Eq.ge⟩

end PowerSeries
