/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Algebra.MvPolynomial.Coeff
import TauCeti.RingTheory.MvPolynomial.Homogeneous.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.CharZero.Infinite

/-!
# Powers of linear forms span the homogeneous polynomials

Over a field `K` of characteristic zero, the `n`-th powers of linear forms span the space of
homogeneous polynomials of degree `n` in finitely many variables. This file proves the sharper
statement in which the linear forms are restricted to a polynomially dense set of coefficient
vectors: if `S ⊆ K^σ` is such that only the zero polynomial vanishes at every point of `S`, then
the powers `(∑ i, x i • X i) ^ n` for `x ∈ S` already span the degree-`n` homogeneous polynomials.
More precisely, for an arbitrary set `S`, the power `(∑ i, c i • X i) ^ n` lies in the span of
the powers with coefficient vectors in `S` if and only if every homogeneous polynomial of degree
`n` that vanishes on `S` vanishes at `c`. Consequently the polynomials `r (∑ i, w i • X i)` with
`w ∈ S` and `r` a univariate polynomial of degree at most `m` span the polynomials of total
degree at most `m` if and only if no nonzero homogeneous polynomial of degree `m` vanishes on `S`.

The argument is by duality. A linear functional `φ` on the polynomial ring defines a homogeneous
polynomial `Q` of degree `n` in the coordinates `x`, with `Q (x) = φ ((∑ i, x i • X i) ^ n)` for
every point `x`; by the multinomial theorem the coefficient of `Q` at an exponent `d` of total
degree `n` is the multinomial coefficient of `d` times `φ (X ^ d)`. If `φ` vanishes on the powers
with coefficient vectors in `S`, then `Q` vanishes on `S`. When `S` is polynomially dense, `Q` is
zero, and since multinomial coefficients do not vanish in characteristic zero, `φ` kills every
monomial of degree `n`, hence the whole homogeneous component. Conversely, dividing the
coefficients of a polynomial `q` by the multinomial coefficients gives a functional whose value
at `(∑ i, x i • X i) ^ n` is the value at `x` of the degree-`n` component of `q`.

This is the classical polarization argument, used for instance to show that the restrictions of
the trace polynomials of the representations of a semisimple Lie algebra span the invariant
polynomials on a Cartan subalgebra, where `S` is the set of dominant integral weights.

## Main results

* `TauCeti.MvPolynomial.exists_isHomogeneous_eval_eq`,
  `MvPolynomial.exists_dual_sum_smul_X_pow_eq`: the duality between linear functionals and
  homogeneous polynomials.
* `TauCeti.MvPolynomial.span_sum_smul_X_pow_eq_homogeneousSubmodule`: the `n`-th powers of the
  linear forms with coefficient vectors in a polynomially dense set span the homogeneous
  polynomials of degree `n`.
* `TauCeti.MvPolynomial.sum_smul_X_pow_mem_span_iff`: the `n`-th power of the linear form with
  coefficient vector `c` lies in the span of those with coefficient vectors in `S` if and only if
  every homogeneous polynomial of degree `n` that vanishes on `S` vanishes at `c`.
* `TauCeti.MvPolynomial.forall_totalDegree_le_mem_span_aeval_iff`: the polynomials
  `r (∑ i, w i • X i)` with `w ∈ S` and `r` of degree at most `m` span the polynomials of total
  degree at most `m` if and only if no nonzero homogeneous polynomial of degree `m` vanishes on
  `S`.

## References

* J. E. Humphreys, *Introduction to Lie Algebras and Representation Theory*, GTM 9, §23.1.
* A. Pinkus, *Ridge Functions*, Cambridge Tracts in Mathematics 205, Cambridge University Press,
  2015, Proposition 5.1, Corollary 5.2 and Proposition 5.19.
-/

public section

open scoped Polynomial

namespace TauCeti.MvPolynomial

open _root_.MvPolynomial

variable {σ : Type*} [Fintype σ]

/-- An exponent vector in `Finset.univ.finsuppAntidiag n` has degree `n`. -/
private theorem degree_eq_of_mem_finsuppAntidiag [DecidableEq σ] {n : ℕ} {d : σ →₀ ℕ}
    (hd : d ∈ (Finset.univ : Finset σ).finsuppAntidiag n) : d.degree = n := by
  simpa [Finsupp.degree_eq_sum] using (Finset.mem_finsuppAntidiag.mp hd).1

/-- On the homogeneous polynomials of degree `n`, a linear functional is determined by its values
on the monomials of degree `n`. -/
private theorem dual_apply_eq_sum_coeff_mul [DecidableEq σ] {R : Type*} [CommSemiring R]
    (φ : Module.Dual R (MvPolynomial σ R)) {n : ℕ} {p : MvPolynomial σ R} (hp : p.IsHomogeneous n) :
    φ p = ∑ d ∈ (Finset.univ : Finset σ).finsuppAntidiag n, p.coeff d * φ (monomial d 1) := by
  conv_lhs => rw [← aeval_X_left_apply p, hp.aeval_eq_sum_finsuppAntidiag, map_sum]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  simp [monomial_eq, Finsupp.prod_fintype, C_mul']

/-- **Linear functionals on powers of linear forms are polynomial.** For every linear functional
`φ` on the polynomials, `x ↦ φ ((∑ i, x i • X i) ^ n)` is the evaluation of a homogeneous
polynomial of degree `n`, whose coefficient at an exponent `d` of degree `n` is the multinomial
coefficient of `d` times `φ (X ^ d)`. -/
theorem exists_isHomogeneous_eval_eq {R : Type*} [CommSemiring R]
    (φ : Module.Dual R (MvPolynomial σ R)) (n : ℕ) :
    ∃ Q : MvPolynomial σ R, Q.IsHomogeneous n ∧
      (∀ x : σ → R, eval x Q = φ ((∑ i, x i • X i : MvPolynomial σ R) ^ n)) ∧
      ∀ d : σ →₀ ℕ, d.degree = n → Q.coeff d = d.multinomial * φ (monomial d 1) := by
  classical
  set D := (Finset.univ : Finset σ).finsuppAntidiag n
  refine ⟨∑ d ∈ D, monomial d ((d.multinomial : R) * φ (monomial d 1)),
    IsHomogeneous.sum _ _ _ fun d hd ↦ isHomogeneous_monomial _ ?_, fun x ↦ ?_, fun d hd ↦ ?_⟩
  · exact degree_eq_of_mem_finsuppAntidiag hd
  · rw [dual_apply_eq_sum_coeff_mul φ
      ((mem_homogeneousSubmodule n _).mp (sum_smul_X_pow_mem_homogeneousSubmodule x n)), map_sum]
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    simp only [eval_monomial, coeff_linearCombination_X_pow_of_fintype,
      (Finset.mem_finsuppAntidiag'.mp hd).1, ↓reduceIte]
    ring
  · have hdD : d ∈ D := Finset.mem_finsuppAntidiag.mpr
      ⟨by rwa [← Finsupp.degree_eq_sum], Finset.subset_univ _⟩
    simp only [coeff_sum, coeff_monomial, Finset.sum_ite_eq', hdD, ↓reduceIte]

/-- If `p` is not in the span of the powers `(∑ i, x i • X i) ^ n` with `x ∈ S`, some linear
functional vanishes on these powers but not at `p`. -/
private theorem exists_dual_ne_zero_of_notMem_span {K : Type*} [Field K] {S : Set (σ → K)}
    {n : ℕ} {p : MvPolynomial σ K}
    (hp : p ∉ Submodule.span K ((fun x ↦ (∑ i, x i • X i : MvPolynomial σ K) ^ n) '' S)) :
    ∃ φ : Module.Dual K (MvPolynomial σ K), φ p ≠ 0 ∧
      ∀ x ∈ S, φ ((∑ i, x i • X i : MvPolynomial σ K) ^ n) = 0 := by
  obtain ⟨φ, hφp, hφS⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hp inferInstance
  exact ⟨φ, hφp, fun x hx ↦ (Submodule.mem_bot K).mp
    (hφS ▸ Submodule.mem_map_of_mem (Submodule.subset_span ⟨x, hx, rfl⟩))⟩

variable {K : Type*} [Field K] [CharZero K]

omit [Fintype σ] in
/-- In characteristic zero, multinomial coefficients do not vanish. -/
private theorem multinomial_ne_zero (d : σ →₀ ℕ) : (d.multinomial : K) ≠ 0 :=
  Nat.cast_ne_zero.mpr (Finsupp.multinomial_eq d ▸ Nat.multinomial_pos _ _).ne'

/-- **Polarization.** Over a field of characteristic zero, let `S` be a polynomially dense set of
points of `K^σ`, in the sense that only the zero polynomial vanishes at every point of `S`. Then the
`n`-th powers of the linear forms `∑ i, x i • X i` with `x ∈ S` span the homogeneous polynomials of
degree `n`. -/
theorem span_sum_smul_X_pow_eq_homogeneousSubmodule (S : Set (σ → K))
    (hS : ∀ q : MvPolynomial σ K, (∀ x ∈ S, eval x q = 0) → q = 0) (n : ℕ) :
    Submodule.span K ((fun x ↦ (∑ i, x i • X i : MvPolynomial σ K) ^ n) '' S) =
      homogeneousSubmodule σ K n := by
  classical
  refine le_antisymm (Submodule.span_le.mpr ?_) fun u hu ↦ ?_
  · rintro _ ⟨x, -, rfl⟩
    exact sum_smul_X_pow_mem_homogeneousSubmodule x n
  by_contra hu'
  obtain ⟨φ, hφu, hφS⟩ := exists_dual_ne_zero_of_notMem_span hu'
  obtain ⟨Q, -, hQ, hcoeff⟩ := exists_isHomogeneous_eval_eq φ n
  have hQ0 : Q = 0 := hS Q fun x hx ↦ by rw [hQ, hφS x hx]
  -- `Q = 0`, so `φ` kills every monomial of degree `n`
  refine hφu <| (dual_apply_eq_sum_coeff_mul φ ((mem_homogeneousSubmodule n u).mp hu)).trans <|
    Finset.sum_eq_zero fun d hd ↦ ?_
  have hφd : φ (monomial d 1) = 0 := by
    simpa [hQ0, multinomial_ne_zero d] using (hcoeff d (degree_eq_of_mem_finsuppAntidiag hd)).symm
  rw [hφd, mul_zero]

/-- **Pairing with a homogeneous component.** For every polynomial `q` and every `n`, some linear
functional takes the value `eval x (homogeneousComponent n q)` at `(∑ i, x i • X i) ^ n` and
vanishes at every power `(∑ i, x i • X i) ^ j` with `j ≠ n`. -/
theorem _root_.MvPolynomial.exists_dual_sum_smul_X_pow_eq (q : MvPolynomial σ K) (n : ℕ) :
    ∃ Λ : Module.Dual K (MvPolynomial σ K), ∀ (x : σ → K) (j : ℕ),
      Λ ((∑ i, x i • X i : MvPolynomial σ K) ^ j) =
        if j = n then eval x (homogeneousComponent n q) else 0 := by
  classical
  set D := (Finset.univ : Finset σ).finsuppAntidiag n
  refine ⟨∑ d ∈ D, (q.coeff d / d.multinomial) • lcoeff K d, fun x j ↦ ?_⟩
  simp only [LinearMap.coe_sum, Finset.sum_apply, LinearMap.smul_apply, lcoeff_apply,
    smul_eq_mul, coeff_linearCombination_X_pow_of_fintype]
  split_ifs with hj
  · subst hj
    rw [← aeval_eq_eval, (homogeneousComponent_isHomogeneous j q).aeval_eq_sum_finsuppAntidiag]
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    have hmult := multinomial_ne_zero (K := K) d
    simp only [(Finset.mem_finsuppAntidiag'.mp hd).1, degree_eq_of_mem_finsuppAntidiag hd,
      ↓reduceIte, coeff_homogeneousComponent, Finsupp.prod_fintype _ _ fun i ↦ pow_zero (x i),
      Algebra.algebraMap_self, RingHom.id_apply]
    field_simp
  · refine Finset.sum_eq_zero fun d hd ↦ ?_
    simp [(Finset.mem_finsuppAntidiag'.mp hd).1, Ne.symm hj]

/-- **Powers of linear forms in a span.** Over a field of characteristic zero,
`(∑ i, c i • X i) ^ n` lies in the span of the powers `(∑ i, x i • X i) ^ n` with `x ∈ S` if and
only if every homogeneous polynomial of degree `n` that vanishes on `S` vanishes at `c`. -/
theorem sum_smul_X_pow_mem_span_iff (S : Set (σ → K)) (n : ℕ) (c : σ → K) :
    (∑ i, c i • X i : MvPolynomial σ K) ^ n ∈
        Submodule.span K ((fun x ↦ (∑ i, x i • X i : MvPolynomial σ K) ^ n) '' S) ↔
      ∀ q : MvPolynomial σ K, q.IsHomogeneous n → (∀ x ∈ S, eval x q = 0) → eval c q = 0 := by
  constructor
  · intro hc q hq hS
    obtain ⟨Λ, hΛ⟩ := q.exists_dual_sum_smul_X_pow_eq n
    have hle : Submodule.span K ((fun x ↦ (∑ i, x i • X i : MvPolynomial σ K) ^ n) '' S) ≤
        LinearMap.ker Λ := Submodule.span_le.mpr <| by
      rintro _ ⟨x, hx, rfl⟩
      simp [hΛ, homogeneousComponent_eq_self hq, hS x hx]
    simpa [hΛ, homogeneousComponent_eq_self hq] using hle hc
  · intro h
    by_contra hc
    obtain ⟨φ, hφc, hφS⟩ := exists_dual_ne_zero_of_notMem_span hc
    obtain ⟨Q, hQ, hQx, -⟩ := exists_isHomogeneous_eval_eq φ n
    exact hφc <| hQx c ▸ h Q hQ fun x hx ↦ (hQx x).trans (hφS x hx)

/-- **Ridge polynomials** in coordinates (Pinkus, *Ridge Functions*, Proposition 5.19): over a
field of characteristic zero and for at least one variable, the polynomials `r (∑ i, w i • X i)`
with `w ∈ S` and `r` of degree at most `m` span the polynomials of total degree at most `m` if and
only if no nonzero homogeneous polynomial of degree `m` vanishes on `S`. -/
theorem forall_totalDegree_le_mem_span_aeval_iff [Nonempty σ] (S : Set (σ → K)) (m : ℕ) :
    (∀ p : MvPolynomial σ K, p.totalDegree ≤ m → p ∈ Submodule.span K
        {g | ∃ w ∈ S, ∃ r : K[X], r.natDegree ≤ m ∧
          g = Polynomial.aeval (∑ i, w i • X i : MvPolynomial σ K) r}) ↔
      ∀ q : MvPolynomial σ K, q.IsHomogeneous m → (∀ w ∈ S, eval w q = 0) → q = 0 := by
  constructor
  · intro hT q hq hS
    -- the functional pairing with `q` kills every ridge polynomial with direction in `S`, so it
    -- kills every `m`-th power of a linear form
    obtain ⟨Λ, hΛ⟩ := q.exists_dual_sum_smul_X_pow_eq m
    have hle : Submodule.span K {g | ∃ w ∈ S, ∃ r : K[X], r.natDegree ≤ m ∧
        g = Polynomial.aeval (∑ i, w i • X i : MvPolynomial σ K) r} ≤ LinearMap.ker Λ := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨w, hw, r, -, rfl⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker, Polynomial.aeval_eq_sum_range, map_sum]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [map_smul, hΛ, homogeneousComponent_eq_self hq, hS w hw, ite_self, smul_zero]
    refine MvPolynomial.funext fun c ↦ ?_
    have hc := hle (hT _ ((mem_homogeneousSubmodule m _).mp
      (sum_smul_X_pow_mem_homogeneousSubmodule c m)).totalDegree_le)
    simpa [hΛ, homogeneousComponent_eq_self hq] using hc
  · intro hS p hp
    obtain ⟨i₀⟩ := ‹Nonempty σ›
    rw [← sum_homogeneousComponent_of_totalDegree_le hp]
    refine Submodule.sum_mem _ fun j hj ↦ ?_
    have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    -- no nonzero homogeneous polynomial of degree `j ≤ m` vanishes on `S`
    have hSj (q : MvPolynomial σ K) (hq : q.IsHomogeneous j) (hq0 : ∀ w ∈ S, eval w q = 0) :
        q = 0 := by
      have hmul := hS (q * X i₀ ^ (m - j)) (by
        simpa [Nat.add_sub_cancel' hjm] using hq.mul (isHomogeneous_X_pow i₀ (m - j)))
        fun w hw ↦ by simp [hq0 w hw]
      exact (mul_eq_zero.mp hmul).resolve_right (pow_ne_zero _ (X_ne_zero i₀))
    have hmem : homogeneousComponent j p ∈ Submodule.span K
        ((fun x : σ → K ↦ (∑ i, x i • X i : MvPolynomial σ K) ^ j) '' Set.univ) := by
      rw [span_sum_smul_X_pow_eq_homogeneousSubmodule Set.univ
        (fun q hq ↦ MvPolynomial.funext fun x ↦ by simpa using hq x trivial)]
      exact homogeneousComponent_mem j p
    refine Submodule.span_le.mpr ?_ hmem
    rintro _ ⟨c, -, rfl⟩
    refine Submodule.span_le.mpr ?_ ((sum_smul_X_pow_mem_span_iff S j c).mpr
      fun q hq hq0 ↦ by rw [hSj q hq hq0, map_zero])
    rintro _ ⟨w, hw, rfl⟩
    exact Submodule.subset_span ⟨w, hw, Polynomial.X ^ j, by simpa using hjm, by simp⟩

end TauCeti.MvPolynomial
