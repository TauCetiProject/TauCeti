/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Algebra.MvPolynomial.Coeff
import TauCeti.RingTheory.MvPolynomial.Homogeneous.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Powers of linear forms span the homogeneous polynomials

Over a field `K` of characteristic zero, the `n`-th powers of linear forms span the space of
homogeneous polynomials of degree `n` in finitely many variables. This file proves the sharper
statement in which the linear forms are restricted to a polynomially dense set of coefficient
vectors: if `S ⊆ K^σ` is such that only the zero polynomial vanishes at every point of `S`, then
the powers `(∑ i, x i • X i) ^ n` for `x ∈ S` already span the degree-`n` homogeneous polynomials.

The argument is by duality. A linear functional `φ` on the polynomial ring that vanishes on all
these powers defines a polynomial `Q` in the coordinates `x`, with
`Q (x) = φ ((∑ i, x i • X i) ^ n)` for every point `x`; by the multinomial theorem the
coefficient of `Q` at an exponent `d` of total degree `n` is the multinomial coefficient of `d`
times `φ (X ^ d)`. Since `Q` vanishes on `S`, it is zero, and since multinomial coefficients do not
vanish in characteristic zero, `φ` kills every monomial of degree `n`, hence the whole homogeneous
component.

This is the classical polarization argument, used for instance to show that the restrictions of
the trace polynomials of the representations of a semisimple Lie algebra span the invariant
polynomials on a Cartan subalgebra, where `S` is the set of dominant integral weights.

## Main results

* `TauCeti.MvPolynomial.span_sum_smul_X_pow_eq_homogeneousSubmodule`: the `n`-th powers of the
  linear forms with coefficient vectors in a polynomially dense set span the homogeneous
  polynomials of degree `n`.
* `TauCeti.MvPolynomial.sum_smul_X_pow_mem_span_iff`: the `n`-th power of the linear form with
  coefficient vector `c` lies in the span of those with coefficient vectors in `S` if and only if
  every homogeneous polynomial of degree `n` that vanishes on `S` vanishes at `c`.
* `TauCeti.MvPolynomial.exists_isHomogeneous_eval_eq`,
  `MvPolynomial.exists_dual_sum_smul_X_pow_eq`: the duality between linear functionals and
  homogeneous polynomials behind both.

## References

* J. E. Humphreys, *Introduction to Lie Algebras and Representation Theory*, GTM 9, §23.1.
* A. Pinkus, *Ridge Functions*, Cambridge Tracts in Mathematics 205, Cambridge University Press,
  2015, Proposition 5.1 and Corollary 5.2.
-/

public section

namespace TauCeti.MvPolynomial

open _root_.MvPolynomial

variable {σ : Type*} [Fintype σ]

variable {K : Type*} [Field K] [CharZero K]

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
  obtain ⟨φ, hφu, hφS⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hu' inferInstance
  set D := (Finset.univ : Finset σ).finsuppAntidiag n
  -- on homogeneous polynomials of degree `n`, `φ` is determined by its values on monomials
  have hφ {p : MvPolynomial σ K} (hp : p ∈ homogeneousSubmodule σ K n) :
      φ p = ∑ d ∈ D, p.coeff d * φ (monomial d 1) := by
    conv_lhs => rw [← aeval_X_left_apply p,
      ((mem_homogeneousSubmodule n p).mp hp).aeval_eq_sum_finsuppAntidiag, map_sum]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    simp [monomial_eq, Finsupp.prod_fintype, C_mul']
  -- the polynomial in the coordinates whose value at `x` is `φ ((∑ i, x i • X i) ^ n)`
  set Q : MvPolynomial σ K := ∑ d ∈ D, monomial d ((d.multinomial : K) * φ (monomial d 1))
  have hQ (x : σ → K) : eval x Q = φ ((∑ i, x i • X i : MvPolynomial σ K) ^ n) := by
    rw [hφ (sum_smul_X_pow_mem_homogeneousSubmodule x n), map_sum]
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    have hdeg : d.sum (fun _ m ↦ m) = n := by
      simpa [Finsupp.sum_fintype] using (Finset.mem_finsuppAntidiag.mp hd).1
    simp only [eval_monomial, coeff_linearCombination_X_pow_of_fintype, hdeg, ↓reduceIte]
    ring
  have hQ0 : Q = 0 := hS Q fun x hx ↦ by
    rw [hQ]
    exact (Submodule.mem_bot K).mp
      (hφS ▸ Submodule.mem_map_of_mem (Submodule.subset_span ⟨x, hx, rfl⟩))
  have hmono (d) (hd : d ∈ D) : φ (monomial d 1) = 0 := by
    have hcoeff := congr_arg (fun q : MvPolynomial σ K ↦ q.coeff d) hQ0
    simp only [Q, coeff_sum, coeff_monomial, Finset.sum_ite_eq', hd, ↓reduceIte,
      AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply] at hcoeff
    exact (mul_eq_zero.mp hcoeff).resolve_left (Nat.cast_ne_zero.mpr
      (Finsupp.multinomial_eq d ▸ Nat.multinomial_pos _ _).ne')
  exact hφu <| (hφ hu).trans <|
    Finset.sum_eq_zero fun d hd ↦ by rw [hmono d hd, mul_zero]

/-- **Linear functionals on powers of linear forms are polynomial.** For every linear functional
`φ` on the polynomials, `x ↦ φ ((∑ i, x i • X i) ^ n)` is the evaluation of a homogeneous
polynomial of degree `n`. -/
theorem exists_isHomogeneous_eval_eq {R : Type*} [CommSemiring R]
    (φ : Module.Dual R (MvPolynomial σ R)) (n : ℕ) :
    ∃ Q : MvPolynomial σ R, Q.IsHomogeneous n ∧
      ∀ x : σ → R, eval x Q = φ ((∑ i, x i • X i : MvPolynomial σ R) ^ n) := by
  classical
  set D := (Finset.univ : Finset σ).finsuppAntidiag n
  have hdeg {d : σ →₀ ℕ} (hd : d ∈ D) : d.sum (fun _ m ↦ m) = n := by
    simpa [Finsupp.sum_fintype] using (Finset.mem_finsuppAntidiag.mp hd).1
  refine ⟨∑ d ∈ D, monomial d ((d.multinomial : R) * φ (monomial d 1)),
    IsHomogeneous.sum _ _ _ fun d hd ↦ isHomogeneous_monomial _ ?_, fun x ↦ ?_⟩
  · simpa [Finsupp.degree_eq_sum, Finsupp.sum_fintype] using hdeg hd
  have hx := (mem_homogeneousSubmodule n _).mp (sum_smul_X_pow_mem_homogeneousSubmodule x n)
  conv_rhs => rw [← aeval_X_left_apply ((∑ i, x i • X i : MvPolynomial σ R) ^ n),
    hx.aeval_eq_sum_finsuppAntidiag, map_sum]
  rw [map_sum]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  simp only [eval_monomial, coeff_linearCombination_X_pow_of_fintype, hdeg hd, ↓reduceIte,
    algebraMap_eq, Finsupp.prod_fintype _ _ fun i ↦ pow_zero (x i)]
  rw [show (∏ i, X i ^ d i : MvPolynomial σ R) = monomial d 1 by
    simp [monomial_eq, Finsupp.prod_fintype], C_mul', map_smul, smul_eq_mul]
  ring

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
    have hdeg : d.sum (fun _ m ↦ m) = j := by
      simpa [Finsupp.sum_fintype] using (Finset.mem_finsuppAntidiag.mp hd).1
    have hmult : (d.multinomial : K) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Finsupp.multinomial_eq d ▸ Nat.multinomial_pos _ _).ne'
    simp only [hdeg, ↓reduceIte, coeff_homogeneousComponent, Finsupp.degree_eq_sum,
      Finsupp.prod_fintype _ _ fun i ↦ pow_zero (x i), Algebra.algebraMap_self,
      RingHom.id_apply]
    have hdeg' : ∑ i, d i = j := by simpa [Finsupp.sum_fintype] using hdeg
    simp only [hdeg', ↓reduceIte]
    field_simp
  · refine Finset.sum_eq_zero fun d hd ↦ ?_
    have hdeg : d.sum (fun _ m ↦ m) = n := by
      simpa [Finsupp.sum_fintype] using (Finset.mem_finsuppAntidiag.mp hd).1
    simp [hdeg, Ne.symm hj]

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
    obtain ⟨φ, hφc, hφS⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hc inferInstance
    obtain ⟨Q, hQ, hQx⟩ := exists_isHomogeneous_eval_eq φ n
    refine hφc ?_
    rw [← hQx]
    refine h Q hQ fun x hx ↦ ?_
    rw [hQx]
    exact (Submodule.mem_bot K).mp
      (hφS ▸ Submodule.mem_map_of_mem (Submodule.subset_span ⟨x, hx, rfl⟩))

end TauCeti.MvPolynomial
