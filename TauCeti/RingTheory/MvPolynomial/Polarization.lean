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
public import TauCeti.RingTheory.MvPolynomial.DiagonalPairing

/-!
# Powers of linear forms and homogeneous polynomials

Over a field `K` of characteristic zero, the `n`-th powers of linear forms span the space of
homogeneous polynomials of degree `n` in finitely many variables. This file proves the sharper
statement in which the linear forms are restricted to a polynomially dense set of coefficient
vectors: if `S ⊆ K^σ` is such that only the zero polynomial vanishes at every point of `S`, then
the powers `(∑ i, x i • X i) ^ n` for `x ∈ S` already span the degree-`n` homogeneous polynomials.
More precisely, for an arbitrary set `S`, the power of the linear form with coefficient vector `c`
lies in the span of the powers with coefficient vectors in `S` exactly when every homogeneous
polynomial of degree `n` vanishing on `S` vanishes at `c`.

Both statements come from a duality between linear functionals on the polynomial ring and
homogeneous polynomials of degree `n` in the coefficient vectors. In one direction, a linear
functional `φ` defines a polynomial `Q` with `Q (x) = φ ((∑ i, x i • X i) ^ n)` for every point
`x`; by the multinomial theorem the coefficient of `Q` at an exponent `d` of total degree `n` is
the multinomial coefficient of `d` times `φ (X ^ d)`, so without additive torsion `Q` vanishes
exactly when `φ` kills the homogeneous polynomials of degree `n`. In the other direction, a
homogeneous polynomial `q` of degree `n` defines the functional `p ↦ ⟨q, p⟩` of the apolar pairing
`⟨q, p⟩ = ∑ d, d! (q.coeff d) (p.coeff d)`, a monomial-diagonal pairing
(`MvPolynomial.monomialDiagonalPairing`), whose value at `(∑ i, x i • X i) ^ n` is `n! q(x)`.

The first statement is the classical polarization argument, used for instance to show that the
restrictions of the trace polynomials of the representations of a semisimple Lie algebra span the
invariant polynomials on a Cartan subalgebra, where `S` is the set of dominant integral weights.
The second is the algebraic core of the description of the ridge functions with prescribed
directions that approximate every continuous function.

## Main results

* `TauCeti.MvPolynomial.monomialDiagonalPairing_prod_factorial_sum_smul_X_pow`: the apolar
  pairing of a homogeneous polynomial `q` of degree `n` with `(∑ i, x i • X i) ^ n` is `n! q(x)`.
* `TauCeti.MvPolynomial.exists_eval_eq_apply_sum_smul_X_pow`: a linear functional `φ` defines a
  homogeneous polynomial with values `φ ((∑ i, x i • X i) ^ n)`, which vanishes exactly when `φ`
  kills the homogeneous polynomials of degree `n`.
* `TauCeti.MvPolynomial.span_sum_smul_X_pow_eq_homogeneousSubmodule`: the `n`-th powers of the
  linear forms with coefficient vectors in a polynomially dense set span the homogeneous
  polynomials of degree `n`.
* `TauCeti.MvPolynomial.sum_smul_X_pow_mem_span_iff`: the power `(∑ i, c i • X i) ^ n` lies in the
  span of the powers `(∑ i, x i • X i) ^ n` with `x ∈ S` if and only if every homogeneous
  polynomial of degree `n` vanishing on `S` vanishes at `c`.

## References

* J. E. Humphreys, *Introduction to Lie Algebras and Representation Theory*, GTM 9, §23.1.
* Allan Pinkus, *Ridge Functions*, Cambridge Tracts in Mathematics 205, Cambridge University
  Press, 2015: Proposition 5.1 and Corollary 5.2, p. 37–38, and the pairing (1.3)–(1.4), p. 10.
-/

public section

namespace TauCeti.MvPolynomial

open _root_.MvPolynomial

variable {σ : Type*} [Fintype σ]

section CommSemiring

variable {R : Type*} [CommSemiring R]

/-- **The apolar pairing with a power of a linear form.** Pair polynomials by
`⟨q, p⟩ = ∑ d, d! (q.coeff d) (p.coeff d)`, with `d! = ∏ i, (d i)!`. For `q` homogeneous of
degree `n`, the pairing of `q` with the `n`-th power of the linear form `∑ i, x i • X i` is
`n! q(x)`. -/
theorem monomialDiagonalPairing_prod_factorial_sum_smul_X_pow {n : ℕ} {q : MvPolynomial σ R}
    (hq : q.IsHomogeneous n) (x : σ → R) :
    monomialDiagonalPairing (fun d ↦ ∏ i, ((d i).factorial : R)) q
        ((∑ i, x i • X i : MvPolynomial σ R) ^ n) = n.factorial * eval x q := by
  classical
  rw [monomialDiagonalPairing_apply, Finsupp.sum, eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  have hdeg : ∑ i, (d i : ℕ) = n := by
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using hq (mem_support_iff.mp hd)
  -- `d! * multinomial d = n!` by the multinomial theorem
  have hmul : (∏ i, (d i).factorial) * d.multinomial = n.factorial := by
    rw [← Finsupp.multinomial_of_support_subset (Finset.subset_univ _), Nat.multinomial_spec, hdeg]
  have hmul' : (∏ i, ((d i).factorial : R)) * d.multinomial = n.factorial := by
    simpa using congrArg (Nat.cast : ℕ → R) hmul
  simp only [coeff_linearCombination_X_pow_of_fintype, Finsupp.sum_fintype, hdeg, ↓reduceIte,
    Finsupp.prod_fintype, pow_zero, implies_true]
  rw [← hmul']
  ring

/-- **The polynomial of a linear functional.** Over a commutative semiring without additive
torsion, such as a field of characteristic zero, every linear functional `φ` on the polynomial ring
defines a homogeneous polynomial `Q` of degree `n` in the coefficient vectors of linear forms, with
`Q (x) = φ ((∑ i, x i • X i) ^ n)` for every `x`. The polynomial `Q` vanishes exactly when `φ`
vanishes on the homogeneous polynomials of degree `n`. -/
theorem exists_eval_eq_apply_sum_smul_X_pow [IsAddTorsionFree R]
    (φ : Module.Dual R (MvPolynomial σ R)) (n : ℕ) :
    ∃ Q ∈ homogeneousSubmodule σ R n,
      (∀ x : σ → R, eval x Q = φ ((∑ i, x i • X i : MvPolynomial σ R) ^ n)) ∧
      (Q = 0 ↔ ∀ p ∈ homogeneousSubmodule σ R n, φ p = 0) := by
  classical
  set D := (Finset.univ : Finset σ).finsuppAntidiag n
  -- on homogeneous polynomials of degree `n`, `φ` is determined by its values on monomials
  have hφ {p : MvPolynomial σ R} (hp : p ∈ homogeneousSubmodule σ R n) :
      φ p = ∑ d ∈ D, p.coeff d * φ (monomial d 1) := by
    conv_lhs => rw [← aeval_X_left_apply p,
      ((mem_homogeneousSubmodule n p).mp hp).aeval_eq_sum_finsuppAntidiag, map_sum]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    simp [monomial_eq, Finsupp.prod_fintype, C_mul']
  have hmonoD {d} (hd : d ∈ D) (r : R) :
      (monomial d r : MvPolynomial σ R) ∈ homogeneousSubmodule σ R n :=
    (mem_homogeneousSubmodule n _).mpr <| isHomogeneous_monomial _ <| by
      simpa [Finsupp.degree_eq_sum] using (Finset.mem_finsuppAntidiag.mp hd).1
  refine ⟨∑ d ∈ D, monomial d ((d.multinomial : R) * φ (monomial d 1)),
    Submodule.sum_mem _ fun d hd ↦ hmonoD hd _, fun x ↦ ?_, ⟨fun hQ0 p hp ↦ ?_, fun h ↦ ?_⟩⟩
  · rw [hφ (sum_smul_X_pow_mem_homogeneousSubmodule x n), map_sum]
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    have hdeg : d.sum (fun _ m ↦ m) = n := by
      simpa [Finsupp.sum_fintype] using (Finset.mem_finsuppAntidiag.mp hd).1
    simp only [eval_monomial, coeff_linearCombination_X_pow_of_fintype, hdeg, ↓reduceIte]
    ring
  · -- the coefficient of `Q` at `d` is the multinomial coefficient of `d` times `φ (X ^ d)`
    have hmono (d) (hd : d ∈ D) : φ (monomial d 1) = 0 := by
      have hcoeff := congr_arg (fun q : MvPolynomial σ R ↦ q.coeff d) hQ0
      simp only [coeff_sum, coeff_monomial, Finset.sum_ite_eq, hd, ↓reduceIte,
        AddMonoidAlgebra.coeff_zero, FunLike.coe_zero, Pi.zero_apply] at hcoeff
      rw [← nsmul_eq_mul] at hcoeff
      exact (nsmul_eq_zero_iff_right
        (Finsupp.multinomial_eq d ▸ Nat.multinomial_pos _ _).ne').mp hcoeff
    exact (hφ hp).trans <| Finset.sum_eq_zero fun d hd ↦ by rw [hmono d hd, mul_zero]
  · exact Finset.sum_eq_zero fun d hd ↦ by rw [h _ (hmonoD hd 1), mul_zero, monomial_zero]

end CommSemiring

variable {K : Type*} [Field K] [CharZero K]

/-- **Polarization.** Over a field of characteristic zero, let `S` be a polynomially dense set of
points of `K^σ`, in the sense that only the zero polynomial vanishes at every point of `S`. Then the
`n`-th powers of the linear forms `∑ i, x i • X i` with `x ∈ S` span the homogeneous polynomials of
degree `n`. -/
theorem span_sum_smul_X_pow_eq_homogeneousSubmodule (S : Set (σ → K))
    (hS : ∀ q : MvPolynomial σ K, (∀ x ∈ S, eval x q = 0) → q = 0) (n : ℕ) :
    Submodule.span K ((fun x ↦ (∑ i, x i • X i : MvPolynomial σ K) ^ n) '' S) =
      homogeneousSubmodule σ K n := by
  refine le_antisymm (Submodule.span_le.mpr ?_) fun u hu ↦ ?_
  · rintro _ ⟨x, -, rfl⟩
    exact sum_smul_X_pow_mem_homogeneousSubmodule x n
  by_contra hu'
  obtain ⟨φ, hφu, hφS⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hu' inferInstance
  obtain ⟨Q, -, hQ, hQ0⟩ := exists_eval_eq_apply_sum_smul_X_pow φ n
  refine hφu <| hQ0.mp (hS Q fun x hx ↦ ?_) u hu
  rw [hQ]
  exact (Submodule.mem_bot K).mp
    (hφS ▸ Submodule.mem_map_of_mem (Submodule.subset_span ⟨x, hx, rfl⟩))

/-- **Powers of linear forms and vanishing homogeneous polynomials.** Over a field of
characteristic zero, the `n`-th power of the linear form `∑ i, c i • X i` lies in the span of the
`n`-th powers of the linear forms `∑ i, x i • X i` with `x ∈ S` if and only if every homogeneous
polynomial of degree `n` vanishing on `S` vanishes at `c`. -/
theorem sum_smul_X_pow_mem_span_iff (S : Set (σ → K)) (c : σ → K) (n : ℕ) :
    (∑ i, c i • X i : MvPolynomial σ K) ^ n ∈
        Submodule.span K ((fun x ↦ (∑ i, x i • X i : MvPolynomial σ K) ^ n) '' S) ↔
      ∀ q : MvPolynomial σ K, q.IsHomogeneous n → (∀ x ∈ S, eval x q = 0) → eval c q = 0 := by
  refine ⟨fun hc q hq hqS ↦ ?_, fun h ↦ ?_⟩
  · -- the apolar functional of `q` kills the span, and its value at `c`'s power is `n! q(c)`
    let ψ := monomialDiagonalPairing (fun d ↦ ∏ i, ((d i).factorial : K)) q
    have hψ := monomialDiagonalPairing_prod_factorial_sum_smul_X_pow hq
    have hle : Submodule.span K ((fun x ↦ (∑ i, x i • X i : MvPolynomial σ K) ^ n) '' S) ≤
        LinearMap.ker ψ := by
      rw [Submodule.span_le]
      rintro _ ⟨x, hx, rfl⟩
      simp [ψ, hψ, hqS x hx]
    have hc' := hle hc
    rw [LinearMap.mem_ker, hψ] at hc'
    exact (mul_eq_zero.mp hc').resolve_left (Nat.cast_ne_zero.mpr n.factorial_ne_zero)
  · -- a functional separating `c`'s power from the span gives a vanishing polynomial
    by_contra hc
    obtain ⟨φ, hφc, hφS⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hc inferInstance
    obtain ⟨Q, hQn, hQ, -⟩ := exists_eval_eq_apply_sum_smul_X_pow φ n
    refine hφc ?_
    rw [← hQ]
    refine h Q ((mem_homogeneousSubmodule n Q).mp hQn) fun x hx ↦ ?_
    rw [hQ]
    exact (Submodule.mem_bot K).mp
      (hφS ▸ Submodule.mem_map_of_mem (Submodule.subset_span ⟨x, hx, rfl⟩))

end TauCeti.MvPolynomial
