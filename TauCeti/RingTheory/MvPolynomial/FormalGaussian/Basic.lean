/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Enumerative.PerfectMatching.Weighted
public import TauCeti.RingTheory.MvPolynomial.Harmonic
public import TauCeti.RingTheory.MvPolynomial.LinearSubst
import TauCeti.Algebra.Module.Basic
import TauCeti.Algebra.MvPolynomial.Degrees
import TauCeti.Algebra.Ring.Commutator
import TauCeti.LinearAlgebra.End.LocallyNilpotent
import TauCeti.RingTheory.Derivation.Basic
import TauCeti.RingTheory.MvPolynomial.Basic

/-!
# The formal Gaussian functional on polynomials

Let `C` be a square matrix over a commutative `ℚ`-algebra `R`, indexed by a finite type `σ`. The
**formal Gaussian functional** of covariance `C` is the `R`-linear functional

`⟨P⟩ = [exp (½ ∑ᵢⱼ Cᵢⱼ ∂ᵢ ∂ⱼ) P](0)`

on the polynomials `R[Xᵢ : i ∈ σ]`. If `C` is the covariance matrix of a centred Gaussian vector,
this is the expectation of `P`. The formal functional needs no positivity and no convergence, so it
also makes sense for indefinite matrices and over any `ℚ`-algebra. It evaluates the terms of a
stationary phase expansion: if the quadratic part of the exponent is `-½ vᵀ M v` with `M` symmetric
and invertible, the normalised Gaussian bracket `⟨·⟩_M` is the functional of covariance `M⁻¹`,
`M⁻¹.formalGaussian`. We take the covariance as the parameter because no statement in this file
needs it to be invertible.

The central identity is integration by parts, `⟨Xᵢ P⟩ = ∑ⱼ Cᵢⱼ ⟨∂ⱼ P⟩` for symmetric `C`. Together
with `⟨1⟩ = 1` it characterises the functional. For general `C` integration by parts holds with the
symmetric part `½ (C + Cᵀ)` in place of `C`.

## Main definitions

* `Matrix.wickContraction C`: the operator `∑ᵢⱼ Cᵢⱼ ∂ᵢ ∂ⱼ` on polynomials.
* `Matrix.formalGaussian C`: the formal Gaussian functional of covariance `C`.

## Main results

* `Matrix.formalGaussian_eq_sum`: the exponential series that defines the functional, truncated at
  any sufficiently large order.
* `Matrix.formalGaussian_X_mul`, `Matrix.IsSymm.formalGaussian_X_mul`: integration by parts.
* `Matrix.eq_formalGaussian_smul`, `Matrix.eq_formalGaussian_smul_of_forall_X_mul`: a linear map
  that satisfies integration by parts is the formal Gaussian functional times its value at `1`.
* `Matrix.IsSymm.formalGaussian_prod_X`: **Wick's formula**, the value on a product of variables as
  a sum over perfect matchings.
* `Matrix.formalGaussian_aeval_toMvPolynomial`, `Matrix.formalGaussian_rename`,
  `Matrix.map_formalGaussian`: linear changes of coordinates, renaming of variables, and change of
  coefficients.
* `Matrix.formalGaussian_aeval_neg_X`: invariance under the reflection `v ↦ -v`.
* `Matrix.formalGaussian_fromBlocks`: the functional of a direct sum is multiplicative.
* `MvPolynomial.IsHomogeneous.formalGaussian_eq_zero_of_odd`: forms of odd degree have value zero.
* `Matrix.formalGaussian_X_pow_two_mul`, `Matrix.formalGaussian_sum_smul_X_pow_two_mul`: the even
  moments of a variable and of a linear form.

## References

* S. Garoufalidis, D. Zagier, *Asymptotics of Nahm sums at roots of unity*, Ramanujan J. 55 (2021),
  equations (13)–(14).
* S. Garoufalidis, M. Storzer, C. Wheeler, *Perturbative invariants of cusped hyperbolic
  3-manifolds*, §3.
-/

public section

open Finset MvPolynomial
open scoped Nat

namespace Matrix

variable {σ τ R : Type*} [Fintype σ] [Fintype τ] [CommSemiring R]

/-- The second-order operator `∑ᵢⱼ Cᵢⱼ ∂ᵢ ∂ⱼ` on polynomials, which contracts pairs of variables
with the covariance matrix `C`. -/
noncomputable def wickContraction (C : Matrix σ σ R) : Module.End R (MvPolynomial σ R) :=
  ∑ i, ∑ j, C i j • ((pderiv i).toLinearMap ∘ₗ (pderiv j).toLinearMap)

/-- The contraction operator is `P ↦ ∑ᵢⱼ Cᵢⱼ ∂ᵢ ∂ⱼ P`. -/
theorem wickContraction_apply (C : Matrix σ σ R) (P : MvPolynomial σ R) :
    C.wickContraction P = ∑ i, ∑ j, C i j • pderiv i (pderiv j P) := by
  simp [wickContraction]

/-- For the identity matrix the contraction operator is the Laplacian. -/
@[simp]
theorem wickContraction_one [DecidableEq σ] :
    (1 : Matrix σ σ R).wickContraction = laplacian := by
  refine LinearMap.ext fun P ↦ ?_
  simp [wickContraction_apply, laplacian_apply, Matrix.one_apply, ite_smul]

@[simp]
theorem wickContraction_zero : (0 : Matrix σ σ R).wickContraction = 0 := by
  refine LinearMap.ext fun P ↦ ?_
  simp [wickContraction_apply]

@[simp]
theorem wickContraction_add (C D : Matrix σ σ R) :
    (C + D).wickContraction = C.wickContraction + D.wickContraction := by
  refine LinearMap.ext fun P ↦ ?_
  simp [wickContraction_apply, add_smul, sum_add_distrib]

@[simp]
theorem wickContraction_smul (c : R) (C : Matrix σ σ R) :
    (c • C).wickContraction = c • C.wickContraction := by
  refine LinearMap.ext fun P ↦ ?_
  simp [wickContraction_apply, Finset.smul_sum, mul_smul]

/-- Contraction commutes with partial derivatives. -/
theorem commute_wickContraction_pderiv (C : Matrix σ σ R) (i : σ) :
    Commute C.wickContraction (pderiv i).toLinearMap := by
  refine LinearMap.ext fun P ↦ ?_
  simp only [mul_apply_eq_comp, wickContraction_apply, map_sum, map_smul,
    Derivation.coeFn_coe]
  simp only [pderiv_comm i]

/-- Contraction lowers the degree of a homogeneous polynomial by two. -/
theorem _root_.MvPolynomial.IsHomogeneous.wickContraction {P : MvPolynomial σ R} {n : ℕ}
    (hP : P.IsHomogeneous n) (C : Matrix σ σ R) :
    (C.wickContraction P).IsHomogeneous (n - 2) := by
  rw [wickContraction_apply]
  refine .sum _ _ _ fun i _ ↦ .sum _ _ _ fun j _ ↦ ?_
  rw [smul_eq_C_mul]
  simpa [Nat.sub_sub] using (isHomogeneous_C σ (C i j)).mul hP.pderiv.pderiv

/-- Contraction kills polynomials of degree at most one. -/
theorem wickContraction_eq_zero_of_totalDegree_le_one (C : Matrix σ σ R) {P : MvPolynomial σ R}
    (hP : P.totalDegree ≤ 1) : C.wickContraction P = 0 := by
  rw [wickContraction_apply]
  refine sum_eq_zero fun i _ ↦ sum_eq_zero fun j _ ↦ ?_
  have h : (pderiv j P).totalDegree = 0 := by
    have := totalDegree_pderiv_le j P
    omega
  rw [totalDegree_eq_zero_iff_eq_C.1 h, pderiv_C, smul_zero]

/-- Contraction lowers the total degree by at least two. -/
theorem totalDegree_wickContraction_le (C : Matrix σ σ R) (P : MvPolynomial σ R) :
    (C.wickContraction P).totalDegree ≤ P.totalDegree - 2 := by
  rw [wickContraction_apply]
  refine totalDegree_finsetSum_le fun i _ ↦ totalDegree_finsetSum_le fun j _ ↦ ?_
  have h₁ := totalDegree_pderiv_le i (pderiv j P)
  have h₂ := totalDegree_pderiv_le j P
  exact (totalDegree_smul_le _ _).trans (by omega)

/-- The contraction operator is locally nilpotent: each application uses up two degrees. -/
theorem wickContraction_pow_eq_zero (C : Matrix σ σ R) {P : MvPolynomial σ R} {k : ℕ}
    (hP : P.totalDegree < 2 * k) : (C.wickContraction ^ k) P = 0 := by
  induction k generalizing P with
  | zero => omega
  | succ k ih =>
    rw [pow_succ, mul_apply_eq_comp]
    rcases le_or_gt P.totalDegree 1 with h | h
    · rw [C.wickContraction_eq_zero_of_totalDegree_le_one h, map_zero]
    · exact ih (by have := C.totalDegree_wickContraction_le P; omega)

/-- Contraction of a product with a variable: either the variable is left alone, or it is
contracted with one of the variables of the other factor. -/
theorem wickContraction_X_mul (C : Matrix σ σ R) (i : σ) (P : MvPolynomial σ R) :
    C.wickContraction (X i * P) =
      X i * C.wickContraction P + ∑ j, (C i j + C j i) • pderiv j P := by
  classical
  have h (a b : σ) : pderiv a (pderiv b (X i * P)) = X i * pderiv a (pderiv b P) +
      ((if i = b then pderiv a P else 0) + if i = a then pderiv b P else 0) := by
    simp only [pderiv_mul, pderiv_X, Pi.single_apply, map_add]
    split_ifs <;> simp <;> ring
  simp only [wickContraction_apply, h, smul_add, sum_add_distrib, mul_sum, mul_smul_comm, smul_ite,
    smul_zero, sum_ite_eq, mem_univ, ite_true, add_smul]
  congr 1
  rw [add_comm]
  congr 1
  simp [sum_ite_irrel]

/-- Each of `k` contractions lowers the degree of a homogeneous polynomial by two. -/
theorem _root_.MvPolynomial.IsHomogeneous.wickContraction_pow {P : MvPolynomial σ R} {n : ℕ}
    (hP : P.IsHomogeneous n) (C : Matrix σ σ R) (k : ℕ) :
    ((C.wickContraction ^ k) P).IsHomogeneous (n - 2 * k) := by
  induction k with
  | zero => simpa
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, mul_add, ← Nat.sub_sub]
    exact ih.wickContraction C

/-- Iterated contraction of a product with a variable. -/
private theorem wickContraction_pow_succ_X_mul (C : Matrix σ σ R) (i : σ) (k : ℕ)
    (P : MvPolynomial σ R) :
    (C.wickContraction ^ (k + 1)) (X i * P) = X i * (C.wickContraction ^ (k + 1)) P +
      (k + 1) • ∑ j, (C i j + C j i) • (C.wickContraction ^ k) (pderiv j P) := by
  have hxy : C.wickContraction * LinearMap.mulLeft R (X i) =
      LinearMap.mulLeft R (X i) * C.wickContraction +
        ∑ j, (C i j + C j i) • (pderiv j).toLinearMap := by
    refine LinearMap.ext fun P ↦ ?_
    simp [mul_apply_eq_comp, wickContraction_X_mul]
  have hxz : Commute C.wickContraction (∑ j, (C i j + C j i) • (pderiv j).toLinearMap) :=
    Commute.sum_right _ _ _ fun j _ ↦ (C.commute_wickContraction_pderiv j).smul_right _
  have h := LinearMap.congr_fun
    (TauCeti.Associative.pow_mul_eq_mul_pow_add_nsmul_of_commutator_eq hxy hxz (k + 1)) P
  simpa [mul_apply_eq_comp, -nsmul_eq_mul] using h

/-- Substituting linear forms for the variables turns the contraction with `C` into the contraction
with `A C Aᵀ`. -/
theorem wickContraction_aeval_toMvPolynomial (C : Matrix τ τ R) (A : Matrix σ τ R)
    (P : MvPolynomial σ R) : C.wickContraction (aeval A.toMvPolynomial P) =
      aeval A.toMvPolynomial ((A * C * Aᵀ).wickContraction P) := by
  have h (j : τ) (P : MvPolynomial σ R) : pderiv j (aeval A.toMvPolynomial P) =
      ∑ i, A i j • aeval A.toMvPolynomial (pderiv i P) := by
    simp [pderiv_aeval, pderiv_toMvPolynomial, smul_eq_C_mul, mul_comm]
  calc C.wickContraction (aeval A.toMvPolynomial P)
    _ = ∑ k, ∑ l, ∑ j, ∑ i, (A i k * C k l * A j l) •
          aeval A.toMvPolynomial (pderiv i (pderiv j P)) := by
      simp only [wickContraction_apply, h, map_sum, Derivation.map_smul, smul_sum, smul_smul]
      refine sum_congr rfl fun k _ ↦ sum_congr rfl fun l _ ↦ sum_congr rfl fun j _ ↦
        sum_congr rfl fun i _ ↦ ?_
      congr 1
      ring
    _ = ∑ i, ∑ j, ∑ l, ∑ k, (A i k * C k l * A j l) •
          aeval A.toMvPolynomial (pderiv i (pderiv j P)) := by
      refine sum_comm_cycle.trans <| (sum_congr rfl fun j _ ↦ sum_comm_cycle).trans <|
        sum_comm.trans <| sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ sum_comm
    _ = aeval A.toMvPolynomial ((A * C * Aᵀ).wickContraction P) := by
      simp only [wickContraction_apply, map_sum, map_smul, Matrix.mul_apply, transpose_apply,
        sum_mul, sum_smul]

/-- Contraction commutes with a change of coefficients. -/
theorem map_wickContraction {S : Type*} [CommSemiring S] (f : R →+* S) (C : Matrix σ σ R)
    (P : MvPolynomial σ R) :
    MvPolynomial.map f (C.wickContraction P) =
      (C.map f).wickContraction (MvPolynomial.map f P) := by
  simp [wickContraction_apply, pderiv_map, smul_eq_C_mul]

section FormalGaussian

variable [Algebra ℚ R]

/-- The **formal Gaussian functional** of covariance `C`: the linear functional
`P ↦ [exp (½ ∑ᵢⱼ Cᵢⱼ ∂ᵢ ∂ⱼ) P](0)` on polynomials. The exponential series is finite on each
polynomial, and it may be truncated anywhere past half the degree (`Matrix.formalGaussian_eq_sum`).
The normalised bracket of a Gaussian weight `exp (-½ vᵀ M v)` is `M⁻¹.formalGaussian`. -/
noncomputable def formalGaussian (C : Matrix σ σ R) : MvPolynomial σ R →ₗ[R] R :=
  lcoeff R 0 ∘ₗ Module.End.locallyNilpotentSeries C.wickContraction
    (fun P ↦ ⟨P.totalDegree + 1, C.wickContraction_pow_eq_zero (by omega)⟩)
    fun k ↦ (2 ^ k * k ! : ℚ)⁻¹

/-- The exponential series of the formal Gaussian functional, truncated at any order past half the
degree of the polynomial. -/
theorem formalGaussian_eq_sum (C : Matrix σ σ R) {P : MvPolynomial σ R} {n : ℕ}
    (hP : P.totalDegree < 2 * n) :
    C.formalGaussian P =
      ∑ k ∈ range n, (2 ^ k * k ! : ℚ)⁻¹ • constantCoeff ((C.wickContraction ^ k) P) := by
  rw [formalGaussian, LinearMap.comp_apply,
    Module.End.locallyNilpotentSeries_apply_eq_sum _ _ _ (C.wickContraction_pow_eq_zero hP)]
  simp [constantCoeff_eq]

/-- The formal Gaussian functional is normalised: constants have themselves as value. -/
@[simp]
theorem formalGaussian_C (C : Matrix σ σ R) (a : R) :
    C.formalGaussian (MvPolynomial.C a) = a := by
  rw [C.formalGaussian_eq_sum (n := 1) (by simp)]
  simp

@[simp]
theorem formalGaussian_one (C : Matrix σ σ R) : C.formalGaussian 1 = 1 := by
  simpa using C.formalGaussian_C 1

/-- For the zero covariance the functional is evaluation at the origin. -/
@[simp]
theorem formalGaussian_zero (P : MvPolynomial σ R) :
    (0 : Matrix σ σ R).formalGaussian P = constantCoeff P := by
  rw [formalGaussian_eq_sum (n := P.totalDegree + 1) _ (by omega), sum_range_succ']
  simp

/-- **Integration by parts** for the formal Gaussian functional. For symmetric `C` see
`Matrix.IsSymm.formalGaussian_X_mul`. -/
theorem formalGaussian_X_mul (C : Matrix σ σ R) (i : σ) (P : MvPolynomial σ R) :
    C.formalGaussian (X i * P) =
      ∑ j, (2⁻¹ : ℚ) • ((C i j + C j i) * C.formalGaussian (pderiv j P)) := by
  have hX : (X i * P).totalDegree < 2 * (P.totalDegree + 1 + 1) := by
    have := (totalDegree_mul (X i) P).trans
      (Nat.add_le_add_right (isHomogeneous_X R i).totalDegree_le _)
    omega
  rw [C.formalGaussian_eq_sum hX, sum_range_succ']
  have hj (j : σ) : (pderiv j P).totalDegree < 2 * (P.totalDegree + 1) := by
    have := totalDegree_pderiv_le j P
    omega
  simp only [C.formalGaussian_eq_sum (hj _), wickContraction_pow_succ_X_mul]
  simp only [mul_sum, smul_sum, map_add, map_mul, constantCoeff_X, zero_mul, zero_add, pow_zero,
    one_apply_eq_self, smul_zero, add_zero, map_nsmul, map_sum, constantCoeff_smul]
  rw [sum_comm]
  refine sum_congr rfl fun j _ ↦ sum_congr rfl fun k _ ↦ ?_
  rw [smul_eq_mul, mul_smul_comm, smul_smul, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul]
  congr 1
  rw [pow_succ, Nat.factorial_succ]
  push_cast
  field_simp

/-- **Integration by parts** for a symmetric covariance: `⟨Xᵢ P⟩ = ∑ⱼ Cᵢⱼ ⟨∂ⱼ P⟩`. -/
theorem IsSymm.formalGaussian_X_mul {C : Matrix σ σ R} (hC : C.IsSymm) (i : σ)
    (P : MvPolynomial σ R) :
    C.formalGaussian (X i * P) = ∑ j, C i j * C.formalGaussian (pderiv j P) := by
  rw [Matrix.formalGaussian_X_mul]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [hC.apply i j, add_mul, TauCeti.inv_two_smul_add_self]

/-- The covariance of two variables. -/
theorem IsSymm.formalGaussian_X_mul_X {C : Matrix σ σ R} (hC : C.IsSymm) (i j : σ) :
    C.formalGaussian (X i * X j) = C i j := by
  classical
  simp [hC.formalGaussian_X_mul, pderiv_X, Pi.single_apply, apply_ite C.formalGaussian]

/-- **Integration by parts characterises the formal Gaussian functional.** A linear map `g` on
polynomials that satisfies the integration by parts formula of covariance `C` is
`P ↦ ⟨P⟩ • g 1`. -/
theorem eq_formalGaussian_smul {N : Type*} [AddCommMonoid N] [Module R N] (C : Matrix σ σ R)
    (g : MvPolynomial σ R →ₗ[R] N)
    (hg : ∀ i P, g (X i * P) = ∑ j, ((2⁻¹ : ℚ) • (C i j + C j i)) • g (pderiv j P))
    (P : MvPolynomial σ R) : g P = C.formalGaussian P • g 1 := by
  classical
  suffices h : ∀ (n : ℕ) (s : σ →₀ ℕ), s.degree = n →
      g (monomial s 1) = C.formalGaussian (monomial s 1) • g 1 by
    refine LinearMap.congr_fun (g := C.formalGaussian.smulRight (g 1))
      ((basisMonomials σ R).ext fun s ↦ ?_) P
    simpa using h _ s rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro s hs
    obtain rfl | ⟨i, hi⟩ : s = 0 ∨ ∃ i, s i ≠ 0 := by
      simp [Finsupp.ext_iff, or_iff_not_imp_left]
    · rw [← C_apply, C_1, formalGaussian_one, one_smul]
    · have hsi : Finsupp.single i 1 + (s - Finsupp.single i 1) = s :=
        add_tsub_cancel_of_le (Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 hi))
      have hdeg : (s - Finsupp.single i 1).degree < n := by
        have := congrArg Finsupp.degree hsi
        rw [map_add, Finsupp.degree_single, hs] at this
        omega
      have hmul : (monomial s 1 : MvPolynomial σ R) =
          X i * monomial (s - Finsupp.single i 1) 1 := by
        rw [X, monomial_mul_monomial, hsi, one_mul]
      rw [hmul, hg, C.formalGaussian_X_mul, sum_smul]
      refine sum_congr rfl fun j _ ↦ ?_
      have hle : (s - Finsupp.single i 1 - Finsupp.single j 1).degree < n :=
        (Finsupp.degree_mono tsub_le_self).trans_lt hdeg
      rw [pderiv_monomial, ← smul_monomial_one, map_smul, map_smul, ih _ hle _ rfl, smul_eq_mul]
      simp only [smul_smul, smul_mul_assoc, mul_assoc]

/-- **Integration by parts characterises the formal Gaussian functional**, with the integration by
parts formula of a symmetric covariance: if `g (Xᵢ P) = ∑ⱼ Cᵢⱼ g (∂ⱼ P)`, then `g P = ⟨P⟩ • g 1`.
Symmetry of `C` is not assumed, because the hypothesis on `g` makes `Cᵢⱼ` and `Cⱼᵢ` act in the same
way on the values of `g`. -/
theorem eq_formalGaussian_smul_of_forall_X_mul {N : Type*} [AddCommMonoid N] [Module R N]
    (C : Matrix σ σ R) (g : MvPolynomial σ R →ₗ[R] N)
    (hg : ∀ i P, g (X i * P) = ∑ j, C i j • g (pderiv j P)) (P : MvPolynomial σ R) :
    g P = C.formalGaussian P • g 1 := by
  classical
  -- The scalars contain `ℚ`, so addition in `N` is cancellative.
  let _ : Module ℚ N := .compHom N (algebraMap ℚ R)
  let _ : AddCommGroup N := Module.addCommMonoidToAddCommGroup ℚ
  have hexp (i j : σ) (Q : MvPolynomial σ R) : g (X i * (X j * Q)) =
      C i j • g Q + ∑ k, ∑ l, (C i k * C j l) • g (pderiv l (pderiv k Q)) := by
    simp only [hg i, pderiv_mul, pderiv_X, Pi.single_apply, ite_mul, one_mul, zero_mul, map_add,
      hg j, smul_add, sum_add_distrib, smul_sum, smul_smul]
    simp [apply_ite g]
  have hsymm (i j : σ) (Q : MvPolynomial σ R) : C i j • g Q = C j i • g Q := by
    have h := hexp i j Q
    rw [mul_left_comm, hexp j i Q, sum_comm] at h
    refine (add_right_cancel (h.trans ?_)).symm
    congr 1
    refine sum_congr rfl fun k _ ↦ sum_congr rfl fun l _ ↦ ?_
    rw [mul_comm, pderiv_comm]
  refine C.eq_formalGaussian_smul g (fun i P ↦ (hg i P).trans (sum_congr rfl fun j _ ↦ ?_)) P
  conv_lhs => rw [← TauCeti.inv_two_smul_add_self (R := ℚ) (C i j)]
  rw [Algebra.smul_def, Algebra.smul_def, mul_smul, mul_smul, add_smul, add_smul, hsymm j i]

/-- **Linear change of coordinates.** Substituting for the variables the linear forms given by the
rows of `A` changes the covariance `C` into `A C Aᵀ`. The matrix `A` may be rectangular. -/
theorem formalGaussian_aeval_toMvPolynomial (C : Matrix τ τ R) (A : Matrix σ τ R)
    (P : MvPolynomial σ R) :
    C.formalGaussian (aeval A.toMvPolynomial P) = (A * C * Aᵀ).formalGaussian P := by
  have hpow (k : ℕ) : (C.wickContraction ^ k) (aeval A.toMvPolynomial P) =
      aeval A.toMvPolynomial (((A * C * Aᵀ).wickContraction ^ k) P) := by
    simpa only [pow_apply_eq_iterate] using (Function.Semiconj.iterate_right
      (fun P ↦ (C.wickContraction_aeval_toMvPolynomial A P).symm) k P).symm
  have h0 (Q : MvPolynomial σ R) :
      constantCoeff (aeval A.toMvPolynomial Q) = constantCoeff Q := by
    rw [← eval_zero, eval_aeval_toMvPolynomial, mulVec_zero, eval_zero]
  let n := (aeval A.toMvPolynomial P).totalDegree + P.totalDegree + 1
  rw [C.formalGaussian_eq_sum (n := n) (by omega),
    (A * C * Aᵀ).formalGaussian_eq_sum (n := n) (by omega)]
  simp only [hpow, h0]

/-- The formal Gaussian functional is invariant under the reflection `v ↦ -v`. -/
@[simp]
theorem formalGaussian_aeval_neg_X {R : Type*} [CommRing R] [Algebra ℚ R] (C : Matrix σ σ R)
    (P : MvPolynomial σ R) :
    C.formalGaussian (aeval (fun i ↦ -X i) P) = C.formalGaussian P := by
  classical
  have h : (-1 : Matrix σ σ R).toMvPolynomial = fun i ↦ -X i := by
    ext1 i
    simp [toMvPolynomial_eq_sum_smul_X, Matrix.one_apply, ite_smul]
  rw [← h, formalGaussian_aeval_toMvPolynomial]
  simp

/-- Renaming the variables along `f`, which need not be injective, restricts the covariance
along `f`. -/
theorem formalGaussian_rename (C : Matrix τ τ R) (f : σ → τ) (P : MvPolynomial σ R) :
    C.formalGaussian (rename f P) = (C.submatrix f f).formalGaussian P := by
  classical
  have h : rename f P = aeval ((1 : Matrix τ τ R).submatrix f id).toMvPolynomial P := by
    rw [rename_eq_aeval]
    congr 2 with i
    simp [toMvPolynomial_eq_sum_smul_X, Matrix.one_apply, ite_smul]
  have hC : (1 : Matrix τ τ R).submatrix f id * C * ((1 : Matrix τ τ R).submatrix f id)ᵀ =
      C.submatrix f f := by
    ext i j
    simp [Matrix.mul_apply, Matrix.one_apply]
  rw [h, formalGaussian_aeval_toMvPolynomial, hC]

/-- The formal Gaussian functional commutes with a change of coefficients. -/
theorem map_formalGaussian {S : Type*} [CommSemiring S] [Algebra ℚ S] (f : R →+* S)
    (C : Matrix σ σ R) (P : MvPolynomial σ R) :
    f (C.formalGaussian P) = (C.map f).formalGaussian (MvPolynomial.map f P) := by
  have hpow (k : ℕ) : MvPolynomial.map f ((C.wickContraction ^ k) P) =
      ((C.map f).wickContraction ^ k) (MvPolynomial.map f P) := by
    simpa only [pow_apply_eq_iterate] using
      Function.Semiconj.iterate_right (map_wickContraction f C) k P
  have hdeg : (MvPolynomial.map f P).totalDegree ≤ P.totalDegree := totalDegree_map_le f P
  rw [C.formalGaussian_eq_sum (n := P.totalDegree + 1) (by omega),
    (C.map f).formalGaussian_eq_sum (n := P.totalDegree + 1) (by omega)]
  rw [map_sum]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [← hpow, constantCoeff_map, Algebra.smul_def, Algebra.smul_def, map_mul, ← RingHom.comp_apply,
    Subsingleton.elim (f.comp (algebraMap ℚ R)) (algebraMap ℚ S)]

/-- The formal Gaussian functional vanishes on forms of odd degree. -/
theorem _root_.MvPolynomial.IsHomogeneous.formalGaussian_eq_zero_of_odd {P : MvPolynomial σ R}
    {n : ℕ} (hP : P.IsHomogeneous n) (hn : Odd n) (C : Matrix σ σ R) :
    C.formalGaussian P = 0 := by
  rw [C.formalGaussian_eq_sum (n := P.totalDegree + 1) (by omega)]
  refine sum_eq_zero fun k _ ↦ ?_
  by_cases hk : n < 2 * k
  · rw [C.wickContraction_pow_eq_zero (hP.totalDegree_le.trans_lt hk), map_zero, smul_zero]
  · rw [(hP.wickContraction_pow C k).constantCoeff_eq_zero (by grind), smul_zero]

/-- On forms of degree `2 r` only the `r`-th term of the exponential series contributes. -/
theorem _root_.MvPolynomial.IsHomogeneous.formalGaussian_eq_smul_constantCoeff_wickContraction_pow
    {P : MvPolynomial σ R} {r : ℕ} (hP : P.IsHomogeneous (2 * r)) (C : Matrix σ σ R) :
    C.formalGaussian P =
      (2 ^ r * r ! : ℚ)⁻¹ • constantCoeff ((C.wickContraction ^ r) P) := by
  rw [C.formalGaussian_eq_sum (n := r + 1) (by have := hP.totalDegree_le; omega),
    sum_range_succ, sum_eq_zero fun k hk ↦ ?_, zero_add]
  rw [mem_range] at hk
  rw [(hP.wickContraction_pow C k).constantCoeff_eq_zero (by omega), smul_zero]

/-- Scaling the covariance by `c` multiplies the value on forms of degree `2 r` by `c ^ r`. -/
theorem _root_.MvPolynomial.IsHomogeneous.formalGaussian_smul {P : MvPolynomial σ R} {r : ℕ}
    (hP : P.IsHomogeneous (2 * r)) (c : R) (C : Matrix σ σ R) :
    (c • C).formalGaussian P = c ^ r * C.formalGaussian P := by
  rw [hP.formalGaussian_eq_smul_constantCoeff_wickContraction_pow,
    hP.formalGaussian_eq_smul_constantCoeff_wickContraction_pow, wickContraction_smul, smul_pow,
    LinearMap.smul_apply, constantCoeff_smul, smul_eq_mul, mul_smul_comm]

/-- The variables have mean zero. -/
@[simp]
theorem formalGaussian_X (C : Matrix σ σ R) (i : σ) : C.formalGaussian (X i) = 0 :=
  (isHomogeneous_X R i).formalGaussian_eq_zero_of_odd odd_one C

/-- The recursion for the moments of one variable. -/
theorem formalGaussian_X_pow_add_two (C : Matrix σ σ R) (i : σ) (n : ℕ) :
    C.formalGaussian (X i ^ (n + 2)) = (n + 1) * C i i * C.formalGaussian (X i ^ n) := by
  classical
  rw [pow_succ', formalGaussian_X_mul, sum_eq_single i]
  · have hder : pderiv i (X i ^ (n + 1) : MvPolynomial σ R) = (n + 1) • X i ^ n := by simp
    rw [hder, map_nsmul, add_mul, TauCeti.inv_two_smul_add_self, nsmul_eq_mul]
    push_cast
    ring
  · intro j _ hj
    rw [pderiv_pow, pderiv_X_of_ne hj.symm, mul_zero, map_zero, mul_zero, smul_zero]
  · simp

/-- The even moments of a variable: `⟨Xᵢ ^ (2 r)⟩ = (2 r - 1)‼ Cᵢᵢ ^ r`. The odd moments vanish by
`MvPolynomial.IsHomogeneous.formalGaussian_eq_zero_of_odd`. -/
theorem formalGaussian_X_pow_two_mul (C : Matrix σ σ R) (i : σ) (r : ℕ) :
    C.formalGaussian (X i ^ (2 * r)) = (2 * r - 1)‼ * C i i ^ r := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [mul_add, mul_one, formalGaussian_X_pow_add_two, ih,
      show 2 * r + 2 - 1 = 2 * r + 1 by omega, Nat.doubleFactorial_add_one]
    push_cast
    ring

/-- The even moments of a linear form: `⟨(v · X) ^ (2 r)⟩ = (2 r - 1)‼ (vᵀ C v) ^ r`. -/
theorem formalGaussian_sum_smul_X_pow_two_mul (C : Matrix σ σ R) (v : σ → R) (r : ℕ) :
    C.formalGaussian ((∑ i, v i • X i) ^ (2 * r)) = (2 * r - 1)‼ * (v ⬝ᵥ C *ᵥ v) ^ r := by
  have h : (∑ i, v i • X i : MvPolynomial σ R) ^ (2 * r) =
      aeval (replicateRow Unit v).toMvPolynomial (X () ^ (2 * r) : MvPolynomial Unit R) := by
    simp [toMvPolynomial_eq_sum_smul_X]
  have hv : (replicateRow Unit v * C * (replicateRow Unit v)ᵀ) () () = v ⬝ᵥ C *ᵥ v := by
    rw [dotProduct_mulVec]
    simp [Matrix.mul_apply, dotProduct, vecMul]
  rw [h, formalGaussian_aeval_toMvPolynomial, formalGaussian_X_pow_two_mul, hv]

/-- **Direct sums.** For a block diagonal covariance the functional is multiplicative on products of
a polynomial in the first and a polynomial in the second set of variables. -/
theorem formalGaussian_fromBlocks (C₁ : Matrix σ σ R) (C₂ : Matrix τ τ R)
    (P : MvPolynomial σ R) (Q : MvPolynomial τ R) :
    (fromBlocks C₁ 0 0 C₂).formalGaussian (rename Sum.inl P * rename Sum.inr Q) =
      C₁.formalGaussian P * C₂.formalGaussian Q := by
  let g : MvPolynomial σ R →ₗ[R] R := (fromBlocks C₁ 0 0 C₂).formalGaussian ∘ₗ
    LinearMap.mulRight R (rename Sum.inr Q) ∘ₗ (rename Sum.inl).toLinearMap
  have hg (P : MvPolynomial σ R) : g P =
      (fromBlocks C₁ 0 0 C₂).formalGaussian (rename Sum.inl P * rename Sum.inr Q) := by
    simp [g]
  have h1 : g 1 = C₂.formalGaussian Q := by
    have hC : (fromBlocks C₁ 0 0 C₂).submatrix Sum.inr Sum.inr = C₂ := by
      ext i j
      simp
    rw [hg, map_one, one_mul, formalGaussian_rename, hC]
  rw [← hg, ← h1, ← smul_eq_mul]
  refine C₁.eq_formalGaussian_smul g (fun i P ↦ ?_) P
  have hQ (j : σ) : pderiv (Sum.inl j) (rename Sum.inr Q : MvPolynomial (σ ⊕ τ) R) = 0 :=
    pderiv_rename_eq_zero_of_notMem_range (by simp) Q
  rw [hg, map_mul (rename _), rename_X, mul_assoc, formalGaussian_X_mul, Fintype.sum_sum_type]
  simp [hg, hQ, pderiv_rename Sum.inl_injective, mul_comm (rename Sum.inr Q), -smul_add]

/-- **Wick's formula.** For a symmetric covariance `C` the value on a product of variables is the
sum, over the perfect matchings of the factors, of the products of the covariances of the matched
pairs. Factors may repeat, and the sum is empty for an odd number of factors. -/
theorem IsSymm.formalGaussian_prod_X {ι : Type*} [Fintype ι] [DecidableEq ι]
    {C : Matrix σ σ R} (hC : C.IsSymm) (f : ι → σ) :
    C.formalGaussian (∏ a, X (f a)) = ∑ D : TauCeti.PerfectMatching ι, ∏ e ∈ D.edgeFinset,
      Sym2.lift ⟨fun a b ↦ C (f a) (f b), fun a b ↦ hC.apply (f b) (f a)⟩ e := by
  classical
  induction hn : Fintype.card ι using Nat.strong_induction_on generalizing ι with
  | _ n ih =>
    let w : Sym2 ι → R :=
      Sym2.lift ⟨fun a b ↦ C (f a) (f b), fun a b ↦ hC.apply (f b) (f a)⟩
    rcases isEmpty_or_nonempty ι with hι | ⟨⟨a⟩⟩
    · simp
    have hder (j : σ) : pderiv j (∏ b ∈ univ.erase a, X (f b) : MvPolynomial σ R) =
        ∑ b ∈ univ.erase a, if f b = j then ∏ c ∈ (univ.erase a).erase b, X (f c) else 0 := by
      rw [Derivation.leibniz_prod]
      refine sum_congr rfl fun b _ ↦ ?_
      rw [pderiv_X, Pi.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
    rw [← mul_prod_erase _ _ (mem_univ a), hC.formalGaussian_X_mul,
      TauCeti.PerfectMatching.sum_prod_edgeFinset_eq_sum_mul_sum w a]
    simp only [hder, map_sum, mul_sum, apply_ite C.formalGaussian, map_zero, mul_ite, mul_zero]
    rw [sum_comm]
    simp only [sum_ite_eq, mem_univ, ite_true]
    rw [sum_subtype (p := fun b : ι ↦ b ≠ a) (univ.erase a) (by simp)]
    refine sum_congr rfl fun b _ ↦ ?_
    have hcard : Fintype.card {x : ι // x ≠ a ∧ x ≠ b.val} < n :=
      hn ▸ Fintype.card_subtype_lt (x := a) (by simp)
    rw [prod_subtype (p := fun x : ι ↦ x ≠ a ∧ x ≠ b.val) ((univ.erase a).erase b)
      (by simp [and_comm]), ih _ hcard (fun x : {x : ι // x ≠ a ∧ x ≠ b.val} ↦ f x) rfl, mul_sum]
    refine sum_congr rfl fun D _ ↦ congrArg _ (prod_congr rfl fun e _ ↦ ?_)
    induction e using Sym2.inductionOn with
    | _ x y => simp [w]

end FormalGaussian

end Matrix
