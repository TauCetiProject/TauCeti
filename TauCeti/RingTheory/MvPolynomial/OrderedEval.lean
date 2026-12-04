/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.MvPolynomial.Basic
public import Mathlib.Algebra.BigOperators.Fin

/-!
# Ordered evaluation of polynomials in a noncommutative algebra

A polynomial in finitely many numbered variables has a canonical linear evaluation in any
algebra: evaluate each monomial with the variables in increasing order. This is useful for
writing polynomial relations in a free associative algebra, before imposing commutation of
its generators. It agrees with ordinary evaluation in commutative algebras, but is only a
linear map in general.

The two-variable map `TauCeti.orderedEval` in
`TauCeti.RingTheory.MvPolynomial.AffineStar` orders the variables in the reverse direction;
here the increasing-index convention also handles relation polynomials in three variables.
-/

public section

namespace MvPolynomial

variable {R B C : Type*} [CommSemiring R] [Semiring B] [Algebra R B]
  [Semiring C] [Algebra R C] {m : ℕ}

/-- Linear evaluation with each monomial ordered by increasing variable index. -/
noncomputable def orderedEval (x : Fin m → B) : MvPolynomial (Fin m) R →ₗ[R] B :=
  (basisMonomials (Fin m) R).constr R fun d => (List.ofFn fun i => x i ^ d i).prod

/-- Ordered evaluation sends a monomial to its coefficient times the ordered product. -/
@[simp]
theorem orderedEval_monomial (x : Fin m → B) (d : Fin m →₀ ℕ) (r : R) :
    orderedEval x (monomial d r) = r • (List.ofFn fun i => x i ^ d i).prod := by
  have hm : monomial d r = r • monomial d (1 : R) := by
    simp only [smul_monomial, smul_eq_mul, mul_one]
  rw [hm, map_smul]
  exact congrArg (r • ·) ((basisMonomials (Fin m) R).constr_basis R _ d)

@[simp]
theorem orderedEval_C (x : Fin m → B) (r : R) :
    orderedEval x (MvPolynomial.C r) = algebraMap R B r := by
  rw [C_apply, orderedEval_monomial]
  simp [Algebra.smul_def]

@[simp]
theorem orderedEval_one (x : Fin m → B) :
    orderedEval x (1 : MvPolynomial (Fin m) R) = 1 := by
  simpa using orderedEval_C (R := R) x 1

/-- Ordered evaluation sends a pure variable power to the same power in the target. -/
@[simp]
theorem orderedEval_X_pow (x : Fin m → B) (i : Fin m) (a : ℕ) :
    orderedEval x (X i ^ a : MvPolynomial (Fin m) R) = x i ^ a := by
  rw [X_pow_eq_monomial, orderedEval_monomial, one_smul, List.ofFn_eq_map]
  rw [List.prod_map_eq_pow_single i _ (by
    intro j hj _
    simp [hj])]
  simp

@[simp]
theorem orderedEval_X (x : Fin m → B) (i : Fin m) :
    orderedEval x (X i : MvPolynomial (Fin m) R) = x i := by
  simpa using orderedEval_X_pow (R := R) x i 1

/-- Ordered evaluation is natural under algebra homomorphisms of the target. -/
theorem _root_.AlgHom.map_orderedEval (f : B →ₐ[R] C) (x : Fin m → B)
    (p : MvPolynomial (Fin m) R) :
    f (orderedEval x p) = orderedEval (f ∘ x) p := by
  have h : f.toLinearMap.comp (orderedEval x) = orderedEval (f ∘ x) := by
    apply (basisMonomials (Fin m) R).ext
    intro d
    simp [coe_basisMonomials, map_list_prod, List.map_ofFn, Function.comp_def]
  exact DFunLike.congr_fun h p

/-- In a commutative algebra, ordered evaluation is ordinary polynomial evaluation. -/
theorem orderedEval_eq_aeval {D : Type*} [CommSemiring D] [Algebra R D]
    (x : Fin m → D) (p : MvPolynomial (Fin m) R) :
    orderedEval x p = aeval x p := by
  have h : orderedEval (R := R) x = (aeval x).toLinearMap := by
    apply (basisMonomials (Fin m) R).ext
    intro d
    simp [coe_basisMonomials, aeval_monomial, Fin.prod_ofFn, Finsupp.prod_fintype, Algebra.smul_def]
  exact DFunLike.congr_fun h p

end MvPolynomial
