/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.AdicCompletion.PolynomialCoordinates
public import TauCeti.RingTheory.AdicCompletion.ShiftComparison

/-!
# The two-variable completion counterexample

Write `x` for the first polynomial variable and `t` for the second. With
`t` acting by the backward shift minus `x`, the comparison between
`x`-adic completion and quotienting by `t`-torsion has kernel `R⟦x⟧`.
-/

public section

noncomputable section

open Polynomial Module Finsupp

namespace AdicCompletion

variable (R : Type*) [CommRing R]

/-- Polynomial-linear expansion of the completed coefficient ring. -/
def polynomialEquivOverPolynomial :
    AdicCompletion (Ideal.span {(X : R[X])}) R[X] ≃ₐ[R[X]] PowerSeries R :=
  AlgEquiv.ofCommutes (polynomialEquiv R).toRingEquiv fun p ↦ by
    rw [AlgEquiv.coe_toRingEquiv, algebraMap_apply,
      polynomialEquiv_of]
    simp [PowerSeries.algebraMap_apply']

/-- The kernel of the comparison, parametrized by arbitrary power series. -/
def polynomialShiftComparisonKernelEquiv :
    LinearMap.ker (torsionQuotientComparison
      ((Ideal.span {(X : R[X])}).map (algebraMap R[X] R[X][X]))
      (AEval' (shiftSub (X : R[X]))) X) ≃ₗ[R[X]] PowerSeries R :=
  (shiftComparisonKernelEquiv (x := (X : R[X])) (I := Ideal.span {X}) isRegular_X.left
    (Ideal.subset_span (by simp))).trans (polynomialEquivOverPolynomial R).toLinearEquiv

theorem not_bijective_polynomialShiftComparison [Nontrivial R] :
    ¬ Function.Bijective (torsionQuotientComparison
      ((Ideal.span {(X : R[X])}).map (algebraMap R[X] R[X][X]))
      (AEval' (shiftSub (X : R[X]))) X) :=
  not_bijective_shiftComparison isRegular_X.left
    (Ideal.subset_span (by simp)) (fun h ↦ not_isUnit_X (Ideal.span_singleton_eq_top.mp h))

lemma polynomialCoordinates_map_shiftSub
    (a : AdicCompletion (Ideal.span {(X : R[X])}) (ℕ →₀ R[X])) (i : ℕ) :
    polynomialCoordinates R ℕ (map _ (shiftSub X) a) i =
      polynomialCoordinates R ℕ a (i + 1) - PowerSeries.X * polynomialCoordinates R ℕ a i := by
  simp only [polynomialCoordinates_apply, coordinates_map_shiftSub, map_sub]
  rw [Algebra.smul_def, algebraMap_apply, map_mul, polynomialEquiv_of]
  simp

end AdicCompletion
