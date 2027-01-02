/-
Copyright (c) 2027 Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.RingTheory.PolynomialLaw.BaseChange
public import TauCeti.RingTheory.PolynomialLaw.DegreeDecomposition

/-!
# Scalar-valued base change and degrees

A scalar-valued multiplicative polynomial law becomes homogeneous of degree `i` whenever
the new base ring sends its `i`th scalar coefficient to one.
-/

public section

open scoped TensorProduct

namespace PolynomialLaw

universe u

variable {A : Type u} [CommSemiring A] (S : Type*) [CommSemiring S] [Algebra A S]

/-- When scalar extension sends a scalar coefficient to one, the extended multiplicative law
is homogeneous of the corresponding degree. -/
theorem IsMultiplicative.isHomogeneousOfDegree_baseChangeScalar
    {B : Type*} [Semiring B] [Algebra A B] {f : B →ₚₗ[A] A}
    (hf : f.IsMultiplicative) {i : ℕ} (hi : algebraMap A S (f.scalarCoeff i) = 1) :
    (f.baseChangeScalar S).IsHomogeneousOfDegree i := by
  have he : (f.scalarCoeffComponent i).baseChangeScalar S = f.baseChangeScalar S := by
    apply ext_rid_toFun (R := A) S
    intro T _ _ _ _ z
    simp only [rid_toFun_baseChangeScalar, toFun_scalarCoeffComponent, map_mul,
      Algebra.TensorProduct.rid_tmul, Algebra.smul_def, mul_one]
    rw [IsScalarTower.algebraMap_apply A S T, hi, map_one, one_mul]
  rw [← he]
  exact (hf.isHomogeneousOfDegree_scalarCoeffComponent i).baseChangeScalar S

end PolynomialLaw
