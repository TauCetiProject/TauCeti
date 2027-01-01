/-
Copyright (c) 2027 Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.RingTheory.PolynomialLaw.BaseChange
public import TauCeti.RingTheory.PolynomialLaw.DegreeDecomposition
public import TauCeti.RingTheory.PolynomialLaw.Mul

/-!
# Scalar-valued base change and degrees

A multiplicative polynomial law becomes homogeneous of degree `i` whenever
the new base ring sends its `i`th scalar coefficient to one.
-/

public section

open scoped TensorProduct

namespace PolynomialLaw

universe u

variable {A : Type u} [CommSemiring A] (S : Type*) [CommSemiring S] [Algebra A S]

/-- Scalar-valued base change commutes with the pointwise product of laws. -/
theorem baseChangeScalar_mul {M : Type*} [AddCommMonoid M] [Module A M]
    (f g : M →ₚₗ[A] A) :
    (f * g).baseChangeScalar S = f.baseChangeScalar S * g.baseChangeScalar S := by
  ext T _ _ z
  let : Algebra A T := Algebra.compHom T (algebraMap A S)
  have : IsScalarTower A S T := IsScalarTower.of_algebraMap_eq' rfl
  simp only [toFun'_eq_toFun]
  apply (Algebra.TensorProduct.rid S S T).injective
  simp only [mul_toFun, map_mul, rid_toFun_baseChangeScalar]

/-- When scalar extension sends a scalar coefficient to one, the extended multiplicative law
is homogeneous of the corresponding degree. -/
theorem IsMultiplicative.isHomogeneousOfDegree_baseChangeScalar
    {B : Type*} [Semiring B] [Algebra A B] {f : B →ₚₗ[A] A}
    (hf : f.IsMultiplicative) {i : ℕ} (hi : algebraMap A S (f.scalarCoeff i) = 1) :
    (f.baseChangeScalar S).IsHomogeneousOfDegree i := by
  have he : (f.scalarCoeffComponent i).baseChangeScalar S = f.baseChangeScalar S := by
    ext T _ _ z
    let : Algebra A T := Algebra.compHom T (algebraMap A S)
    have : IsScalarTower A S T := IsScalarTower.of_algebraMap_eq' rfl
    simp only [toFun'_eq_toFun]
    apply (Algebra.TensorProduct.rid S S T).injective
    simp only [rid_toFun_baseChangeScalar, toFun_scalarCoeffComponent, map_mul,
      Algebra.TensorProduct.rid_tmul, Algebra.smul_def, mul_one]
    rw [IsScalarTower.algebraMap_apply A S T, hi, map_one, one_mul]
  rw [← he]
  exact (hf.isHomogeneousOfDegree_scalarCoeffComponent i).baseChangeScalar S

end PolynomialLaw
