/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.PolynomialLaw.BaseChange
public import TauCeti.RingTheory.PolynomialLaw.Kernel

/-!
# Scalar extension of polynomial law kernels

* `PolynomialLaw.baseChange_ker_le_ker_baseChange`: the scalar extension of the kernel of a
  polynomial law is contained in the kernel of the extended law.

## References

* G. Chenevier, *The p-adic analytic space of pseudocharacters of a profinite group and
  pseudorepresentations over arbitrary rings*, arXiv:0809.0415, Lemma 1.18(iii).
-/

public section

open TensorProduct

namespace PolynomialLaw

variable {R S M N : Type*} [CommSemiring R] [CommSemiring S] [Algebra R S]
  [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]

/-- Over any commutative `R`-algebra `S`, the scalar extension of the kernel of `f`
lies in the kernel of the scalar extension of `f`. -/
theorem baseChange_ker_le_ker_baseChange (f : M →ₚₗ[R] N) :
    f.ker.baseChange S ≤ (f.baseChange S).ker := by
  rw [Submodule.baseChange_le_iff_le_comap]
  intro x hx
  rw [Submodule.mem_comap, Submodule.restrictScalars_mem, TensorProduct.mk_apply]
  apply mem_ker.mpr
  intro T _ _ b m
  let : Algebra R T := Algebra.compHom T (algebraMap R S)
  let : IsScalarTower R S T := IsScalarTower.of_algebraMap_eq' rfl
  rw [toFun'_baseChange, toFun'_baseChange, map_add, AlgebraTensorModule.cancelBaseChange_tmul]
  simpa using toFun_add_tmul_of_mem_ker hx T b (AlgebraTensorModule.cancelBaseChange R S T T M m)

end PolynomialLaw
