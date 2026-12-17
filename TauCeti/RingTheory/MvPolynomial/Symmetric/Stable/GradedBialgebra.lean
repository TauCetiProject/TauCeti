/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.GradedModule.TensorProduct.Basic
public import TauCeti.RingTheory.GradedAlgebra.DirectSum
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.Bialgebra
import TauCeti.RingTheory.GradedAlgebra.TensorProduct
import TauCeti.RingTheory.MvPolynomial.WeightedHomogeneous

/-!
# The symmetric functions as a connected graded bialgebra

The ring `Λ_R` of symmetric functions over a commutative ring `R` is the direct sum of its
homogeneous components `Λⁿ`, and is graded by them, as an internal direct sum of its summands
`DirectSum.summand R (fun n => TauCeti.stableSymmetricSubmodule R n)`. This file shows that the
bialgebra structure of `Λ_R` makes it a connected graded bialgebra for this grading.

## Main results

* `TauCeti.SymmetricFunction.mem_summand_iff_forall_isHomogeneous_specialization`: a symmetric
  function is of degree `n` exactly when all its specializations to finite alphabets are homogeneous
  of degree `n`.
* `TauCeti.SymmetricFunction.isHomogeneous_comul`: the comultiplication preserves degree.
* `TauCeti.SymmetricFunction.algebraMap_summand_zero_surjective`: every symmetric function of
  degree `0` is a scalar.

That the counit vanishes in positive degree is `TauCeti.SymmetricFunction.counit_of_ne_zero`.

## References

* D. Grinberg, V. Reiner, *Hopf algebras in combinatorics*, arXiv:1409.8356v7, Section 2.3.
-/

public section

open DirectSum MvPolynomial

open scoped TensorProduct

namespace TauCeti.SymmetricFunction

/-- **Homogeneity is detected in finite alphabets**: a symmetric function is of degree `n` exactly
when all its specializations to finite alphabets are homogeneous of degree `n`. -/
theorem mem_summand_iff_forall_isHomogeneous_specialization {R : Type*} [CommSemiring R] {n : ℕ}
    {x : SymmetricFunction R} :
    x ∈ summand R (fun k => stableSymmetricSubmodule R k) n ↔
      ∀ d, (specialization R d x).IsHomogeneous n := by
  refine mem_summand.trans ⟨?_, fun h => ⟨x n, ext_specialization fun d => ?_⟩⟩
  · rintro ⟨f, rfl⟩ d
    rw [specialization_of]
    exact (mem_symmetricHomogeneousSubmodule.mp (stableSymmetricProj R n d f).prop).2
  · rw [specialization_of, ← homogeneousComponent_specialization,
      homogeneousComponent_eq_self (h d)]

variable (R : Type*) [CommRing R]

/-- **The comultiplication of the symmetric functions preserves degree**: it sends `Λⁿ` to the sum
of the `Λⁱ ⊗ Λʲ` with `i + j = n`. -/
theorem isHomogeneous_comul :
    LinearMap.IsHomogeneous (Coalgebra.comul (R := R) (A := SymmetricFunction R))
      (summand R fun n => stableSymmetricSubmodule R n)
      ((InternalGrading.ofDecomposition
          (summand R fun n => stableSymmetricSubmodule R n)).tensorProduct
        (InternalGrading.ofDecomposition
          (summand R fun n => stableSymmetricSubmodule R n))).piece 0 := by
  refine LinearMap.isHomogeneous_def.mpr fun n x hx => ?_
  obtain ⟨f, rfl⟩ := mem_summand.mp hx
  have h : Bialgebra.comulAlgHom R (SymmetricFunction R) =
      (aeval fun r => Coalgebra.comul (R := R) (A := SymmetricFunction R)
        (DirectSum.of _ (r + 1) (stableEsymm R (r + 1)))).comp (esymmAlgEquiv R).symm.toAlgHom :=
    algHom_ext fun r => by simp
  rw [← Bialgebra.comulAlgHom_apply, h, add_zero]
  refine (isWeightedHomogeneous_esymmAlgEquiv_symm_of R f).aeval_mem fun r => ?_
  rw [comul_of_stableEsymm]
  refine sum_mem fun p hp => ?_
  rw [← Finset.mem_antidiagonal.mp hp]
  exact InternalGrading.tmul_mem_tensorProduct_ofDecomposition _ _ (of_mem_summand _ _)
    (of_mem_summand _ _)

/-- **The symmetric functions are connected**: every symmetric function of degree `0` is a
scalar. -/
theorem algebraMap_summand_zero_surjective :
    Function.Surjective
      (algebraMap R (summand R (fun n => stableSymmetricSubmodule R n) 0)) := by
  rintro ⟨x, hx⟩
  obtain ⟨f, rfl⟩ := mem_summand.mp hx
  -- In the elementary symmetric functions, `f` is a polynomial of weight `0`, that is a constant.
  have h := (isWeightedHomogeneous_esymmAlgEquiv_symm_of R f).eq_C_coeff_zero fun r => r.succ_pos
  rw [AlgEquiv.symm_apply_eq, ← algebraMap_eq, AlgEquiv.commutes] at h
  exact ⟨_, Subtype.ext ((SetLike.GradeZero.coe_algebraMap _ _).trans h.symm)⟩

end TauCeti.SymmetricFunction
