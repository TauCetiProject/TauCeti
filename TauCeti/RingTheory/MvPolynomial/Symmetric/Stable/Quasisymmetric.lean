/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.GradedAlgebra.DirectSum
public import TauCeti.RingTheory.MvPolynomial.Quasisymmetric.GradedBialgebra
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.Specialization
import TauCeti.RingTheory.GradedAlgebra.TensorProduct

/-!
# The symmetric functions as a connected graded bialgebra with a character

The bialgebra `Λ_R` of symmetric functions over a commutative ring `R`, graded by its summands
`Λⁿ`, is a connected graded bialgebra: its comultiplication preserves degree
(`TauCeti.SymmetricFunction.isHomogeneous_comul`) and its elements of degree `0` are the scalars
(`TauCeti.SymmetricFunction.algebraMap_summand_zero_surjective`). Its character `f ↦ f(1)`, the
evaluation at the single value `1`, therefore defines a family of maps from `Λ_R` to the
quasisymmetric polynomials in `d` variables, `AlgHom.toQuasisymmetricPolynomial`.

These maps are the specializations `f ↦ f(x_0, …, x_(d-1))`
(`TauCeti.SymmetricFunction.toQuasisymmetricPolynomial_eval_one`): the map from the symmetric to the
quasisymmetric functions attached to this character is the inclusion. The proof is by uniqueness,
since the specializations preserve degree and split along the alphabet
(`TauCeti.SymmetricFunction.toConv_specialization_add`).

## References

* M. Aguiar, N. Bergeron, F. Sottile, *Combinatorial Hopf algebras and generalized Dehn–Sommerville
  relations*, Compos. Math. 142 (2006), Section 4.
* D. Grinberg, V. Reiner, *Hopf algebras in combinatorics*, arXiv:1409.8356v7, Section 7.1.
-/

public section

open DirectSum MvPolynomial WithConv

open scoped TensorProduct

namespace TauCeti.SymmetricFunction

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

/-- **The specializations split along the alphabet**: the specialization to `d + e` variables is the
convolution product of the specializations to the first `d` and to the last `e` variables. -/
theorem toConv_specialization_add (d e : ℕ) :
    toConv (specialization R (d + e)) =
      toConv ((rename (Fin.castAdd e)).comp (specialization R d)) *
        toConv ((rename (Fin.natAdd d)).comp (specialization R e)) := by
  have h {k l : ℕ} (g : Fin k → Fin l) :
      (rename g).comp (specialization R k) = eval R (X ∘ g : Fin k → MvPolynomial (Fin l) R) := by
    refine AlgHom.ext fun x => ?_
    rw [AlgHom.comp_apply, eval_apply, rename_eq_aeval]
  rw [h, h, toConv_eval_mul_toConv_eval]
  congr 1
  refine AlgHom.ext fun x => ?_
  rw [eval_apply, show Fin.append (X ∘ Fin.castAdd e) (X ∘ Fin.natAdd d) = X from
    Fin.append_castAdd_natAdd, aeval_X_left_apply]

/-- **The quasisymmetric polynomials attached to the character `f ↦ f(1)` of the symmetric
functions are the specializations**: the algebra map `Λ_R → R[x_0, …, x_(d-1)]` defined by the
evaluation at the single value `1` is `f ↦ f(x_0, …, x_(d-1))`. -/
theorem toQuasisymmetricPolynomial_eval_one (d : ℕ) :
    (eval R (1 : Fin 1 → R)).toQuasisymmetricPolynomial
      (summand R fun n => stableSymmetricSubmodule R n) d = specialization R d := by
  refine ((eval R (1 : Fin 1 → R)).eq_toQuasisymmetricPolynomial (isHomogeneous_comul R)
    (algebraMap_summand_zero_surjective R) (specialization R) (fun d n x hx => ?_)
    (fun d => toConv_specialization_add R d 1) (fun x => (eval_apply _ x).symm) d).symm
  obtain ⟨f, rfl⟩ := mem_summand.mp hx
  rw [specialization_of]
  exact (mem_symmetricHomogeneousSubmodule.mp (stableSymmetricProj R n d f).property).2

end TauCeti.SymmetricFunction
