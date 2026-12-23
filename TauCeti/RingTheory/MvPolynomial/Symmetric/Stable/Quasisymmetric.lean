/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.GradedAlgebra.DirectSum
public import TauCeti.RingTheory.MvPolynomial.Quasisymmetric.Stable.GradedBialgebra
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.GradedBialgebra
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.Specialization
import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.Homogeneous

/-!
# The specializations of the symmetric functions as maps to quasisymmetric polynomials

The bialgebra `Λ_R` of symmetric functions over a commutative ring `R`, graded by its summands
`Λⁿ`, is a connected graded bialgebra: its comultiplication preserves degree
(`TauCeti.SymmetricFunction.isHomogeneous_comul`) and its elements of degree `0` are the scalars
(`TauCeti.SymmetricFunction.algebraMap_summand_zero_surjective`). Its character `f ↦ f(1)`, the
evaluation at the single value `1`, therefore defines for each `d` an algebra map from `Λ_R` to the
polynomials in `d` variables with quasisymmetric values, `AlgHom.toQuasisymmetricPolynomial`.

For each `d` this map is the specialization `Λ_R → R[x_0, …, x_(d-1)]`, `f ↦ f(x_0, …, x_(d-1))`
(`TauCeti.SymmetricFunction.toQuasisymmetricPolynomial_eval_one`). The proof is by uniqueness,
since the specializations preserve degree and split along the alphabet
(`TauCeti.SymmetricFunction.toConv_specialization_add`).

Assembled over all `d`, these maps form the algebra map `Λ_R → QSym_R` of
`AlgHom.toQuasisymmetricFunction` defined by the character `f ↦ f(1)`, and it is the inclusion
`ι` of the symmetric functions into the quasisymmetric functions
(`TauCeti.SymmetricFunction.toQuasisymmetricFunction_eval_one`), also as a morphism of bialgebras
(`TauCeti.SymmetricFunction.toQuasisymmetricFunctionBialgHom_eval_one`).
The inclusion `ι` also commutes with the evaluations at finite families
(`TauCeti.SymmetricFunction.eval_toQuasisymmetricFunction`).

## References

* M. Aguiar, N. Bergeron, F. Sottile, *Combinatorial Hopf algebras and generalized Dehn–Sommerville
  relations*, Compos. Math. 142 (2006), Section 4.
* D. Grinberg, V. Reiner, *Hopf algebras in combinatorics*, arXiv:1409.8356v7, Section 7.1.
-/

public section

open DirectSum MvPolynomial WithConv

namespace TauCeti.SymmetricFunction

/-- **`ι` commutes with the evaluations**: evaluating the quasisymmetric function defined by a
symmetric function at a finite family `a` is evaluating the symmetric function at `a`. -/
@[simp]
theorem eval_toQuasisymmetricFunction {R A : Type*} [CommSemiring R] [CommSemiring A]
    [Algebra R A] {d : ℕ} (a : Fin d → A) (x : SymmetricFunction R) :
    QuasisymmetricFunction.eval R a (toQuasisymmetricFunction R x) = eval R a x := by
  rw [QuasisymmetricFunction.eval_apply, specialization_toQuasisymmetricFunction, eval_apply]

variable (R : Type*) [CommRing R]

/-- **The quasisymmetric polynomials attached to the character `f ↦ f(1)` of the symmetric
functions are the specializations**: the algebra map `Λ_R → R[x_0, …, x_(d-1)]` defined by the
evaluation at the single value `1` is `f ↦ f(x_0, …, x_(d-1))`. -/
theorem toQuasisymmetricPolynomial_eval_one (d : ℕ) :
    (eval R (1 : Fin 1 → R)).toQuasisymmetricPolynomial
      (summand R fun n => stableSymmetricSubmodule R n) d = specialization R d := by
  refine ((eval R (1 : Fin 1 → R)).eq_toQuasisymmetricPolynomial (isHomogeneous_comul R)
    (algebraMap_summand_zero_surjective R) (specialization R) (fun d n x hx => ?_)
    (fun d => toConv_specialization_add R d 1) (fun x => (eval_apply _ x).symm) d).symm
  exact mem_summand_iff_forall_isHomogeneous_specialization.mp hx d

/-- **The map to the quasisymmetric functions attached to the character `f ↦ f(1)` of the
symmetric functions is the inclusion `ι : Λ_R → QSym_R`.** -/
theorem toQuasisymmetricFunction_eval_one :
    (eval R (1 : Fin 1 → R)).toQuasisymmetricFunction (isHomogeneous_comul R)
      (algebraMap_summand_zero_surjective R) = toQuasisymmetricFunction R :=
  AlgHom.ext fun x => QuasisymmetricFunction.ext_specialization fun d => by
    rw [AlgHom.specialization_toQuasisymmetricFunction, toQuasisymmetricPolynomial_eval_one,
      specialization_toQuasisymmetricFunction]

/-- **The morphism of bialgebras `Λ_R → QSym_R` attached to the character `f ↦ f(1)` of the
symmetric functions is the inclusion `ι`.** -/
theorem toQuasisymmetricFunctionBialgHom_eval_one :
    (eval R (1 : Fin 1 → R)).toQuasisymmetricFunctionBialgHom (isHomogeneous_comul R)
      (algebraMap_summand_zero_surjective R) = toQuasisymmetricFunctionBialgHom R :=
  BialgHom.coe_toAlgHom_injective (by
    rw [AlgHom.toQuasisymmetricFunctionBialgHom_toAlgHom, toQuasisymmetricFunction_eval_one,
      toQuasisymmetricFunctionBialgHom_toAlgHom])

end TauCeti.SymmetricFunction
