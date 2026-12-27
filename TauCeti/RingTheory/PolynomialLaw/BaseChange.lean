/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.PolynomialLaw.Multiplicative
public import Mathlib.LinearAlgebra.TensorProduct.Tower
import TauCeti.Algebra.TensorProduct.BaseChange
import TauCeti.LinearAlgebra.TensorProduct.ScalarExtension

/-!
# Scalar extension of polynomial laws

For a commutative `R`-algebra `S` and a polynomial law `f : M →ₚₗ[R] N`, the *scalar extension*
`f.baseChange S : S ⊗[R] M →ₚₗ[S] S ⊗[R] N` is the polynomial law over `S` whose value on
`T ⊗[S] (S ⊗[R] M)`, for a commutative `S`-algebra `T`, is the value of `f` on `T ⊗[R] M`,
transported along the cancellation isomorphisms `T ⊗[S] (S ⊗[R] -) ≃ T ⊗[R] -`
(`TensorProduct.AlgebraTensorModule.cancelBaseChange`). Its ground map is the scalar extension
`f.toFun S` of `f`, and it is homogeneous, or multiplicative, whenever `f` is. Scalar extension
of the law of a determinant is how a determinant over `R` becomes a determinant over `S`.

## Main declarations

* `PolynomialLaw.baseChange S f`: the scalar extension of `f` to `S`.
* `PolynomialLaw.toFun_baseChange`: after scalar extension to a commutative `S`-algebra `T` in
  any universe, with a compatible `R`-algebra structure, `f.baseChange S` is `f` on `T ⊗[R] M`,
  read through the cancellation isomorphisms; `PolynomialLaw.toFun'_baseChange` is its form in
  the universe of `S`.
* `PolynomialLaw.ground_baseChange`: the ground map of `f.baseChange S` is the scalar extension
  `f.toFun S` of `f`.
* `PolynomialLaw.IsHomogeneousOfDegree.baseChange`, `PolynomialLaw.IsMultiplicative.baseChange`:
  scalar extension preserves homogeneity of a given degree and multiplicativity.

## References

* [N. Roby, *Lois polynômes et lois formelles en théorie des modules* (1963),
  Chapitre I][Roby-1963]
-/

public section

noncomputable section

universe u v

open TensorProduct

namespace PolynomialLaw

variable {R : Type u} [CommSemiring R] (S : Type v) [CommSemiring S] [Algebra R S]

section Module

variable {M N : Type*} [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]

/-- Tensor cancellation `T ⊗[S] (S ⊗[R] P) ≃ T ⊗[R] P` is natural in the commutative
`S`-algebra `T`. -/
private theorem cancelBaseChange_rTensor_algHom {P : Type*} [AddCommMonoid P] [Module R P]
    {T T' : Type*} [CommSemiring T] [Algebra R T] [Algebra S T] [IsScalarTower R S T]
    [CommSemiring T'] [Algebra R T'] [Algebra S T'] [IsScalarTower R S T'] (φ : T →ₐ[S] T')
    (z : T ⊗[S] (S ⊗[R] P)) :
    AlgebraTensorModule.cancelBaseChange R S T' T' P (φ.toLinearMap.rTensor (S ⊗[R] P) z) =
      (φ.restrictScalars R).toLinearMap.rTensor P
        (AlgebraTensorModule.cancelBaseChange R S T T P z) := by
  induction z using TensorProduct.inductionOn with
  | add z w hz hw => simp only [map_add, hz, hw]
  | tmul t y =>
    induction y using TensorProduct.inductionOn with
    | add y y' hy hy' => simp only [tmul_add, map_add, hy, hy']
    | tmul s p => simp

/-- The value of `f` on `T ⊗[R] M` read on `T ⊗[S] (S ⊗[R] M)` through the cancellation
isomorphisms is natural in the commutative `S`-algebra `T`. -/
private theorem rTensor_cancelBaseChange_symm_toFun (f : M →ₚₗ[R] N) {T T' : Type*}
    [CommSemiring T] [Algebra R T] [Algebra S T] [IsScalarTower R S T] [CommSemiring T']
    [Algebra R T'] [Algebra S T'] [IsScalarTower R S T'] (φ : T →ₐ[S] T')
    (x : T ⊗[S] (S ⊗[R] M)) :
    φ.toLinearMap.rTensor (S ⊗[R] N) ((AlgebraTensorModule.cancelBaseChange R S T T N).symm
        (f.toFun T (AlgebraTensorModule.cancelBaseChange R S T T M x))) =
      (AlgebraTensorModule.cancelBaseChange R S T' T' N).symm
        (f.toFun T' (AlgebraTensorModule.cancelBaseChange R S T' T' M
          (φ.toLinearMap.rTensor (S ⊗[R] M) x))) := by
  rw [LinearEquiv.eq_symm_apply, cancelBaseChange_rTensor_algHom,
    cancelBaseChange_rTensor_algHom, LinearEquiv.apply_symm_apply]
  exact isCompat_apply f (φ.restrictScalars R) _

/-- The scalar extension `S ⊗[R] M →ₚₗ[S] S ⊗[R] N` of a polynomial law `f : M →ₚₗ[R] N` to a
commutative `R`-algebra `S`. After scalar extension to a commutative `S`-algebra `T` it is `f`
on `T ⊗[R] M`, read through the cancellation isomorphisms `T ⊗[S] (S ⊗[R] -) ≃ T ⊗[R] -`
(`PolynomialLaw.toFun_baseChange`). -/
def baseChange (f : M →ₚₗ[R] N) : S ⊗[R] M →ₚₗ[S] S ⊗[R] N where
  toFun' T _ _ x :=
    letI : Algebra R T := Algebra.compHom T (algebraMap R S)
    haveI : IsScalarTower R S T := IsScalarTower.of_algebraMap_eq' rfl
    (AlgebraTensorModule.cancelBaseChange R S T T N).symm
      (f.toFun T (AlgebraTensorModule.cancelBaseChange R S T T M x))
  isCompat' {T} _ _ {T'} _ _ φ := by
    let : Algebra R T := Algebra.compHom T (algebraMap R S)
    have : IsScalarTower R S T := IsScalarTower.of_algebraMap_eq' rfl
    let : Algebra R T' := Algebra.compHom T' (algebraMap R S)
    have : IsScalarTower R S T' := IsScalarTower.of_algebraMap_eq' rfl
    exact funext fun x ↦ rTensor_cancelBaseChange_symm_toFun S f φ x

variable {S}

/-- After scalar extension to a commutative `S`-algebra `T` in any universe, with a compatible
`R`-algebra structure, the scalar extension of `f` is `f` on `T ⊗[R] M`, read through the
cancellation isomorphisms. -/
theorem toFun_baseChange (f : M →ₚₗ[R] N) {T : Type*} [CommSemiring T] [Algebra R T]
    [Algebra S T] [IsScalarTower R S T] (x : T ⊗[S] (S ⊗[R] M)) :
    (f.baseChange S).toFun T x = (AlgebraTensorModule.cancelBaseChange R S T T N).symm
      (f.toFun T (AlgebraTensorModule.cancelBaseChange R S T T M x)) := by
  obtain ⟨n, ψ, p, rfl⟩ := exists_lift x
  let : Algebra R (MvPolynomial (Fin n) S) := Algebra.compHom _ (algebraMap R S)
  have : IsScalarTower R S (MvPolynomial (Fin n) S) := IsScalarTower.of_algebraMap_eq' rfl
  rw [← isCompat_apply, ← toFun'_eq_toFun]
  exact rTensor_cancelBaseChange_symm_toFun S f ψ p

/-- The form of `PolynomialLaw.toFun_baseChange` for a commutative `S`-algebra `T` in the
universe of `S`. -/
theorem toFun'_baseChange (f : M →ₚₗ[R] N) {T : Type v} [CommSemiring T] [Algebra R T]
    [Algebra S T] [IsScalarTower R S T] (x : T ⊗[S] (S ⊗[R] M)) :
    (f.baseChange S).toFun' T x = (AlgebraTensorModule.cancelBaseChange R S T T N).symm
      (f.toFun T (AlgebraTensorModule.cancelBaseChange R S T T M x)) := by
  rw [toFun'_eq_toFun, toFun_baseChange]

/-- The ground map of the scalar extension of `f` to `S` is the scalar extension `f.toFun S`. -/
@[simp]
theorem ground_baseChange (f : M →ₚₗ[R] N) : (f.baseChange S).ground = f.toFun S := by
  ext x
  rw [ground_apply, toFun'_baseChange, AlgebraTensorModule.cancelBaseChange_self_eq_lid,
    AlgebraTensorModule.cancelBaseChange_self_eq_lid, lid_tmul, LinearEquiv.apply_symm_apply]
  exact congrArg (f.toFun S) (_root_.one_smul S x)

/-- Scalar extension preserves homogeneity of a given degree. -/
theorem IsHomogeneousOfDegree.baseChange {n : ℕ} {f : M →ₚₗ[R] N}
    (hf : f.IsHomogeneousOfDegree n) : (f.baseChange S).IsHomogeneousOfDegree n :=
  isHomogeneousOfDegree_iff.mpr fun T _ _ t x ↦ by
    let : Algebra R T := Algebra.compHom T (algebraMap R S)
    have : IsScalarTower R S T := IsScalarTower.of_algebraMap_eq' rfl
    rw [toFun'_baseChange, toFun'_baseChange, map_smul, hf.toFun_smul, map_smul]

end Module

section Algebra

variable {A B : Type*} [Semiring A] [Algebra R A] [Semiring B] [Algebra R B]

/-- Scalar extension preserves multiplicativity: the cancellation isomorphisms are algebra
isomorphisms (`TauCeti.Algebra.TensorProduct.baseChangeTowerAlgEquiv`). -/
theorem IsMultiplicative.baseChange {f : A →ₚₗ[R] B} (hf : f.IsMultiplicative) :
    (f.baseChange S).IsMultiplicative := by
  have key {T : Type v} [CommSemiring T] [Algebra R T] [Algebra S T] [IsScalarTower R S T]
      (x : T ⊗[S] (S ⊗[R] A)) : (f.baseChange S).toFun' T x =
        (TauCeti.Algebra.TensorProduct.baseChangeTowerAlgEquiv R S B T).symm
          (f.toFun T (TauCeti.Algebra.TensorProduct.baseChangeTowerAlgEquiv R S A T x)) := by
    rw [toFun'_baseChange,
      ← TauCeti.Algebra.TensorProduct.baseChangeTowerAlgEquiv_toLinearEquiv R S A T,
      ← TauCeti.Algebra.TensorProduct.baseChangeTowerAlgEquiv_toLinearEquiv R S B T,
      AlgEquiv.toLinearEquiv_apply, ← AlgEquiv.toLinearEquiv_symm, AlgEquiv.toLinearEquiv_apply]
  refine
    { toFun'_one T _ _ := ?_
      toFun'_mul {T} _ _ x y := ?_ }
  · let : Algebra R T := Algebra.compHom T (algebraMap R S)
    have : IsScalarTower R S T := IsScalarTower.of_algebraMap_eq' rfl
    rw [key, map_one, hf.toFun_one, map_one]
  · let : Algebra R T := Algebra.compHom T (algebraMap R S)
    have : IsScalarTower R S T := IsScalarTower.of_algebraMap_eq' rfl
    rw [key, key, key, map_mul, hf.toFun_mul, map_mul]

end Algebra

end PolynomialLaw
