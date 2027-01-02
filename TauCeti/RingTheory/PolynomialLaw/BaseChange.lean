/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.PolynomialLaw.Multiplicative
public import TauCeti.RingTheory.PolynomialLaw.Mul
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
with the codomain identified with the new base ring gives `D.toLaw.baseChangeScalar S`,
the law of `Determinant.baseChange`.

## Main declarations

* `PolynomialLaw.baseChange S f`: the scalar extension of `f` to `S`.
* `PolynomialLaw.toFun_baseChange`: after scalar extension to a commutative `S`-algebra `T` in
  any universe, with a compatible `R`-algebra structure, `f.baseChange S` is `f` on `T ⊗[R] M`,
  read through the cancellation isomorphisms; `PolynomialLaw.toFun'_baseChange` is its form in
  the universe of `S`.
* `PolynomialLaw.ground_baseChange`: the ground map of `f.baseChange S` is the scalar extension
  `f.toFun S` of `f`.
* `PolynomialLaw.baseChange_comp`, `LinearMap.toPolynomialLaw_baseChange`: scalar extension
  commutes with composition, and the scalar extension of the law of a linear map `u` is the law
  of `u.baseChange S`; `PolynomialLaw.baseChange_id` is the identity case.
* `PolynomialLaw.baseChange_zero`, `PolynomialLaw.baseChange_add`,
  `PolynomialLaw.baseChange_smul`: scalar extension is compatible with the `R`-module structure
  on polynomial laws, `r` acting through `algebraMap R S r`.
* `PolynomialLaw.baseChange_baseChange`: scalar extension in two steps `R → S → T` is scalar
  extension to `T`, under `T ⊗[S] (S ⊗[R] -) ≃ T ⊗[R] -`.
* `PolynomialLaw.IsHomogeneousOfDegree.baseChange`, `PolynomialLaw.IsMultiplicative.baseChange`:
  scalar extension preserves homogeneity of a given degree and multiplicativity.

* `PolynomialLaw.baseChangeScalar`: scalar extension of an `R`-valued law, with its codomain
  identified with `S` via the tensor right unitor.
* `PolynomialLaw.rid_toFun_baseChangeScalar`, `PolynomialLaw.ground_baseChangeScalar`:
  evaluation after further scalar extension and at the new base ring, respectively.
* `PolynomialLaw.IsHomogeneousOfDegree.baseChangeScalar`,
  `PolynomialLaw.IsMultiplicative.baseChangeScalar`: preservation of homogeneous degree
  and multiplicativity for scalar-valued laws.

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
  rw [LinearEquiv.eq_symm_apply, AlgebraTensorModule.cancelBaseChange_rTensor_algHom,
    AlgebraTensorModule.cancelBaseChange_rTensor_algHom, LinearEquiv.apply_symm_apply]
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
@[simp]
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
@[simp]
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

/-- Scalar extension commutes with composition of polynomial laws. -/
@[simp]
theorem baseChange_comp {P : Type*} [AddCommMonoid P] [Module R P] (g : N →ₚₗ[R] P)
    (f : M →ₚₗ[R] N) : (g.comp f).baseChange S = (g.baseChange S).comp (f.baseChange S) := by
  ext T _ _ x
  let : Algebra R T := Algebra.compHom T (algebraMap R S)
  have : IsScalarTower R S T := IsScalarTower.of_algebraMap_eq' rfl
  rw [comp_toFun', Function.comp_apply, toFun'_baseChange, toFun'_baseChange, toFun'_baseChange,
    toFun_comp_apply, LinearEquiv.apply_symm_apply]

/-- The scalar extension of the zero polynomial law is zero. -/
@[simp]
theorem baseChange_zero : (0 : M →ₚₗ[R] N).baseChange S = 0 := by
  ext T _ _ x
  let : Algebra R T := Algebra.compHom T (algebraMap R S)
  have : IsScalarTower R S T := IsScalarTower.of_algebraMap_eq' rfl
  rw [toFun'_baseChange, toFun_zero, Pi.zero_apply, map_zero, zero_def, Pi.zero_apply]

/-- Scalar extension of polynomial laws is additive. -/
@[simp]
theorem baseChange_add (f g : M →ₚₗ[R] N) :
    (f + g).baseChange S = f.baseChange S + g.baseChange S := by
  ext T _ _ x
  let : Algebra R T := Algebra.compHom T (algebraMap R S)
  have : IsScalarTower R S T := IsScalarTower.of_algebraMap_eq' rfl
  rw [toFun'_baseChange, toFun_add_apply, map_add, add_def_apply, toFun'_baseChange,
    toFun'_baseChange]

/-- The scalar extension of `r • f` is `algebraMap R S r • f.baseChange S`. -/
@[simp]
theorem baseChange_smul (r : R) (f : M →ₚₗ[R] N) :
    (r • f).baseChange S = algebraMap R S r • f.baseChange S := by
  ext T _ _ x
  let : Algebra R T := Algebra.compHom T (algebraMap R S)
  have : IsScalarTower R S T := IsScalarTower.of_algebraMap_eq' rfl
  rw [toFun'_baseChange, toFun_smul, Pi.smul_apply, smul_def_apply, toFun'_baseChange,
    algebraMap_smul, ← algebraMap_smul T r, map_smul, algebraMap_smul]

/-- The scalar extension of the polynomial law of a linear map `u` is the polynomial law of the
scalar extension `u.baseChange S` of `u`. -/
@[simp]
theorem _root_.LinearMap.toPolynomialLaw_baseChange (u : M →ₗ[R] N) :
    u.toPolynomialLaw.baseChange S = (u.baseChange S).toPolynomialLaw := by
  ext T _ _ x
  let : Algebra R T := Algebra.compHom T (algebraMap R S)
  have : IsScalarTower R S T := IsScalarTower.of_algebraMap_eq' rfl
  rw [toFun'_baseChange, LinearMap.toPolynomialLaw_toFun, LinearMap.toPolynomialLaw_toFun',
    LinearEquiv.symm_apply_eq]
  induction x using TensorProduct.inductionOn with
  | add y z hy hz => simp only [map_add, hy, hz]
  | tmul t y =>
    induction y using TensorProduct.inductionOn with
    | add y z hy hz => simp only [tmul_add, map_add, hy, hz]
    | tmul s m => simp

/-- The scalar extension of the identity polynomial law is the identity. -/
@[simp]
theorem baseChange_id : (PolynomialLaw.id : M →ₚₗ[R] M).baseChange S = PolynomialLaw.id := by
  rw [← LinearMap.toPolynomialLaw_id, LinearMap.toPolynomialLaw_baseChange, LinearMap.baseChange_id,
    LinearMap.toPolynomialLaw_id]

/-- Scalar extension in two steps `R → S → T` is scalar extension to `T`, read through the
cancellation isomorphisms `T ⊗[S] (S ⊗[R] -) ≃ T ⊗[R] -`. -/
theorem baseChange_baseChange (f : M →ₚₗ[R] N) (T : Type*) [CommSemiring T] [Algebra R T]
    [Algebra S T] [IsScalarTower R S T] :
    (f.baseChange S).baseChange T =
      (AlgebraTensorModule.cancelBaseChange R S T T N).symm.toLinearMap.toPolynomialLaw.comp
        ((f.baseChange T).comp
          (AlgebraTensorModule.cancelBaseChange R S T T M).toLinearMap.toPolynomialLaw) := by
  ext U _ _ x
  let : Algebra S U := Algebra.compHom U (algebraMap S T)
  let : Algebra R U := Algebra.compHom U (algebraMap R T)
  have : IsScalarTower S T U := IsScalarTower.of_algebraMap_eq' rfl
  have : IsScalarTower R T U := IsScalarTower.of_algebraMap_eq' rfl
  have : IsScalarTower R S U := IsScalarTower.of_algebraMap_eq fun a ↦
    congrArg (algebraMap T U) (IsScalarTower.algebraMap_apply R S T a)
  -- On the output side, the two-step cancellation inverse is the one-step one followed by
  -- undoing the inner cancellation under `U ⊗[T] -`.
  have hN (y : U ⊗[R] N) :
      (AlgebraTensorModule.cancelBaseChange S T U U (S ⊗[R] N)).symm
          ((AlgebraTensorModule.cancelBaseChange R S U U N).symm y) =
        (AlgebraTensorModule.cancelBaseChange R S T T N).symm.toLinearMap.baseChange U
          ((AlgebraTensorModule.cancelBaseChange R T U U N).symm y) := by
    rw [LinearEquiv.symm_apply_eq, LinearEquiv.symm_apply_eq,
      AlgebraTensorModule.cancelBaseChange_cancelBaseChange]
    simp [← LinearMap.comp_apply, ← LinearMap.baseChange_comp]
  simp only [toFun'_baseChange, toFun_baseChange, comp_toFun', Function.comp_apply,
    LinearMap.toPolynomialLaw_toFun']
  rw [AlgebraTensorModule.cancelBaseChange_cancelBaseChange, hN]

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

section Scalar

variable {M : Type*} [AddCommMonoid M] [Module R M]

/-- Scalar extension of a scalar-valued polynomial law, with its codomain identified
with the new base ring. -/
def baseChangeScalar (f : M →ₚₗ[R] R) : (S ⊗[R] M) →ₚₗ[S] S :=
  (Algebra.TensorProduct.rid R S S).toAlgHom.toLinearMap.toPolynomialLaw.comp
    (f.baseChange S)

/-- Scalar-valued base change identifies the codomain of ordinary base change with the
new base ring via the tensor right unitor. -/
theorem baseChangeScalar_def (f : M →ₚₗ[R] R) :
    f.baseChangeScalar S =
      (Algebra.TensorProduct.rid R S S).toAlgHom.toLinearMap.toPolynomialLaw.comp
        (f.baseChange S) :=
  (rfl)

/-- Scalar-valued base change commutes with precomposition by a polynomial law. -/
@[simp]
theorem baseChangeScalar_comp {L : Type*} [AddCommMonoid L] [Module R L]
    (f : M →ₚₗ[R] R) (g : L →ₚₗ[R] M) :
    (f.comp g).baseChangeScalar S = (f.baseChangeScalar S).comp (g.baseChange S) := by
  rw [baseChangeScalar_def, baseChange_comp, comp_assoc, ← baseChangeScalar_def]

/-- Scalar-valued laws over an algebra agree if their evaluations agree, after applying
the right unitor, over every test algebra in a compatible scalar tower. -/
theorem ext_rid_toFun {P : Type*} [AddCommMonoid P] [Module S P] {f g : P →ₚₗ[S] S}
    (h : ∀ (T : Type v) [CommSemiring T] [Algebra R T] [Algebra S T] [IsScalarTower R S T]
      (z : T ⊗[S] P),
      Algebra.TensorProduct.rid S S T (f.toFun T z) =
        Algebra.TensorProduct.rid S S T (g.toFun T z)) : f = g := by
  ext T _ _ z
  let : Algebra R T := Algebra.compHom T (algebraMap R S)
  have : IsScalarTower R S T := IsScalarTower.of_algebraMap_eq' rfl
  simpa only [toFun'_eq_toFun] using (Algebra.TensorProduct.rid S S T).injective (h T z)

/-- Scalar-valued base change evaluates through cancellation over a compatible tower
`R → S → T`, with the two scalar codomains identified with `T` by the right unitors. -/
@[simp]
theorem rid_toFun_baseChangeScalar (f : M →ₚₗ[R] R) {T : Type*} [CommSemiring T] [Algebra R T]
    [Algebra S T] [IsScalarTower R S T] (x : T ⊗[S] (S ⊗[R] M)) :
    Algebra.TensorProduct.rid S S T ((f.baseChangeScalar S).toFun T x) =
      Algebra.TensorProduct.rid R R T
        (f.toFun T (AlgebraTensorModule.cancelBaseChange R S T T M x)) := by
  rw [baseChangeScalar_def, toFun_comp_apply, LinearMap.toPolynomialLaw_toFun, toFun_baseChange]
  induction f.toFun T (AlgebraTensorModule.cancelBaseChange R S T T M x) using
    TensorProduct.inductionOn with
  | add y z hy hz => simp only [map_add, hy, hz]
  | tmul t a => simp [Algebra.smul_def, IsScalarTower.algebraMap_apply R S T, mul_comm]

/-- Scalar-valued base change commutes with the pointwise product of laws. -/
@[simp]
theorem baseChangeScalar_mul (f g : M →ₚₗ[R] R) :
    (f * g).baseChangeScalar S = f.baseChangeScalar S * g.baseChangeScalar S := by
  apply ext_rid_toFun (R := R) S
  intro T _ _ _ _ z
  simp only [mul_toFun, map_mul, rid_toFun_baseChangeScalar]

/-- At the new base ring, a scalar-extended law evaluates through the tensor right unitor. -/
@[simp]
theorem ground_baseChangeScalar (f : M →ₚₗ[R] R) (y : S ⊗[R] M) :
    (f.baseChangeScalar S).ground y = Algebra.TensorProduct.rid R R S (f.toFun S y) := by
  have h := f.rid_toFun_baseChangeScalar S (T := S) (1 ⊗ₜ[S] y)
  rw [← one_tmul_ground, Algebra.TensorProduct.rid_tmul,
    AlgebraTensorModule.cancelBaseChange_self_eq_lid, lid_tmul] at h
  simpa [Algebra.smul_def] using h

/-- Scalar-valued base change preserves any homogeneous degree of a law. -/
theorem IsHomogeneousOfDegree.baseChangeScalar {n : ℕ} {f : M →ₚₗ[R] R}
    (hf : f.IsHomogeneousOfDegree n) : (f.baseChangeScalar S).IsHomogeneousOfDegree n := by
  rw [baseChangeScalar_def]
  have h :=
    (Algebra.TensorProduct.rid R S S).toAlgHom.toLinearMap.isHomogeneousOfDegree_toPolynomialLaw
  simpa using h.comp (hf.baseChange (S := S))

variable {A : Type*} [Semiring A] [Algebra R A]

/-- Scalar-valued base change preserves multiplicativity. -/
theorem IsMultiplicative.baseChangeScalar {f : A →ₚₗ[R] R} (hf : f.IsMultiplicative) :
    (f.baseChangeScalar S).IsMultiplicative := by
  rw [baseChangeScalar_def]
  exact (Algebra.TensorProduct.rid R S S).toAlgHom.isMultiplicative_toPolynomialLaw.comp
    (hf.baseChange S)

end Scalar

end PolynomialLaw
