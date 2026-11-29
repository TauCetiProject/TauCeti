/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.PolynomialLaw.Multiplicative
public import TauCeti.Algebra.TensorProduct.BaseChange

/-!
# Scalar extension of polynomial laws

A law from `M` to `N` over `R` extends to a law from `B ⊗[R] M` to
`B ⊗[R] N` over a commutative `R`-algebra `B`. Its component at a
commutative `B`-algebra `S` is the original component at `S`, transported
along the tensor cancellation equivalences. This construction preserves
homogeneity and multiplicativity. Thus a law defined over `R` can be used over `B`
and evaluated on further `B`-algebras. Homogeneous multiplicative laws provide
the input for scalar extension of determinants.

For laws with values in `B`, `scalarExtension` contracts the extended output by
multiplication, while `restrictScalars` evaluates over `B ⊗[R] S` and swaps the
output coefficients. These operations are inverse for arbitrary source modules;
they also preserve homogeneity and multiplicativity.

## References

* [G. Chenevier, *The p-adic analytic space of pseudocharacters of a profinite group and
  pseudorepresentations over arbitrary rings*, Remark 1.4](https://arxiv.org/abs/0809.0415)
-/

public section

noncomputable section

universe u v

open TensorProduct TensorProduct.AlgebraTensorModule

namespace PolynomialLaw

variable {R : Type u} [CommSemiring R] (B : Type v) [CommSemiring B] [Algebra R B]
  {M N : Type*} [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]

private def transportedComponent (f : M →ₚₗ[R] N) (S : Type*) [CommSemiring S]
    [Algebra B S] [Algebra R S] [IsScalarTower R B S] (x : S ⊗[B] (B ⊗[R] M)) :=
  (cancelBaseChange R B B S N).symm (f.toFun S (cancelBaseChange R B B S M x))

private theorem transportedComponent_natural (f : M →ₚₗ[R] N)
    {S T : Type*} [CommSemiring S] [Algebra B S] [Algebra R S] [IsScalarTower R B S]
    [CommSemiring T] [Algebra B T] [Algebra R T] [IsScalarTower R B T]
    (φ : S →ₐ[B] T) (x : S ⊗[B] (B ⊗[R] M)) :
    φ.toLinearMap.rTensor _ (transportedComponent B f S x) =
      transportedComponent B f T (φ.toLinearMap.rTensor _ x) := by
  apply (cancelBaseChange R B B T N).injective
  simp only [transportedComponent, cancelBaseChange_rTensor, LinearEquiv.apply_symm_apply]
  exact f.isCompat_apply (φ.restrictScalars R) _

/-- Extend both modules of a polynomial law along a commutative algebra. -/
def baseChange (f : M →ₚₗ[R] N) : B ⊗[R] M →ₚₗ[B] B ⊗[R] N where
  toFun' S _ _ x :=
    letI : Algebra R S := Algebra.compHom S (algebraMap R B)
    letI : IsScalarTower R B S := IsScalarTower.of_algebraMap_eq' rfl
    transportedComponent B f S x
  isCompat' {S} _ _ {T} _ _ φ := by
    let : Algebra R S := Algebra.compHom S (algebraMap R B)
    let : Algebra R T := Algebra.compHom T (algebraMap R B)
    let : IsScalarTower R B S := IsScalarTower.of_algebraMap_eq' rfl
    let : IsScalarTower R B T := IsScalarTower.of_algebraMap_eq' rfl
    funext x
    exact transportedComponent_natural B f φ x

/-- At an algebra in the universe of `B`, scalar extension transports the original law
along tensor cancellation. -/
theorem baseChange_toFun' (f : M →ₚₗ[R] N) (S : Type v) [CommSemiring S] [Algebra B S]
    [alg : Algebra R S] [IsScalarTower R B S] (x : S ⊗[B] (B ⊗[R] M)) :
    (f.baseChange B).toFun' S x =
      (cancelBaseChange R B B S N).symm (f.toFun S (cancelBaseChange R B B S M x)) := by
  have h : alg = Algebra.compHom S (algebraMap R B) :=
    Algebra.algebra_ext _ _ fun r ↦ IsScalarTower.algebraMap_apply R B S r
  subst alg
  rfl

/-- The scalar-extension formula holds at commutative algebras in any universe. -/
theorem baseChange_toFun (f : M →ₚₗ[R] N) (S : Type*) [CommSemiring S] [Algebra B S]
    [Algebra R S] [IsScalarTower R B S] (x : S ⊗[B] (B ⊗[R] M)) :
    (f.baseChange B).toFun S x =
      (cancelBaseChange R B B S N).symm (f.toFun S (cancelBaseChange R B B S M x)) := by
  suffices h : ∀ {T : Type v} [CommSemiring T] [Algebra B T] [Algebra R T] [IsScalarTower R B T]
      (φ : T →ₐ[B] S) (p : T ⊗[B] (B ⊗[R] M)),
      (f.baseChange B).toFun S (φ.toLinearMap.rTensor _ p) =
        (cancelBaseChange R B B S N).symm
          (f.toFun S (cancelBaseChange R B B S M (φ.toLinearMap.rTensor _ p))) by
    obtain ⟨k, φ, p, rfl⟩ := exists_lift x
    let : Algebra R (MvPolynomial (Fin k) B) := Algebra.compHom _ (algebraMap R B)
    let : IsScalarTower R B (MvPolynomial (Fin k) B) := IsScalarTower.of_algebraMap_eq' rfl
    exact h φ p
  intro T _ _ _ _ φ p
  rw [← isCompat_apply, ← toFun'_eq_toFun, baseChange_toFun' B f]
  exact transportedComponent_natural B f φ p

/-- The evaluation formula using cancellation linear over the test algebra. -/
theorem baseChange_toFun'_eq_cancelBaseChange (f : M →ₚₗ[R] N) (S : Type v)
    [CommSemiring S] [Algebra B S] [Algebra R S] [IsScalarTower R B S]
    (x : S ⊗[B] (B ⊗[R] M)) :
    (f.baseChange B).toFun' S x =
      (cancelBaseChange R B S S N).symm (f.toFun S (cancelBaseChange R B S S M x)) := by
  rw [baseChange_toFun', cancelBaseChange_apply_eq S, cancelBaseChange_symm_apply_eq S]

/-- Scalar extension preserves the zero polynomial law. -/
@[simp]
theorem baseChange_zero : (0 : M →ₚₗ[R] N).baseChange B = 0 := by
  ext S _ _ x
  let : Algebra R S := Algebra.compHom S (algebraMap R B)
  let : IsScalarTower R B S := IsScalarTower.of_algebraMap_eq' rfl
  simp [toFun'_eq_toFun, baseChange_toFun]

/-- Scalar extension preserves addition of polynomial laws. -/
@[simp]
theorem baseChange_add (f g : M →ₚₗ[R] N) :
    (f + g).baseChange B = f.baseChange B + g.baseChange B := by
  ext S _ _ x
  let : Algebra R S := Algebra.compHom S (algebraMap R B)
  let : IsScalarTower R B S := IsScalarTower.of_algebraMap_eq' rfl
  simp [toFun'_eq_toFun, baseChange_toFun]

/-- Multiplying a polynomial law by an `R`-scalar extends to its image in `B`. -/
@[simp]
theorem baseChange_smul (r : R) (f : M →ₚₗ[R] N) :
    (r • f).baseChange B = algebraMap R B r • f.baseChange B := by
  ext S _ _ x
  let : Algebra R S := Algebra.compHom S (algebraMap R B)
  let : IsScalarTower R B S := IsScalarTower.of_algebraMap_eq' rfl
  simp only [toFun'_eq_toFun, baseChange_toFun, toFun_smul, Pi.smul_apply]
  rw [← IsScalarTower.algebraMap_smul B r]
  exact ((cancelBaseChange R B B S N).symm.restrictScalars R).map_smul r _

/-- Extending the law induced by a linear map gives the law of its scalar extension. -/
@[simp]
theorem _root_.LinearMap.toPolynomialLaw_baseChange (u : M →ₗ[R] N) :
    u.toPolynomialLaw.baseChange B = (u.baseChange B).toPolynomialLaw := by
  ext S _ _ x
  let : Algebra R S := Algebra.compHom S (algebraMap R B)
  let : IsScalarTower R B S := IsScalarTower.of_algebraMap_eq' rfl
  apply (cancelBaseChange R B B S N).injective
  simp only [baseChange_toFun', LinearEquiv.apply_symm_apply,
    LinearMap.toPolynomialLaw_toFun, LinearMap.toPolynomialLaw_toFun',
    LinearMap.baseChange_eq_lTensor]
  exact DFunLike.congr_fun (lTensor_comp_cancelBaseChange R B B u) x

/-- Scalar extension preserves the identity law. -/
@[simp]
theorem baseChange_id : (id : M →ₚₗ[R] M).baseChange B = id := by
  ext S _ _ x
  let : Algebra R S := Algebra.compHom S (algebraMap R B)
  let : IsScalarTower R B S := IsScalarTower.of_algebraMap_eq' rfl
  simp only [baseChange_toFun', ← LinearMap.toPolynomialLaw_id,
    LinearMap.toPolynomialLaw_toFun, LinearMap.toPolynomialLaw_toFun', LinearMap.baseChange_id,
    LinearMap.id_apply, LinearEquiv.symm_apply_apply]

/-- Scalar extension commutes with composition of polynomial laws. -/
@[simp]
theorem baseChange_comp {P : Type*} [AddCommMonoid P] [Module R P]
    (g : N →ₚₗ[R] P) (f : M →ₚₗ[R] N) :
    (g.comp f).baseChange B = (g.baseChange B).comp (f.baseChange B) := by
  ext S _ _ x
  let : Algebra R S := Algebra.compHom S (algebraMap R B)
  let : IsScalarTower R B S := IsScalarTower.of_algebraMap_eq' rfl
  simp only [comp_toFun', Function.comp_apply, baseChange_toFun',
    toFun_comp_apply, LinearEquiv.apply_symm_apply]

/-- The ground function of `f.baseChange B` is the original law’s component at `B`. -/
@[simp]
theorem ground_baseChange (f : M →ₚₗ[R] N) (x : B ⊗[R] M) :
    (f.baseChange B).ground x = f.toFun B x := by
  rw [ground_apply, baseChange_toFun', cancelBaseChange_self_eq_lid,
    cancelBaseChange_self_eq_lid, lid_tmul]
  simp

/-- Scalar extension preserves homogeneity of the same degree. -/
theorem IsHomogeneousOfDegree.baseChange {d : ℕ} {f : M →ₚₗ[R] N}
    (hf : f.IsHomogeneousOfDegree d) : (f.baseChange B).IsHomogeneousOfDegree d := by
  rw [isHomogeneousOfDegree_iff]
  intro S _ _ s x
  let : Algebra R S := Algebra.compHom S (algebraMap R B)
  let : IsScalarTower R B S := IsScalarTower.of_algebraMap_eq' rfl
  rw [baseChange_toFun'_eq_cancelBaseChange, baseChange_toFun'_eq_cancelBaseChange,
    map_smul, hf.toFun_smul, map_smul]

section Multiplicative

/-- Scalar extension preserves multiplication and the unit after every change of scalars. -/
theorem IsMultiplicative.baseChange {M N : Type*} [Semiring M] [Algebra R M]
    [Semiring N] [Algebra R N] {f : M →ₚₗ[R] N}
    (hf : f.IsMultiplicative) : (f.baseChange B).IsMultiplicative := by
  have h (S : Type v) [CommSemiring S] [Algebra B S] [Algebra R S] [IsScalarTower R B S]
      (y : S ⊗[B] (B ⊗[R] M)) :
      (f.baseChange B).toFun' S y =
        (TauCeti.Algebra.TensorProduct.baseChangeTowerAlgEquiv R B N S).symm
          (f.toFun S (TauCeti.Algebra.TensorProduct.baseChangeTowerAlgEquiv R B M S y)) := by
    rw [baseChange_toFun'_eq_cancelBaseChange]
    simp only [← TauCeti.Algebra.TensorProduct.baseChangeTowerAlgEquiv_toLinearEquiv,
      ← AlgEquiv.toLinearEquiv_symm, AlgEquiv.toLinearEquiv_apply]
  refine ⟨?_, ?_⟩
  · intro S _ _
    let : Algebra R S := Algebra.compHom S (algebraMap R B)
    let : IsScalarTower R B S := IsScalarTower.of_algebraMap_eq' rfl
    simp only [h, map_one, hf.toFun_one]
  · intro S _ _ x y
    let : Algebra R S := Algebra.compHom S (algebraMap R B)
    let : IsScalarTower R B S := IsScalarTower.of_algebraMap_eq' rfl
    simp only [h, map_mul, hf.toFun_mul]

end Multiplicative

section CoefficientAlgebra

open TauCeti TauCeti.Algebra.TensorProduct

variable {A : Type*} [CommSemiring A] {R : Type*} [AddCommMonoid R] [Module A R]
  (B : Type*) [CommSemiring B] [Algebra A B]

/-- Extend a law valued in `B` to a `B`-law, contracting its output by multiplication. -/
def scalarExtension (f : R →ₚₗ[A] B) : B ⊗[A] R →ₚₗ[B] B :=
  (Algebra.TensorProduct.mulLeft : B ⊗[A] B →ₐ[B] B).toLinearMap.toPolynomialLaw.comp
    (f.baseChange B)

/-- Scalar extension to the coefficient algebra preserves the degree. -/
theorem IsHomogeneousOfDegree.scalarExtension {d : ℕ} {f : R →ₚₗ[A] B}
    (hf : f.IsHomogeneousOfDegree d) : (f.scalarExtension B).IsHomogeneousOfDegree d := by
  unfold PolynomialLaw.scalarExtension
  let μ : B ⊗[A] B →ₐ[B] B := Algebra.TensorProduct.mulLeft
  simpa only [mul_one] using μ.toLinearMap.isHomogeneousOfDegree_toPolynomialLaw.comp
    (hf.baseChange B)

/-- Scalar extension to the coefficient algebra preserves the unit and products. -/
theorem IsMultiplicative.scalarExtension {R : Type*} [Semiring R] [Algebra A R]
    {f : R →ₚₗ[A] B} (hf : f.IsMultiplicative) :
    (f.scalarExtension B).IsMultiplicative :=
  (Algebra.TensorProduct.mulLeft : B ⊗[A] B →ₐ[B] B).isMultiplicative_toPolynomialLaw.comp
    (hf.baseChange B)

/-- At a test algebra `S`, scalar extension contracts the original component at `S`
against the structural map `B → S`, after cancelling the input tensors. -/
theorem rid_toFun_scalarExtension (f : R →ₚₗ[A] B) (S : Type*) [CommSemiring S]
    [Algebra B S] [Algebra A S] [IsScalarTower A B S] (x : S ⊗[B] (B ⊗[A] R)) :
    Algebra.TensorProduct.rid B S S ((f.scalarExtension B).toFun S x) =
      Algebra.TensorProduct.mulRight (f.toFun S (cancelBaseChange A B B S R x)) := by
  rw [scalarExtension, toFun_comp_apply, LinearMap.toPolynomialLaw_toFun,
    LinearMap.baseChange_eq_lTensor, baseChange_toFun]
  rw [rid_lTensor_mulLeft_cancelBaseChange_symm]

/-- The ground value of scalar extension is the original component at `B`, contracted
by multiplication `B ⊗[A] B → B`. -/
@[simp]
theorem ground_scalarExtension (f : R →ₚₗ[A] B) (x : B ⊗[A] R) :
    (f.scalarExtension B).ground x = Algebra.TensorProduct.mulLeft (f.toFun B x) := by
  rw [scalarExtension, ground_apply, comp_toFun', Function.comp_apply]
  simp only [toFun'_eq_toFun]
  rw [← (f.baseChange B).one_tmul_ground B, LinearMap.toPolynomialLaw_toFun,
    LinearMap.baseChange_tmul, lid_tmul, _root_.one_smul, ground_baseChange]
  rfl

private def restrictedComponent (f : B ⊗[A] R →ₚₗ[B] B)
    (S : Type*) [CommSemiring S] [Algebra A S] (x : S ⊗[A] R) :=
  scalarRestrictionOutput B S
    (f.toFun (B ⊗[A] S) (scalarRestrictionInputLinearMap B S x))

private theorem restrictedComponent_natural (f : B ⊗[A] R →ₚₗ[B] B)
    {S T : Type*} [CommSemiring S] [Algebra A S] [CommSemiring T] [Algebra A T]
    (φ : S →ₐ[A] T) (x : S ⊗[A] R) :
    φ.toLinearMap.rTensor B (restrictedComponent B f S x) =
      restrictedComponent B f T (φ.toLinearMap.rTensor R x) := by
  simp only [restrictedComponent, scalarRestrictionOutput_natural,
    f.isCompat_apply, scalarRestrictionInputLinearMap_natural]

/-- Restrict a `B`-law on `B ⊗[A] R` to an `A`-law on `R` with values in `B`.
At `S`, insert the coefficient units and evaluate at `B ⊗[A] S`; identify the output
with `B ⊗[A] S` by the right unitor, then swap it to `S ⊗[A] B`. -/
def restrictScalars (f : B ⊗[A] R →ₚₗ[B] B) : R →ₚₗ[A] B where
  toFun' S _ _ x := restrictedComponent B f S x
  isCompat' φ := funext (restrictedComponent_natural B f φ)

/-- Restriction inserts the input coefficient units, evaluates at `B ⊗[A] S`, cancels
the output by the right unitor, and swaps it to `S ⊗[A] B`. -/
@[simp]
theorem restrictScalars_toFun (f : B ⊗[A] R →ₚₗ[B] B) (S : Type*)
    [CommSemiring S] [Algebra A S] (x : S ⊗[A] R) :
    (f.restrictScalars B).toFun S x =
      scalarRestrictionOutput B S
        (f.toFun (B ⊗[A] S) (scalarRestrictionInputLinearMap B S x)) := by
  obtain ⟨k, φ, p, rfl⟩ := exists_lift x
  rw [← isCompat_apply, ← toFun'_eq_toFun]
  exact restrictedComponent_natural B f φ p

/-- Restricting the base of a law preserves its degree. -/
theorem IsHomogeneousOfDegree.restrictScalars {d : ℕ} {f : B ⊗[A] R →ₚₗ[B] B}
    (hf : f.IsHomogeneousOfDegree d) : (f.restrictScalars B).IsHomogeneousOfDegree d := by
  rw [isHomogeneousOfDegree_iff]
  intro S _ _ s x
  simp only [toFun'_eq_toFun, restrictScalars_toFun,
    scalarRestrictionInputLinearMap_smul,
    hf.toFun_smul, ← map_pow, scalarRestrictionOutput_smul]

/-- Restricting the base of a law preserves the unit and products. -/
theorem IsMultiplicative.restrictScalars {R : Type*} [Semiring R] [Algebra A R]
    {f : B ⊗[A] R →ₚₗ[B] B} (hf : f.IsMultiplicative) :
    (f.restrictScalars B).IsMultiplicative where
  toFun'_one S _ _ := by
    simp only [toFun'_eq_toFun, restrictScalars_toFun, ← scalarRestrictionInput_toLinearMap,
      AlgHom.toLinearMap_apply, map_one, hf.toFun_one]
  toFun'_mul {S} _ _ x y := by
    simp only [toFun'_eq_toFun, restrictScalars_toFun, ← scalarRestrictionInput_toLinearMap,
      AlgHom.toLinearMap_apply, map_mul, hf.toFun_mul]

/-- Restricting scalar extension to the coefficient algebra recovers the original law. -/
@[simp]
theorem restrictScalars_scalarExtension (f : R →ₚₗ[A] B) :
    (f.scalarExtension B).restrictScalars B = f := by
  ext S _ _ x
  simp only [toFun'_eq_toFun, restrictScalars_toFun, scalarRestrictionOutput_apply]
  rw [Algebra.TensorProduct.coe_rid,
    ← Algebra.TensorProduct.coe_rid B (B ⊗[A] S) (B ⊗[A] S), rid_toFun_scalarExtension,
    cancelBaseChange_scalarRestrictionInputLinearMap, ← f.isCompat_apply,
    comm_mulRight_rTensor_includeRight]

/-- Extending the base of a restricted law recovers the law over `B`. -/
@[simp]
theorem scalarExtension_restrictScalars (f : B ⊗[A] R →ₚₗ[B] B) :
    (f.restrictScalars B).scalarExtension B = f := by
  ext S _ _ x
  let : Algebra A S := Algebra.compHom S (algebraMap A B)
  let : IsScalarTower A B S := IsScalarTower.of_algebraMap_eq' rfl
  simp only [toFun'_eq_toFun]
  apply (Algebra.TensorProduct.rid B S S).injective
  rw [rid_toFun_scalarExtension, restrictScalars_toFun, mulRight_scalarRestrictionOutput]
  rw [f.isCompat_apply, rTensor_mulLeft_scalarRestrictionInputLinearMap,
    LinearEquiv.symm_apply_apply]

end CoefficientAlgebra

end PolynomialLaw
