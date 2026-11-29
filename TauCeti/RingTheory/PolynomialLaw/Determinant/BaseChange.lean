/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.PolynomialLaw.Determinant.Comap
public import TauCeti.RingTheory.PolynomialLaw.BaseChange
public import TauCeti.RingTheory.TensorProduct.Maps
import TauCeti.LinearAlgebra.TensorProduct.ScalarExtension
import TauCeti.LinearAlgebra.TensorProduct.Basic

/-!
# Scalar extension of Chenevier determinants

A determinant on an associative `A`-algebra `R` extends along a commutative
`A`-algebra `B` to a determinant of the same dimension on `B ⊗[A] R`.
On elements coming from `R`, its values, characteristic coefficients, trace and
characteristic polynomial are obtained by mapping their coefficients to `B`.
The equivalence `scalarExtensionEquiv` also identifies the determinants over
`B` on `B ⊗[A] R` with the homogeneous multiplicative laws over `A` from
`R` to `B`, with both sides of fixed degree `d`.

## References

* [G. Chenevier, *The p-adic analytic space of pseudocharacters of a profinite group and
  pseudorepresentations over arbitrary rings*, Remark 1.4 and §1.5](https://arxiv.org/abs/0809.0415)
-/

public section

noncomputable section

open TensorProduct Polynomial
open TauCeti TauCeti.Algebra.TensorProduct

namespace TauCeti.Determinant

section Semiring

variable {A : Type*} [CommSemiring A] {R : Type*} [Semiring R] [Algebra A R]
  {d : ℕ} (D : Determinant A R d) (B : Type*) [CommSemiring B] [Algebra A B]

/-- A homogeneous multiplicative law over `A` valued in the coefficient algebra `B`
gives a determinant over `B` on the scalar-extended source. -/
def ofPolynomialLaw (f : R →ₚₗ[A] B) (hf : f.IsHomogeneousOfDegree d)
    (hm : f.IsMultiplicative) : Determinant B (B ⊗[A] R) d where
  toLaw := f.scalarExtension B
  isHomogeneousOfDegree := hf.scalarExtension B
  isMultiplicative := hm.scalarExtension B

/-- The extended determinant evaluates a law valued in `B` at the test algebra, then
contracts its output against the structural map `B → S`. -/
theorem rid_toFun_ofPolynomialLaw (f : R →ₚₗ[A] B) (hf : f.IsHomogeneousOfDegree d)
    (hm : f.IsMultiplicative) (S : Type*) [CommSemiring S] [Algebra B S]
    [Algebra A S] [IsScalarTower A B S] (x : S ⊗[B] (B ⊗[A] R)) :
    Algebra.TensorProduct.rid B S S ((ofPolynomialLaw B f hf hm).toLaw.toFun S x) =
      Algebra.TensorProduct.mulRight (f.toFun S (baseChangeTowerAlgEquiv A B R S x)) := by
  simpa only [ofPolynomialLaw, ← AlgEquiv.toLinearEquiv_apply,
    baseChangeTowerAlgEquiv_toLinearEquiv, ← AlgebraTensorModule.cancelBaseChange_apply_eq S] using
      PolynomialLaw.rid_toFun_scalarExtension B f S x

/-- Evaluate the original law at `B`, then multiply its two output coefficient factors. -/
@[simp]
theorem ofPolynomialLaw_apply (f : R →ₚₗ[A] B) (hf : f.IsHomogeneousOfDegree d)
    (hm : f.IsMultiplicative) (x : B ⊗[A] R) :
    ofPolynomialLaw B f hf hm x = Algebra.TensorProduct.mulLeft (f.toFun B x) := by
  rw [← ground_toLaw]
  exact PolynomialLaw.ground_scalarExtension B f x

/-- Extend the coefficient ring of a determinant along `A → B`. -/
def baseChange : Determinant B (B ⊗[A] R) d :=
  ofPolynomialLaw B ((Algebra.ofId A B).toLinearMap.toPolynomialLaw.comp D.toLaw)
    (by
      simpa using (Algebra.ofId A B).toLinearMap.isHomogeneousOfDegree_toPolynomialLaw.comp
        D.isHomogeneousOfDegree)
    ((Algebra.ofId A B).isMultiplicative_toPolynomialLaw.comp D.isMultiplicative)

/-- The scalar-extended determinant at a further coefficient algebra is the original
determinant evaluated at that algebra, under tensor cancellation. -/
theorem rid_toFun_baseChange (S : Type*) [CommSemiring S] [Algebra B S]
    [Algebra A S] [IsScalarTower A B S] (x : S ⊗[B] (B ⊗[A] R)) :
    Algebra.TensorProduct.rid B S S ((D.baseChange B).toLaw.toFun S x) =
      Algebra.TensorProduct.rid A S S (D.toLaw.toFun S (baseChangeTowerAlgEquiv A B R S x)) := by
  rw [baseChange, rid_toFun_ofPolynomialLaw, PolynomialLaw.toFun_comp_apply,
    LinearMap.toPolynomialLaw_toFun, LinearMap.baseChange_eq_lTensor,
    AlgHom.lTensor_toLinearMap_apply]
  rw [Algebra.TensorProduct.mulRight_map_ofId, Algebra.TensorProduct.coe_rid,
    Algebra.TensorProduct.coe_rid]

/-- At the extended coefficient ring, evaluate the original law and remove the scalar tensor
factor in its output. -/
theorem baseChange_apply (x : B ⊗[A] R) :
    D.baseChange B x = Algebra.TensorProduct.rid A B B (D.toLaw.toFun B x) := by
  rw [apply_eq_lid_toFun, TensorProduct.lid_eq_rid, ← Algebra.TensorProduct.coe_rid B B B,
    rid_toFun_baseChange]
  congr 2
  suffices h : (baseChangeTowerAlgEquiv A B R B).toLinearEquiv =
      TensorProduct.lid B (B ⊗[A] R) from DFunLike.congr_fun h (1 ⊗ₜ x) |>.trans (by simp)
  rw [baseChangeTowerAlgEquiv_toLinearEquiv, AlgebraTensorModule.cancelBaseChange_self_eq_lid]

/-- On an element of the original algebra, base change maps the determinant value to `B`. -/
@[simp]
theorem baseChange_apply_one_tmul (x : R) :
    D.baseChange B (1 ⊗ₜ x) = algebraMap A B (D x) := by
  rw [baseChange_apply, ← D.ground_toLaw, ← D.toLaw.one_tmul_ground B]
  simp [Algebra.algebraMap_eq_smul_one]

/-- The characteristic coefficients commute with change of scalars on original elements. -/
@[simp]
theorem charCoeff_baseChange_one_tmul (i : ℕ) (x : R) :
    (D.baseChange B).charCoeff i (1 ⊗ₜ x) = algebraMap A B (D.charCoeff i x) := by
  rcases lt_or_ge d i with hi | hi
  · simp [charCoeff_eq_zero _ hi]
  have h :
      Algebra.TensorProduct.rid B B B[X]
          ((D.baseChange B).toLaw.toFun B[X] (1 ⊗ₜ (1 ⊗ₜ x) + X ⊗ₜ 1)) =
        (Algebra.TensorProduct.rid A A A[X]
          (D.toLaw.toFun A[X] (1 ⊗ₜ x + X ⊗ₜ 1))).map (algebraMap A B) := by
    let φ : A[X] →ₐ[A] B[X] := Polynomial.mapAlgHom (Algebra.ofId A B)
    rw [Algebra.TensorProduct.coe_rid, ← Algebra.TensorProduct.coe_rid B B[X] B[X],
      rid_toFun_baseChange]
    have hn := congrArg (Algebra.TensorProduct.rid A B[X] B[X])
      (D.toLaw.isCompat_apply φ (1 ⊗ₜ x + X ⊗ₜ 1))
    rw [Algebra.TensorProduct.coe_rid, LinearMap.rid_rTensor_apply] at hn
    simpa [φ, Algebra.TensorProduct.one_def, Algebra.TensorProduct.coe_rid] using hn.symm
  simpa only [Polynomial.coeff_map, coeff_rid_toFun_one_tmul_add_X_tmul_one _ hi] using
    congrArg (fun p : B[X] ↦ p.coeff (d - i)) h

/-- The trace commutes with change of scalars on original elements. -/
@[simp]
theorem trace_baseChange_one_tmul (x : R) :
    (D.baseChange B).trace (1 ⊗ₜ x) = algebraMap A B (D.trace x) := by
  simp [trace_apply]

/-- Extending scalars to the original coefficient ring is restriction along the left unitor. -/
theorem baseChange_self :
    D.baseChange A = D.comap (Algebra.TensorProduct.lid A R).toAlgHom := by
  ext S _ _ x
  simp only [PolynomialLaw.toFun'_eq_toFun, comap_toFun]
  apply (Algebra.TensorProduct.rid A S S).injective
  rw [rid_toFun_baseChange]
  congr 2
  exact AlgHom.congr_fun (baseChangeTowerAlgEquiv_self A R S) x

/-- Scalar extension commutes with restriction along a source algebra map. -/
theorem baseChange_comap {R' : Type*} [Semiring R'] [Algebra A R'] (φ : R' →ₐ[A] R) :
    (D.comap φ).baseChange B =
      (D.baseChange B).comap (Algebra.TensorProduct.map (AlgHom.id B B) φ) := by
  ext S _ _ x
  let : Algebra A S := Algebra.compHom S (algebraMap A B)
  let : IsScalarTower A B S := IsScalarTower.of_algebraMap_eq' rfl
  simp only [PolynomialLaw.toFun'_eq_toFun, comap_toFun]
  apply (Algebra.TensorProduct.rid B S S).injective
  rw [rid_toFun_baseChange, rid_toFun_baseChange, comap_toFun]
  congr 2
  have hφ : AlgebraTensorModule.lTensor B B φ.toLinearMap =
      (Algebra.TensorProduct.map (AlgHom.id B B) φ).toLinearMap := by
    rw [AlgHom.toLinearMap_tensorProduct_map_id, LinearMap.restrictScalars_self]
    apply LinearMap.ext
    intro y
    rw [AlgebraTensorModule.coe_lTensor, LinearMap.baseChange_eq_lTensor]
  simpa only [← AlgEquiv.toLinearEquiv_apply, baseChangeTowerAlgEquiv_toLinearEquiv,
    ← AlgHom.lTensor_toLinearMap_apply, LinearMap.comp_apply, AlgebraTensorModule.coe_lTensor,
    hφ, LinearEquiv.coe_coe] using DFunLike.congr_fun
      (AlgebraTensorModule.lTensor_comp_cancelBaseChange A B S φ.toLinearMap) x

end Semiring

section CoefficientAlgebra

universe u

variable {A : Type u} [CommSemiring A] {R : Type*} [Semiring R] [Algebra A R]
  {d : ℕ} (B : Type*) [CommSemiring B] [Algebra A B]

/-- Regard a determinant on `B ⊗[A] R` as an `A`-law on `R` with values in `B`.
At `S`, evaluate at `B ⊗[A] S`, identify the output with `B ⊗[A] S` by the right
unitor, and swap it to `S ⊗[A] B`. -/
def restrictLaw (D : Determinant B (B ⊗[A] R) d) : R →ₚₗ[A] B :=
  D.toLaw.restrictScalars B

/-- The restriction formula holds at test algebras in any universe. -/
@[simp]
theorem restrictLaw_toFun (D : Determinant B (B ⊗[A] R) d) (S : Type*)
    [CommSemiring S] [Algebra A S] (x : S ⊗[A] R) :
    (D.restrictLaw B).toFun S x =
      scalarRestrictionOutput B S (D.toLaw.toFun (B ⊗[A] S) (scalarRestrictionInput B S x)) := by
  rw [restrictLaw, PolynomialLaw.restrictScalars_toFun, ← scalarRestrictionInput_toLinearMap,
    AlgHom.toLinearMap_apply]

/-- Restriction inserts the input units, evaluates at `B ⊗[A] S`, cancels the output
by the right unitor, and swaps it to `S ⊗[A] B`. -/
theorem restrictLaw_toFun' (D : Determinant B (B ⊗[A] R) d) (S : Type u)
    [CommSemiring S] [Algebra A S] (x : S ⊗[A] R) :
    (D.restrictLaw B).toFun' S x =
      Algebra.TensorProduct.comm A B S
        (Algebra.TensorProduct.rid B B (B ⊗[A] S)
          (D.toLaw.toFun (B ⊗[A] S)
            ((baseChangeTowerAlgEquiv A B R (B ⊗[A] S)).symm
              (Algebra.TensorProduct.map Algebra.TensorProduct.includeRight
                (AlgHom.id A R) x)))) := by
  rw [PolynomialLaw.toFun'_eq_toFun, restrictLaw_toFun,
    scalarRestrictionInput_apply, scalarRestrictionOutput_apply]

/-- Restricting the base of a determinant law preserves its degree. -/
theorem isHomogeneousOfDegree_restrictLaw (D : Determinant B (B ⊗[A] R) d) :
    (D.restrictLaw B).IsHomogeneousOfDegree d :=
  D.isHomogeneousOfDegree.restrictScalars B

/-- Restricting the base of a determinant law preserves the unit and products. -/
theorem isMultiplicative_restrictLaw (D : Determinant B (B ⊗[A] R) d) :
    (D.restrictLaw B).IsMultiplicative :=
  D.isMultiplicative.restrictScalars B

/-- Changing the base of a law valued in `B` and restricting it recovers the original law. -/
@[simp]
theorem restrictLaw_ofPolynomialLaw (f : R →ₚₗ[A] B) (hf : f.IsHomogeneousOfDegree d)
    (hm : f.IsMultiplicative) : (ofPolynomialLaw B f hf hm).restrictLaw B = f :=
  PolynomialLaw.restrictScalars_scalarExtension B f

/-- Restriction of the extended determinant law is postcomposition with the coefficient map. -/
@[simp]
theorem restrictLaw_baseChange (D : Determinant A R d) :
    (D.baseChange B).restrictLaw B =
      (Algebra.ofId A B).toLinearMap.toPolynomialLaw.comp D.toLaw := by
  rw [baseChange, restrictLaw_ofPolynomialLaw]

end CoefficientAlgebra

section Equivalence

universe u

variable {A : Type u} [CommSemiring A] {R : Type*} [Semiring R] [Algebra A R]
  {d : ℕ} (B : Type*) [CommSemiring B] [Algebra A B]

/-- Extending the base of the restricted law recovers the determinant over `B`. -/
@[simp]
theorem ofPolynomialLaw_restrictLaw (D : Determinant B (B ⊗[A] R) d) :
    ofPolynomialLaw B (D.restrictLaw B) (isHomogeneousOfDegree_restrictLaw B D)
      (isMultiplicative_restrictLaw B D) = D := by
  apply Determinant.ext
  exact PolynomialLaw.scalarExtension_restrictScalars B D.toLaw

/-- The ground value of restriction evaluates the determinant on `1 ⊗ x`. -/
@[simp]
theorem ground_restrictLaw (D : Determinant B (B ⊗[A] R) d) (x : R) :
    (D.restrictLaw B).ground x = D (1 ⊗ₜ[A] x) := by
  have h := ofPolynomialLaw_apply B (D.restrictLaw B)
    (isHomogeneousOfDegree_restrictLaw B D) (isMultiplicative_restrictLaw B D) (1 ⊗ₜ[A] x)
  rw [ofPolynomialLaw_restrictLaw, ← (D.restrictLaw B).one_tmul_ground B] at h
  simpa using h.symm

/-- Homogeneous multiplicative laws of fixed degree `d` over `A` with values in `B`
are equivalent to degree-`d` determinants on the scalar-extended algebra over `B`. -/
def scalarExtensionEquiv :
    {f : R →ₚₗ[A] B // f.IsHomogeneousOfDegree d ∧ f.IsMultiplicative} ≃
      Determinant B (B ⊗[A] R) d where
  toFun f := ofPolynomialLaw B f.val f.property.left f.property.right
  invFun D := ⟨D.restrictLaw B, isHomogeneousOfDegree_restrictLaw B D,
    isMultiplicative_restrictLaw B D⟩
  left_inv f := Subtype.ext (restrictLaw_ofPolynomialLaw B f.val f.property.left f.property.right)
  right_inv := ofPolynomialLaw_restrictLaw B

/-- The equivalence extends the base of a homogeneous multiplicative law of degree `d`. -/
@[simp]
theorem scalarExtensionEquiv_apply
    (f : {f : R →ₚₗ[A] B // f.IsHomogeneousOfDegree d ∧ f.IsMultiplicative}) :
    scalarExtensionEquiv B f = ofPolynomialLaw B f.val f.property.left f.property.right :=
  (rfl)

/-- The scalar-extension equivalence is natural in the coefficient algebra: postcomposing
with the coefficient map corresponds to base-changing the determinant under tensor cancellation. -/
theorem baseChange_scalarExtensionEquiv (C : Type*) [CommSemiring C] [Algebra A C]
    [Algebra B C] [IsScalarTower A B C]
    (f : {f : R →ₚₗ[A] B // f.IsHomogeneousOfDegree d ∧ f.IsMultiplicative}) :
    (scalarExtensionEquiv B f).baseChange C =
      (scalarExtensionEquiv (d := d) C
        ⟨(IsScalarTower.toAlgHom A B C).toLinearMap.toPolynomialLaw.comp f.val,
          by
            simpa using
              (IsScalarTower.toAlgHom A B C).toLinearMap.isHomogeneousOfDegree_toPolynomialLaw.comp
                f.property.left,
          (IsScalarTower.toAlgHom A B C).isMultiplicative_toPolynomialLaw.comp
            f.property.right⟩).comap (baseChangeTowerAlgEquiv A B R C).toAlgHom := by
  ext S _ _ x
  let : Algebra B S := Algebra.compHom S (algebraMap B C)
  let : Algebra A S := Algebra.compHom S (algebraMap A C)
  let : IsScalarTower B C S := IsScalarTower.of_algebraMap_eq' rfl
  let : IsScalarTower A C S := IsScalarTower.of_algebraMap_eq' rfl
  let : IsScalarTower A B S := IsScalarTower.of_algebraMap_eq fun a ↦ calc
    algebraMap A S a = algebraMap C S (algebraMap A C a) := rfl
    _ = algebraMap C S (algebraMap B C (algebraMap A B a)) := by
      rw [IsScalarTower.algebraMap_apply A B C]
    _ = _ := rfl
  simp only [PolynomialLaw.toFun'_eq_toFun, scalarExtensionEquiv_apply, comap_toFun]
  apply (Algebra.TensorProduct.rid C S S).injective
  rw [rid_toFun_baseChange, rid_toFun_ofPolynomialLaw, rid_toFun_ofPolynomialLaw,
    PolynomialLaw.toFun_comp_apply, LinearMap.toPolynomialLaw_toFun,
    LinearMap.baseChange_eq_lTensor, AlgHom.lTensor_toLinearMap_apply]
  rw [Algebra.TensorProduct.mulRight_map _ (fun b ↦ IsScalarTower.algebraMap_apply B C S b)]
  congr 2
  exact AlgHom.congr_fun (baseChangeTowerAlgEquiv_comp A B R C S) x

/-- Extending along a tower of coefficient rings agrees with extending in one step,
under the canonical identification of the scalar-extended algebras. -/
theorem baseChange_baseChange (D : Determinant A R d) (C : Type*) [CommSemiring C]
    [Algebra A C] [Algebra B C] [IsScalarTower A B C] :
    (D.baseChange B).baseChange C =
      (D.baseChange C).comap (baseChangeTowerAlgEquiv A B R C).toAlgHom := by
  let f : {f : R →ₚₗ[A] B // f.IsHomogeneousOfDegree d ∧ f.IsMultiplicative} :=
    ⟨(Algebra.ofId A B).toLinearMap.toPolynomialLaw.comp D.toLaw,
      by
        simpa using (Algebra.ofId A B).toLinearMap.isHomogeneousOfDegree_toPolynomialLaw.comp
          D.isHomogeneousOfDegree,
      (Algebra.ofId A B).isMultiplicative_toPolynomialLaw.comp D.isMultiplicative⟩
  have h := baseChange_scalarExtensionEquiv B C f
  have hcomp :
      (IsScalarTower.toAlgHom A B C).toLinearMap.toPolynomialLaw.comp
          ((Algebra.ofId A B).toLinearMap.toPolynomialLaw.comp D.toLaw) =
        (Algebra.ofId A C).toLinearMap.toPolynomialLaw.comp D.toLaw := by
    rw [PolynomialLaw.comp_assoc, ← LinearMap.toPolynomialLaw_comp]
    apply congrArg (fun u : A →ₗ[A] C ↦ u.toPolynomialLaw.comp D.toLaw)
    apply LinearMap.ext
    intro a
    exact (IsScalarTower.algebraMap_apply A B C a).symm
  simpa only [scalarExtensionEquiv_apply, f, hcomp, baseChange] using h

/-- The inverse equivalence restricts the base of the degree-`d` determinant law. -/
@[simp]
theorem val_scalarExtensionEquiv_symm_apply (D : Determinant B (B ⊗[A] R) d) :
    ((scalarExtensionEquiv B).symm D).val = D.restrictLaw B :=
  (rfl)

end Equivalence

section Ring

variable {A : Type*} [CommRing A] {R : Type*} [Semiring R] [Algebra A R]
  {d : ℕ} (D : Determinant A R d) (B : Type*) [CommRing B] [Algebra A B]

/-- The characteristic polynomial of an original element maps coefficientwise under
base change. -/
@[simp]
theorem charpoly_baseChange_one_tmul (x : R) :
    (D.baseChange B).charpoly (1 ⊗ₜ x) = (D.charpoly x).map (algebraMap A B) := by
  simp [charpoly_eq_sum, Polynomial.map_sum]

/-- Extending the determinant of a matrix representation gives the determinant of the
scalar-extended representation. -/
@[simp]
theorem algHomDet_baseChange {n : Type*} [Fintype n] [DecidableEq n]
    (ρ : R →ₐ[A] Matrix n n A) :
    (algHomDet ρ).baseChange B = algHomDet
      ((Algebra.matrixBaseChangeAlgEquiv A B n).toAlgHom.comp
        (Algebra.TensorProduct.map (AlgHom.id B B) ρ)) := by
  ext S _ _ x
  let : CommRing S := (algebraMap B S).commSemiringToCommRing
  let : Algebra A S := Algebra.compHom S (algebraMap A B)
  let : IsScalarTower A B S := IsScalarTower.of_algebraMap_eq' rfl
  simp only [PolynomialLaw.toFun'_eq_toFun]
  apply (Algebra.TensorProduct.rid B S S).injective
  rw [rid_toFun_baseChange, algHomDet_toFun, algHomDet_toFun,
    Algebra.TensorProduct.rid_tmul, Algebra.TensorProduct.rid_tmul, one_smul, one_smul]
  congr 1
  exact AlgHom.congr_fun
    (Algebra.matrixBaseChangeAlgEquiv_comp_map_comp_baseChangeTowerAlgEquiv A B R S n ρ) x

end Ring

end TauCeti.Determinant
