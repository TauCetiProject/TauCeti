/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.KLR.Cyclotomic.BaseChange
public import TauCeti.RepresentationTheory.KLR.Parameters.Universal.Homogeneous
public import Mathlib.LinearAlgebra.TensorProduct.Quotient

/-!
# The homogeneous fibre of the universal cyclotomic algebra

Reducing the universal filtered cyclotomic algebra modulo the action of the strictly
lower-weight parameters gives the universal homogeneous cyclotomic algebra. The comparison
requires no flatness or projectivity: it follows from scalar extension of the cyclotomic
presentation. In particular its kernel is exactly the positive coefficient ideal times the
algebra, rather than merely containing that submodule.

## References

* S.-J. Kang and M. Kashiwara, *Categorification of highest weight modules via
  Khovanov–Lauda–Rouquier algebras*, §3 and §4, for cyclotomic algebras over graded bases.
-/

public section

noncomputable section

open scoped TensorProduct

namespace TauCeti.KLR.CyclotomicQuiverHeckeAlgebra

variable {I : Type*} [Fintype I] [DecidableEq I] (A : SymmetrizableDatum I)
  (n : ℕ) (Λ : I → ℕ)

private local instance reductionAlgebra :
    Algebra (FilteredCoefficients A) (HomogeneousCoefficients A) :=
  (HomogeneousCoefficients.project A).toAlgebra

private local instance reducedCyclotomicAlgebra :
    Algebra (FilteredCoefficients A)
      (CyclotomicQuiverHeckeAlgebra (Parameters.universalHomogeneous A) n Λ) :=
  Algebra.compHom _ (HomogeneousCoefficients.project A)

private local instance reducedCyclotomicTower :
    IsScalarTower (FilteredCoefficients A) (HomogeneousCoefficients A)
      (CyclotomicQuiverHeckeAlgebra (Parameters.universalHomogeneous A) n Λ) :=
  IsScalarTower.of_algebraMap_eq' rfl

private def coefficientFibreEquiv :
    (FilteredCoefficients A ⧸ HomogeneousCoefficients.positiveIdeal A)
      ≃ₐ[FilteredCoefficients A] HomogeneousCoefficients A :=
  AlgEquiv.ofCommutes (HomogeneousCoefficients.quotientPositiveIdealEquiv A)
    (HomogeneousCoefficients.quotientPositiveIdealEquiv_mk A)

private def fibreEquiv :
    (CyclotomicQuiverHeckeAlgebra (Parameters.universalFiltered A) n Λ ⧸
      (HomogeneousCoefficients.positiveIdeal A • ⊤ : Submodule (FilteredCoefficients A)
        (CyclotomicQuiverHeckeAlgebra (Parameters.universalFiltered A) n Λ)))
      ≃ₗ[FilteredCoefficients A]
        CyclotomicQuiverHeckeAlgebra (Parameters.universalHomogeneous A) n Λ :=
  let e : HomogeneousCoefficients A ⊗[FilteredCoefficients A]
      CyclotomicQuiverHeckeAlgebra (Parameters.universalFiltered A) n Λ
        ≃ₐ[HomogeneousCoefficients A]
          CyclotomicQuiverHeckeAlgebra (Parameters.universalHomogeneous A) n Λ :=
    baseChangeAlgEquiv (Parameters.map_universalFiltered_project A)
  let f := TensorProduct.congr (coefficientFibreEquiv A).toLinearEquiv
    (LinearEquiv.refl (FilteredCoefficients A)
      (CyclotomicQuiverHeckeAlgebra (Parameters.universalFiltered A) n Λ))
  (TensorProduct.quotTensorEquivQuotSMul _ _).symm ≪≫ₗ f ≪≫ₗ
    (AlgEquiv.toLinearEquiv (R := HomogeneousCoefficients A) e).restrictScalars
      (FilteredCoefficients A)

private theorem fibreEquiv_mk
    (x : CyclotomicQuiverHeckeAlgebra (Parameters.universalFiltered A) n Λ) :
    fibreEquiv A n Λ (Submodule.Quotient.mk x) =
      map (HomogeneousCoefficients.project A) (Parameters.map_universalFiltered_project A) x := by
  have hp : algebraMap (FilteredCoefficients A) (HomogeneousCoefficients A) =
      HomogeneousCoefficients.project A := rfl
  simp only [fibreEquiv, LinearEquiv.trans_apply,
    TensorProduct.quotTensorEquivQuotSMul_symm_mk, TensorProduct.congr_tmul,
    LinearEquiv.refl_apply, AlgEquiv.toLinearEquiv_apply,
    LinearEquiv.restrictScalars_apply, baseChangeAlgEquiv_tmul, hp]
  rw [map_one]
  exact one_smul (HomogeneousCoefficients A)
    (map (HomogeneousCoefficients.project A) (Parameters.map_universalFiltered_project A) x)

/-- Homogeneous coefficients act on the universal filtered cyclotomic algebra by inclusion. -/
instance instAlgebraHomogeneousCoefficients :
    Algebra (HomogeneousCoefficients A)
      (CyclotomicQuiverHeckeAlgebra (Parameters.universalFiltered A) n Λ) :=
  Algebra.compHom _ (HomogeneousCoefficients.embed A)

/-- Inclusion of homogeneous coefficients factors through the filtered coefficient ring. -/
instance instIsScalarTowerHomogeneousCoefficients :
    IsScalarTower (HomogeneousCoefficients A) (FilteredCoefficients A)
      (CyclotomicQuiverHeckeAlgebra (Parameters.universalFiltered A) n Λ) :=
  IsScalarTower.of_algebraMap_eq' rfl

private local instance homogeneousCyclotomicTower :
    IsScalarTower (HomogeneousCoefficients A) (FilteredCoefficients A)
      (CyclotomicQuiverHeckeAlgebra (Parameters.universalHomogeneous A) n Λ) :=
  IsScalarTower.of_algebraMap_eq' (by
    apply RingHom.ext
    intro b
    exact congrArg (algebraMap (HomogeneousCoefficients A) _)
      (HomogeneousCoefficients.project_embed A b).symm)

/-- The universal filtered cyclotomic algebra modulo the positive coefficient ideal is the
universal homogeneous cyclotomic algebra, as a module over homogeneous coefficients. -/
def homogeneousFibreEquiv :
    (CyclotomicQuiverHeckeAlgebra (Parameters.universalFiltered A) n Λ ⧸
      (HomogeneousCoefficients.positiveIdeal A • ⊤ : Submodule (FilteredCoefficients A)
        (CyclotomicQuiverHeckeAlgebra (Parameters.universalFiltered A) n Λ)))
      ≃ₗ[HomogeneousCoefficients A]
        CyclotomicQuiverHeckeAlgebra (Parameters.universalHomogeneous A) n Λ :=
  (fibreEquiv A n Λ).restrictScalars (HomogeneousCoefficients A)

/-- On a quotient representative the fibre comparison reduces coefficients. -/
@[simp]
theorem homogeneousFibreEquiv_mk
    (x : CyclotomicQuiverHeckeAlgebra (Parameters.universalFiltered A) n Λ) :
    homogeneousFibreEquiv A n Λ (Submodule.Quotient.mk x) =
      map (HomogeneousCoefficients.project A) (Parameters.map_universalFiltered_project A) x :=
  fibreEquiv_mk A n Λ x

/-- The inverse fibre comparison sends a reduced element back to its quotient class. -/
@[simp]
theorem homogeneousFibreEquiv_symm_map
    (x : CyclotomicQuiverHeckeAlgebra (Parameters.universalFiltered A) n Λ) :
    (homogeneousFibreEquiv A n Λ).symm
      (map (HomogeneousCoefficients.project A) (Parameters.map_universalFiltered_project A) x) =
        Submodule.Quotient.mk x := by
  rw [LinearEquiv.symm_apply_eq, homogeneousFibreEquiv_mk]

/-- Every homogeneous cyclotomic element lifts to the universal filtered algebra. -/
theorem map_project_surjective : Function.Surjective
    (map (n := n) (Λ := Λ) (HomogeneousCoefficients.project A)
      (Parameters.map_universalFiltered_project A)) := by
  intro y
  obtain ⟨z, rfl⟩ := (homogeneousFibreEquiv A n Λ).surjective y
  obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective
    (HomogeneousCoefficients.positiveIdeal A • ⊤ : Submodule (FilteredCoefficients A)
      (CyclotomicQuiverHeckeAlgebra (Parameters.universalFiltered A) n Λ)) z
  exact ⟨x, (homogeneousFibreEquiv_mk A n Λ x).symm⟩

/-- Homogeneous reduction kills exactly the submodule generated by strictly lower-weight
coefficients. -/
@[simp]
theorem map_project_eq_zero_iff
    (x : CyclotomicQuiverHeckeAlgebra (Parameters.universalFiltered A) n Λ) :
    map (HomogeneousCoefficients.project A) (Parameters.map_universalFiltered_project A) x = 0 ↔
      x ∈ (HomogeneousCoefficients.positiveIdeal A • ⊤ : Submodule (FilteredCoefficients A)
        (CyclotomicQuiverHeckeAlgebra (Parameters.universalFiltered A) n Λ)) := by
  rw [← homogeneousFibreEquiv_mk A n Λ x,
    map_eq_zero_iff _ (homogeneousFibreEquiv A n Λ).injective]
  exact Submodule.Quotient.mk_eq_zero _

end TauCeti.KLR.CyclotomicQuiverHeckeAlgebra
