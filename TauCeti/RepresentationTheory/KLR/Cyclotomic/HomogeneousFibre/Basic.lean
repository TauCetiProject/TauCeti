/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.KLR.Cyclotomic.BaseChange.Basic
public import TauCeti.RepresentationTheory.KLR.Parameters.Universal.Homogeneous

/-!
# The homogeneous fiber of the universal cyclotomic algebra

Reducing the universal filtered cyclotomic algebra modulo the action of the strictly
lower-weight parameters gives the universal homogeneous cyclotomic algebra. The comparison
requires no flatness or projectivity: it specializes
`TauCeti.KLR.CyclotomicQuiverHeckeAlgebra.quotientKerEquiv`, which reduces a cyclotomic
quotient along any surjective coefficient map, to the projection onto homogeneous coefficients.
In particular the kernel of reduction is exactly the positive coefficient ideal times the
algebra, rather than merely containing that submodule.

## References

* S.-J. Kang and M. Kashiwara, *Categorification of highest weight modules via
  Khovanov–Lauda–Rouquier algebras*, §3 and §4, for cyclotomic algebras over graded bases.
-/

public section

noncomputable section

namespace TauCeti.KLR.CyclotomicQuiverHeckeAlgebra

variable {I : Type*} [Fintype I] [DecidableEq I] (A : SymmetrizableDatum I)
  (n : ℕ) (Λ : I → ℕ)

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
def homogeneousFiberEquiv :
    (CyclotomicQuiverHeckeAlgebra (Parameters.universalFiltered A) n Λ ⧸
      (HomogeneousCoefficients.positiveIdeal A • ⊤ : Submodule (FilteredCoefficients A)
        (CyclotomicQuiverHeckeAlgebra (Parameters.universalFiltered A) n Λ)))
      ≃ₗ[HomogeneousCoefficients A]
        CyclotomicQuiverHeckeAlgebra (Parameters.universalHomogeneous A) n Λ :=
  (Submodule.quotEquivOfEq _ _ (by rw [← HomogeneousCoefficients.ker_project]; rfl) ≪≫ₗ
    quotientKerEquiv (Parameters.map_universalFiltered_project A)
      (HomogeneousCoefficients.project_surjective A)).restrictScalars (HomogeneousCoefficients A)

/-- On a quotient representative the fiber comparison reduces coefficients. -/
@[simp]
theorem homogeneousFiberEquiv_mk
    (x : CyclotomicQuiverHeckeAlgebra (Parameters.universalFiltered A) n Λ) :
    homogeneousFiberEquiv A n Λ (Submodule.Quotient.mk x) =
      map (HomogeneousCoefficients.project A) (Parameters.map_universalFiltered_project A) x :=
  quotientKerEquiv_mk (Parameters.map_universalFiltered_project A)
    (HomogeneousCoefficients.project_surjective A) x

/-- The inverse fiber comparison sends a reduced element back to its quotient class. -/
@[simp]
theorem homogeneousFiberEquiv_symm_map
    (x : CyclotomicQuiverHeckeAlgebra (Parameters.universalFiltered A) n Λ) :
    (homogeneousFiberEquiv A n Λ).symm
      (map (HomogeneousCoefficients.project A) (Parameters.map_universalFiltered_project A) x) =
        Submodule.Quotient.mk x := by
  rw [LinearEquiv.symm_apply_eq, homogeneousFiberEquiv_mk]

/-- Every homogeneous cyclotomic element lifts to the universal filtered algebra. -/
theorem map_project_surjective : Function.Surjective
    (map (n := n) (Λ := Λ) (HomogeneousCoefficients.project A)
      (Parameters.map_universalFiltered_project A)) :=
  map_surjective _ _ (HomogeneousCoefficients.project_surjective A)

/-- Homogeneous reduction kills exactly the submodule generated by strictly lower-weight
coefficients. -/
@[simp]
theorem map_project_eq_zero_iff
    (x : CyclotomicQuiverHeckeAlgebra (Parameters.universalFiltered A) n Λ) :
    map (HomogeneousCoefficients.project A) (Parameters.map_universalFiltered_project A) x = 0 ↔
      x ∈ (HomogeneousCoefficients.positiveIdeal A • ⊤ : Submodule (FilteredCoefficients A)
        (CyclotomicQuiverHeckeAlgebra (Parameters.universalFiltered A) n Λ)) := by
  rw [map_eq_zero_iff _ _ (HomogeneousCoefficients.project_surjective A),
    HomogeneousCoefficients.ker_project]

end TauCeti.KLR.CyclotomicQuiverHeckeAlgebra
