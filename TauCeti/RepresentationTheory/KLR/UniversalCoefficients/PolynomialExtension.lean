/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.KLR.UniversalCoefficients.Homogeneous
public import TauCeti.RingTheory.MvPolynomial.Basic

/-!
# Filtered coefficients as a polynomial extension of homogeneous coefficients

The universal filtered coefficient ring is a polynomial algebra over the universal
homogeneous coefficient ring. Its variables are precisely the lower parameters whose
weights are strictly smaller than the leading weight. Under this description homogeneous
reduction is evaluation at zero, and the monomials in the strictly lower parameters form
a basis over the homogeneous ring.

This separates the coefficient extension from the deformation of a cyclotomic quiver Hecke
algebra: tensoring with filtered coefficients is extension along an explicit free algebra.
No finiteness assumption on the set of colours is needed.

## References

* S.-J. Kang and M. Kashiwara, *Categorification of highest weight modules via
  Khovanov–Lauda–Rouquier algebras*, §3, for the degrees of the parameters over a graded base.
* R. Rouquier, *Quiver Hecke algebras and 2-Lie algebras*, §3.3.3, for universal parameters.
-/

public section

noncomputable section

namespace TauCeti.KLR

variable {I : Type*} (A : SymmetrizableDatum I)

namespace FilteredCoefficients

private def polynomialToFiltered :
    MvPolynomial (StrictLowerIndex A) (HomogeneousCoefficients A) →ₐ[HomogeneousCoefficients A]
      FilteredCoefficients A :=
  MvPolynomial.aeval (fun a => lowerVar A a.val)

open Classical in
private def filteredToPolynomial :
    FilteredCoefficients A →+*
      MvPolynomial (StrictLowerIndex A) (HomogeneousCoefficients A) :=
  lift A
    (fun a => Units.map MvPolynomial.C.toMonoidHom (HomogeneousCoefficients.unit A a))
    (fun a => if h : a.val.IsHomogeneous then
        MvPolynomial.C (HomogeneousCoefficients.lowerVar A ⟨a, h⟩)
      else MvPolynomial.X ⟨a, h⟩)

private theorem filteredToPolynomial_embed (x : HomogeneousCoefficients A) :
    filteredToPolynomial A (HomogeneousCoefficients.embed A x) = MvPolynomial.C x := by
  have h : (filteredToPolynomial A).comp (HomogeneousCoefficients.embed A) = MvPolynomial.C := by
    apply HomogeneousCoefficients.hom_ext A
      (R := MvPolynomial (StrictLowerIndex A) (HomogeneousCoefficients A))
    · intro a
      simp [filteredToPolynomial]
    · intro a
      simp [filteredToPolynomial]
  exact RingHom.congr_fun h x

private theorem polynomialToFiltered_comp_filteredToPolynomial :
    (polynomialToFiltered A).toRingHom.comp (filteredToPolynomial A) = RingHom.id _ := by
  apply hom_ext
  · intro a
    simp [filteredToPolynomial, polynomialToFiltered]
  · intro a
    by_cases h : a.val.IsHomogeneous <;>
      simp [filteredToPolynomial, polynomialToFiltered, h]

private theorem filteredToPolynomial_comp_polynomialToFiltered :
    (filteredToPolynomial A).comp (polynomialToFiltered A).toRingHom = RingHom.id _ := by
  apply MvPolynomial.ringHom_ext
  · intro x
    simp [polynomialToFiltered, filteredToPolynomial_embed]
  · intro a
    simp [polynomialToFiltered, filteredToPolynomial]

/-- Filtered coefficients are a polynomial algebra over homogeneous coefficients, in the
strictly lower-weight parameters. -/
def mvPolynomialEquiv :
    MvPolynomial (StrictLowerIndex A) (HomogeneousCoefficients A) ≃ₐ[HomogeneousCoefficients A]
      FilteredCoefficients A :=
  { polynomialToFiltered A with
    invFun := filteredToPolynomial A
    left_inv := RingHom.congr_fun (filteredToPolynomial_comp_polynomialToFiltered A)
    right_inv := RingHom.congr_fun (polynomialToFiltered_comp_filteredToPolynomial A) }

/-- The polynomial presentation is evaluation at the strictly lower-weight parameters. -/
theorem mvPolynomialEquiv_toAlgHom :
    (mvPolynomialEquiv A).toAlgHom = MvPolynomial.aeval (fun a => lowerVar A a.val) := (rfl)

/-- A polynomial is sent to its evaluation at the strictly lower-weight parameters. -/
theorem mvPolynomialEquiv_apply
    (p : MvPolynomial (StrictLowerIndex A) (HomogeneousCoefficients A)) :
    mvPolynomialEquiv A p = MvPolynomial.aeval (fun a => lowerVar A a.val) p := by
  rw [← mvPolynomialEquiv_toAlgHom, AlgEquiv.toAlgHom_apply]

/-- Constants in the polynomial presentation are the embedded homogeneous coefficients. -/
@[simp]
theorem mvPolynomialEquiv_C (x : HomogeneousCoefficients A) :
    mvPolynomialEquiv A (MvPolynomial.C x) = HomogeneousCoefficients.embed A x := by
  rw [MvPolynomial.C_eq_algebraMap, AlgEquiv.commutes,
    HomogeneousCoefficients.algebraMap_eq_embed]

/-- Each polynomial variable is its corresponding strictly lower-weight parameter. -/
@[simp]
theorem mvPolynomialEquiv_X (a : StrictLowerIndex A) :
    mvPolynomialEquiv A (MvPolynomial.X a) = lowerVar A a.val := by
  rw [mvPolynomialEquiv_apply, MvPolynomial.aeval_X]

/-- The inverse presentation sends included homogeneous coefficients to constants. -/
@[simp]
theorem mvPolynomialEquiv_symm_embed (x : HomogeneousCoefficients A) :
    (mvPolynomialEquiv A).symm (HomogeneousCoefficients.embed A x) = MvPolynomial.C x := by
  rw [AlgEquiv.symm_apply_eq, mvPolynomialEquiv_C]

/-- The inverse presentation sends each leading unit to a constant. -/
@[simp]
theorem mvPolynomialEquiv_symm_unit (a : LeadingIndex A) :
    (mvPolynomialEquiv A).symm (unit A a) =
      MvPolynomial.C (HomogeneousCoefficients.unit A a : HomogeneousCoefficients A) := by
  rw [AlgEquiv.symm_apply_eq, mvPolynomialEquiv_C, HomogeneousCoefficients.embed_unit]

/-- The inverse presentation sends each homogeneous lower parameter to a constant. -/
@[simp]
theorem mvPolynomialEquiv_symm_lowerVar_of_isHomogeneous {a : FilteredLowerIndex A}
    (h : a.val.IsHomogeneous) :
    (mvPolynomialEquiv A).symm (lowerVar A a) =
      MvPolynomial.C (HomogeneousCoefficients.lowerVar A ⟨a, h⟩) := by
  rw [AlgEquiv.symm_apply_eq, mvPolynomialEquiv_C, HomogeneousCoefficients.embed_lowerVar]

/-- The inverse presentation sends every strictly lower-weight parameter to its variable. -/
@[simp]
theorem mvPolynomialEquiv_symm_lowerVar_of_not_isHomogeneous {a : FilteredLowerIndex A}
    (h : ¬a.val.IsHomogeneous) :
    (mvPolynomialEquiv A).symm (lowerVar A a) = MvPolynomial.X ⟨a, h⟩ := by
  rw [AlgEquiv.symm_apply_eq, mvPolynomialEquiv_X]

/-- Monomials in the strictly lower parameters form a basis of filtered coefficients over
homogeneous coefficients. -/
def monomialBasis : Module.Basis (StrictLowerIndex A →₀ ℕ)
    (HomogeneousCoefficients A) (FilteredCoefficients A) :=
  (MvPolynomial.basisMonomials (StrictLowerIndex A) (HomogeneousCoefficients A)).map
    (mvPolynomialEquiv A).toLinearEquiv

/-- The basis element at an exponent vector is the corresponding parameter monomial. -/
@[simp]
theorem monomialBasis_apply (d : StrictLowerIndex A →₀ ℕ) :
    monomialBasis A d = d.prod (fun a m => lowerVar A a.val ^ m) := by
  rw [monomialBasis, Module.Basis.map_apply, MvPolynomial.coe_basisMonomials,
    AlgEquiv.toLinearEquiv_apply, mvPolynomialEquiv_apply, MvPolynomial.aeval_monomial,
    map_one, one_mul]

/-- Monomial coordinates are the coefficients in the polynomial presentation. -/
@[simp]
theorem monomialBasis_repr (x : FilteredCoefficients A) (d : StrictLowerIndex A →₀ ℕ) :
    (monomialBasis A).repr x d = ((mvPolynomialEquiv A).symm x).coeff d := by
  rw [monomialBasis, Module.Basis.map_repr, LinearEquiv.trans_apply,
    AlgEquiv.coe_symm_toLinearEquiv, MvPolynomial.basisMonomials_repr_apply]

/-- Filtered coefficients are free over homogeneous coefficients. -/
instance : Module.Free (HomogeneousCoefficients A) (FilteredCoefficients A) :=
  Module.Free.of_basis (monomialBasis A)

end FilteredCoefficients

namespace HomogeneousCoefficients

open FilteredCoefficients (mvPolynomialEquiv mvPolynomialEquiv_X)

/-- Homogeneous reduction is evaluation at zero in the strictly lower parameters. -/
theorem projectAlgHom_comp_mvPolynomialEquiv :
    (projectAlgHom A).comp (mvPolynomialEquiv A).toAlgHom = MvPolynomial.aeval 0 := by
  apply MvPolynomial.algHom_ext
  intro a
  simp

/-- Homogeneous reduction is evaluation at zero in the strictly lower parameters. -/
@[simp]
theorem project_mvPolynomialEquiv
    (p : MvPolynomial (StrictLowerIndex A) (HomogeneousCoefficients A)) :
    project A (mvPolynomialEquiv A p) = MvPolynomial.eval 0 p := by
  rw [← MvPolynomial.coe_aeval_eq_eval, ← projectAlgHom_comp_mvPolynomialEquiv, ← coe_projectAlgHom]
  rfl

end HomogeneousCoefficients

end TauCeti.KLR
