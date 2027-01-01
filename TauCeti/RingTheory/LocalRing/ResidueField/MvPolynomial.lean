/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
public import Mathlib.FieldTheory.Separable
public import Mathlib.RingTheory.Ideal.Maps
public import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
import TauCeti.Algebra.Field.Subfield.Basic
import TauCeti.Algebra.MvPolynomial.Eval
import TauCeti.RingTheory.LocalRing.ResidueField.Ideal

/-!
# Residue fields of polynomial rings at the kernel of an evaluation

Let `F / k` be a field extension and `x` a family of elements of `F`. Let `R` be a ring with a map
to `k` whose image generates `k` as a field, for instance a surjection `R → k` or the inclusion of a
domain in its field of fractions. The kernel of the evaluation `R[X] → F` at `x` is a prime ideal.
This file identifies its residue field with `k(x)`.

## Main definitions

* `MvPolynomial.residueFieldKerAevalEquiv`: the isomorphism from the residue field of `R[X]` at the
  kernel of the evaluation at `x` to `k(x)`.

## Main results

* `MvPolynomial.exists_algebra_residueField_ker_aeval`: if `F` is finite and separable over `k(x)`,
  then it is finite and separable over this residue field.
-/

public section

namespace MvPolynomial

variable {R k F σ : Type*} [CommRing R] [Field k] [Field F] [Algebra R k] [Algebra k F]
  [Algebra R F] [IsScalarTower R k F]

-- The kernel of an evaluation with values in a field is prime, so it has a residue field.
attribute [local instance] RingHom.ker_isPrime

/-- The embedding in `F` of the residue field of `R[X]` at the kernel of the evaluation at `x`. -/
private noncomputable def residueHom (x : σ → F) :
    (RingHom.ker (aeval (R := R) x : MvPolynomial σ R →+* F)).ResidueField →+* F :=
  Ideal.ResidueField.lift _ _ le_rfl fun a ha ↦ by
    rw [Ideal.mem_primeCompl_iff, RingHom.mem_ker] at ha
    rw [Submonoid.mem_comap, IsUnit.mem_submonoid_iff]
    exact isUnit_iff_ne_zero.mpr ha

private theorem residueHom_algebraMap (x : σ → F) (a : MvPolynomial σ R) :
    residueHom (R := R) x (algebraMap _ _ a) = aeval x a :=
  Ideal.ResidueField.lift_algebraMap ..

private theorem fieldRange_residueHom (h : Subfield.closure (Set.range (algebraMap R k)) = ⊤)
    (x : σ → F) : (residueHom (R := R) x).fieldRange =
      (IntermediateField.adjoin k (Set.range x)).toSubfield := by
  have hk : Subfield.closure (Set.range (algebraMap R F)) = (algebraMap k F).fieldRange := by
    rw [← Subfield.map_top, ← h, RingHom.map_field_closure, ← Set.range_comp, ← RingHom.coe_comp,
      ← IsScalarTower.algebraMap_eq]
  refine (Ideal.ResidueField.fieldRange_lift ..).trans ?_
  rw [RingHom.coe_coe, TauCeti.subfieldClosure_range_aeval, IntermediateField.adjoin_toSubfield,
    Subfield.closure_union, Subfield.closure_union, hk, ← RingHom.coe_fieldRange,
    Subfield.closure_eq]

/-- Let `F / k` be a field extension and `R` a ring whose image in `k` generates `k` as a field. The
residue field of `R[X]` at the kernel of the evaluation at a family `x` in `F` is `k(x)`. -/
noncomputable def residueFieldKerAevalEquiv
    (h : Subfield.closure (Set.range (algebraMap R k)) = ⊤) (x : σ → F) :
    (RingHom.ker (aeval (R := R) x : MvPolynomial σ R →+* F)).ResidueField ≃+*
      IntermediateField.adjoin k (Set.range x) :=
  (residueHom (R := R) x).rangeRestrictFieldEquiv.trans
    (RingEquiv.subfieldCongr (fieldRange_residueHom h x))

/-- `MvPolynomial.residueFieldKerAevalEquiv` sends the class of a polynomial to its value at `x`. -/
@[simp]
theorem coe_residueFieldKerAevalEquiv_algebraMap
    (h : Subfield.closure (Set.range (algebraMap R k)) = ⊤) (x : σ → F) (a : MvPolynomial σ R) :
    (residueFieldKerAevalEquiv h x (algebraMap _ _ a) : F) = aeval x a := by
  rw [residueFieldKerAevalEquiv, RingEquiv.trans_apply, RingEquiv.coe_subfieldCongr_apply,
    RingHom.rangeRestrictFieldEquiv_apply_coe, residueHom_algebraMap]

/-- **Transfer of finiteness and separability to the residue field.** Let `F / k` be a field
extension and `R` a ring whose image in `k` generates `k` as a field. If `F` is finite and separable
over `k(x)`, then it is so over the residue field `κ` of `R[X]` at the kernel of the evaluation at
`x`, for the algebra structure in which the class of a polynomial acts through its value at `x`. -/
theorem exists_algebra_residueField_ker_aeval
    (h : Subfield.closure (Set.range (algebraMap R k)) = ⊤) (x : σ → F)
    [Module.Finite (IntermediateField.adjoin k (Set.range x)) F]
    [Algebra.IsSeparable (IntermediateField.adjoin k (Set.range x)) F] :
    let κ := (RingHom.ker (aeval (R := R) x : MvPolynomial σ R →+* F)).ResidueField
    ∃ _ : Algebra κ F,
      (∀ a : MvPolynomial σ R, algebraMap κ F (algebraMap _ _ a) = aeval x a) ∧
      Module.Finite κ F ∧ Algebra.IsSeparable κ F := by
  intro κ
  let e := residueFieldKerAevalEquiv h x
  let _ := ((algebraMap (IntermediateField.adjoin k (Set.range x)) F).comp e.toRingHom).toAlgebra
  have he : (algebraMap κ F).comp e.symm.toRingHom =
      (RingEquiv.refl F).toRingHom.comp (algebraMap _ F) := by
    ext y
    simp [RingHom.algebraMap_toAlgebra]
  exact ⟨inferInstance, coe_residueFieldKerAevalEquiv_algebraMap h x,
    .of_equiv_equiv e.symm (.refl F) he, .of_equiv_equiv e.symm (.refl F) he⟩

end MvPolynomial
