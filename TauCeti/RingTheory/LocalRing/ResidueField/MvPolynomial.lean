/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
public import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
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
-/

public section

namespace MvPolynomial

variable {R k F σ : Type*} [CommRing R] [Field k] [Field F] [Algebra R k] [Algebra k F]
  [Algebra R F] [IsScalarTower R k F]

/-- The kernel of an evaluation of polynomials in a field is a prime ideal. -/
instance isPrime_ker_aeval (x : σ → F) :
    (RingHom.ker (aeval (R := R) x : MvPolynomial σ R →+* F)).IsPrime :=
  RingHom.ker_isPrime _

/-- The embedding in `F` of the residue field of `R[X]` at the kernel of the evaluation at `x`. -/
private noncomputable def residueHom (x : σ → F) :
    (RingHom.ker (aeval (R := R) x : MvPolynomial σ R →+* F)).ResidueField →+* F :=
  Ideal.ResidueField.lift _ _ le_rfl fun _ ha ↦ isUnit_iff_ne_zero.mpr ha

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
  have hmem (y : F) : (∃ z, residueHom (R := R) x z = y) ↔
      y ∈ IntermediateField.adjoin k (Set.range x) :=
    SetLike.ext_iff.mp (fieldRange_residueHom h x) y
  .ofBijective ((residueHom x).codRestrict _ fun z ↦ (hmem _).mp ⟨z, rfl⟩)
    ⟨RingHom.injective _, fun y ↦ ((hmem _).mpr y.property).imp fun _ hz ↦ Subtype.ext hz⟩

/-- `MvPolynomial.residueFieldKerAevalEquiv` sends the class of a polynomial to its value at `x`. -/
@[simp]
theorem coe_residueFieldKerAevalEquiv_algebraMap
    (h : Subfield.closure (Set.range (algebraMap R k)) = ⊤) (x : σ → F) (a : MvPolynomial σ R) :
    (residueFieldKerAevalEquiv h x (algebraMap _ _ a) : F) = aeval x a :=
  residueHom_algebraMap x a

end MvPolynomial
