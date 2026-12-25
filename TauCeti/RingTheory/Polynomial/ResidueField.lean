/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
public import Mathlib.RingTheory.Algebraic.Defs
public import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
import Mathlib.RingTheory.Localization.Integral
import Mathlib.RingTheory.Polynomial.Tower

/-!
# Residue fields of primes of a polynomial ring

Let `Q` be a prime of `A[X]` lying over the prime `p` of `A`, and give `κ(Q)` a `κ(p)`-algebra
structure compatible with `A`, such as the one given by `Ideal.ResidueField.map`. Then `κ(Q)` is
generated over `κ(p)` by the image of `X`, and that image is transcendental over `κ(p)` exactly
when `Q = p A[X]`: otherwise an element of `Q` outside `p A[X]` reduces to a nonzero polynomial
over `κ(p)` vanishing at it.

For `Q = p A[X]` this is the residue-field form of Mathlib's `Polynomial.residueFieldMapCAlgEquiv`,
which identifies the localization-level residue field of `p A[X]` with the rational function field
over `κ(p)`.

## Main results

* `Polynomial.adjoin_algebraMap_X_residueField_eq_top`: `κ(Q)` is generated over `κ(p)` by the
  image of `X`.
* `Polynomial.isAlgebraic_algebraMap_X_residueField_of_ne`: if `Q ≠ p A[X]`, the image of `X` is
  algebraic over `κ(p)`.
* `Polynomial.transcendental_algebraMap_X_residueField_of_eq`: if `Q = p A[X]`, the image of `X`
  is transcendental over `κ(p)`.
-/

public section

open Polynomial

namespace Polynomial

variable {A : Type*} [CommRing A] (p : Ideal A) [p.IsPrime] (Q : Ideal A[X]) [Q.IsPrime]
  [Algebra p.ResidueField Q.ResidueField]
  [IsScalarTower A p.ResidueField Q.ResidueField]

/-- The residue field of a prime of `A[X]` lying over `p` is generated over `κ(p)` by the image
of `X`. -/
theorem adjoin_algebraMap_X_residueField_eq_top :
    IntermediateField.adjoin p.ResidueField {algebraMap A[X] Q.ResidueField X} = ⊤ := by
  set E := IntermediateField.adjoin p.ResidueField {algebraMap A[X] Q.ResidueField X}
  have hmem (f : A[X]) : algebraMap A[X] Q.ResidueField f ∈ E := by
    induction f using Polynomial.induction_on with
    | C a =>
      rw [← Polynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply,
        IsScalarTower.algebraMap_apply A p.ResidueField]
      exact E.algebraMap_mem _
    | add f g hf hg => rw [map_add]; exact add_mem hf hg
    | monomial n a h =>
      rw [pow_succ, ← mul_assoc, map_mul]
      exact mul_mem h (IntermediateField.mem_adjoin_simple_self _ _)
  refine eq_top_iff.mpr fun z _ ↦ ?_
  obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := A[X] ⧸ Q) z
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
  rw [Ideal.algebraMap_quotient_residueField_mk, Ideal.algebraMap_quotient_residueField_mk]
  exact div_mem (hmem a) (hmem b)

variable {p Q}

/-- If a prime `Q` of `A[X]` lying over `p` is larger than `p A[X]`, the image of `X` in `κ(Q)` is
algebraic over `κ(p)`: an element of `Q` outside `p A[X]` gives a nonzero polynomial over `κ(p)`
vanishing at it. -/
theorem isAlgebraic_algebraMap_X_residueField_of_ne [Q.LiesOver p] (hQ : Q ≠ p.map C) :
    IsAlgebraic p.ResidueField (algebraMap A[X] Q.ResidueField X) := by
  have hle : p.map C ≤ Q := Ideal.map_le_iff_le_comap.mpr (Ideal.over_def Q p).le
  obtain ⟨f, hfQ, hfp⟩ := exists_mem_notMem_of_lt (lt_of_le_of_ne hle (Ne.symm hQ))
  obtain ⟨n, hn⟩ : ∃ n, f.coeff n ∉ p := by simpa [Ideal.mem_map_C_iff] using hfp
  refine ⟨f.map (algebraMap A p.ResidueField), fun h ↦ hn ?_, ?_⟩
  · rw [← Ideal.algebraMap_residueField_eq_zero, ← coeff_map, h, coeff_zero]
  · rw [aeval_map_algebraMap, aeval_algebraMap_apply, aeval_X_left_apply,
      Ideal.algebraMap_residueField_eq_zero]
    exact hfQ

/-- The image of `X` in the residue field of `p A[X]` is transcendental over `κ(p)`. -/
theorem transcendental_algebraMap_X_residueField_of_eq (hQ : Q = p.map C) :
    Transcendental p.ResidueField (algebraMap A[X] Q.ResidueField X) := by
  let : Algebra (A ⧸ p) Q.ResidueField :=
    ((algebraMap p.ResidueField Q.ResidueField).comp (algebraMap (A ⧸ p) p.ResidueField)).toAlgebra
  have : IsScalarTower (A ⧸ p) p.ResidueField Q.ResidueField := .of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower A (A ⧸ p) Q.ResidueField := .of_algebraMap_eq fun a ↦ by
    rw [IsScalarTower.algebraMap_apply A p.ResidueField Q.ResidueField,
      IsScalarTower.algebraMap_apply A (A ⧸ p) p.ResidueField]
    rfl
  rw [Transcendental, ← IsFractionRing.isAlgebraic_iff (A ⧸ p) p.ResidueField]
  rintro ⟨g, hg0, hg⟩
  obtain ⟨f, rfl⟩ := Polynomial.map_surjective (Ideal.Quotient.mk p) Ideal.Quotient.mk_surjective g
  refine hg0 ?_
  ext n
  have hf : f ∈ Q := by
    rw [← Ideal.algebraMap_residueField_eq_zero, ← aeval_X_left_apply f, ← aeval_algebraMap_apply,
      ← aeval_map_algebraMap (A ⧸ p)]
    exact hg
  rw [hQ, Ideal.mem_map_C_iff] at hf
  rw [coeff_map, coeff_zero, Ideal.Quotient.eq_zero_iff_mem]
  exact hf n

end Polynomial
