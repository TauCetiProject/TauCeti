/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.HochschildCohomology.Normalized.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.RingTheory.Derivation.Basic
import TauCeti.Algebra.Homology.ModuleCat.Basic

/-!
# Determinant cocycles in normalized Hochschild cohomology

A tuple of derivations gives the cochain whose value on a tuple of algebra elements is the
determinant of their evaluations. It is a derivation in each input and hence a cocycle. It is
alternating and multilinear over the coefficient algebra in the derivations.

## Main declarations

* `TauCeti.detCochain` is the determinant cochain.
* `TauCeti.detCochainAlternating` is the alternating map in the tuple of derivations.
* `TauCeti.normalizedDetCocycle` is the corresponding cycle in the normalized complex.

## Main results

* `TauCeti.detCochain_mem_cocycles`: the determinant cochain is a Hochschild cocycle with
  coefficients in `A`.
* `TauCeti.detCochain_mem_normalized`: the determinant cochain is normalized, i.e. it vanishes
  whenever one of its arguments is `1`.
* `TauCeti.normalizedDetCocycle_apply`: the underlying cochain of the normalized determinant
  cycle evaluates to the determinant of the derivation evaluations.

## References

* V. Ginzburg, *Lectures on noncommutative geometry*, arXiv:math/0506603, §9.2.
* G. Hochschild, B. Kostant and A. Rosenberg, *Differential forms on regular affine algebras*,
  Trans. Amer. Math. Soc. 102 (1962), §5.
-/

public section

open CategoryTheory

namespace TauCeti

section Cochain

variable {k A : Type*} [CommSemiring k] [CommRing A] [Algebra k A] {n : ℕ}

/-- The determinant Hochschild cochain of a tuple of derivations. -/
noncomputable def detCochain (D : Fin n → Derivation k A A) : (Fin n → A) →ₘₗ[k] A :=
  (Matrix.detRowAlternating.toMultilinearMap.restrictScalars k).compLinearMap
    (fun _ ↦ LinearMap.pi fun j ↦ (D j).toLinearMap)

@[simp] lemma detCochain_apply (D : Fin n → Derivation k A A) (a : Fin n → A) :
    detCochain D a = (Matrix.of (fun i j ↦ D j (a i))).det := by
  simp only [detCochain, MultilinearMap.compLinearMap_apply, MultilinearMap.coe_restrictScalars,
    AlternatingMap.coe_multilinearMap, Matrix.det.eq_1]
  -- `Matrix.of` is the identity on the underlying function of rows.
  rfl

/-- The determinant cochain obeys the Leibniz rule in each argument. -/
lemma detCochain_update_mul (D : Fin n → Derivation k A A) (a : Fin n → A)
    (i : Fin n) (x y : A) :
    detCochain D (Function.update a i (x * y)) =
      x * detCochain D (Function.update a i y) + y * detCochain D (Function.update a i x) := by
  have h (z : A) : detCochain D (Function.update a i z) =
      ((Matrix.of fun i j ↦ D j (a i)).updateRow i fun j ↦ D j z).det := by
    rw [detCochain_apply]
    congr 1
    ext l j
    by_cases hl : l = i <;> simp [hl, Matrix.updateRow_apply]
  have hmul : (fun j ↦ D j (x * y)) =
      x • (fun j ↦ D j y) + y • (fun j ↦ D j x) := by
    ext j
    exact (D j).leibniz x y
  rw [h, h, h, hmul, Matrix.det_updateRow_add, Matrix.det_updateRow_smul,
    Matrix.det_updateRow_smul]

private noncomputable def derivationRows (a : Fin n → A) :
    Derivation k A A →ₗ[A] (Fin n → A) :=
  LinearMap.pi fun i ↦
    { toFun := fun D ↦ D (a i)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }

private lemma detCochain_eq_det_eval (D : Fin n → Derivation k A A) (a : Fin n → A) :
    detCochain D a =
      (Matrix.detRowAlternating.compLinearMap (derivationRows (k := k) a)) D := by
  rw [detCochain_apply, AlternatingMap.compLinearMap_apply]
  exact (Matrix.det_transpose _).symm

/-- The determinant cochain is alternating over the coefficient algebra in its derivations. -/
noncomputable def detCochainAlternating (n : ℕ) :
    Derivation k A A [⋀^Fin n]→ₗ[A] ((Fin n → A) →ₘₗ[k] A) where
  toFun := detCochain
  map_update_add' := by
    intro inst D i x y
    have : inst = instDecidableEqFin n := Subsingleton.elim _ _
    subst inst
    ext a
    simp only [add_apply, detCochain_eq_det_eval]
    exact (Matrix.detRowAlternating.compLinearMap (derivationRows (k := k) a)).map_update_add
      D i x y
  map_update_smul' := by
    intro inst D i c d
    have : inst = instDecidableEqFin n := Subsingleton.elim _ _
    subst inst
    ext a
    simp only [smul_apply, detCochain_eq_det_eval]
    exact (Matrix.detRowAlternating.compLinearMap (derivationRows (k := k) a)).map_update_smul
      D i c d
  map_eq_zero_of_eq' D i j h hij := by
    ext a
    rw [detCochain_eq_det_eval, zero_apply]
    exact (Matrix.detRowAlternating.compLinearMap (derivationRows (k := k) a)).map_eq_zero_of_eq
      D h hij

@[simp] lemma detCochainAlternating_apply (D : Fin n → Derivation k A A) :
    detCochainAlternating n D = detCochain D := by
  unfold detCochainAlternating
  rfl

lemma detCochain_zero_apply (D : Fin 0 → Derivation k A A) (a : Fin 0 → A) :
    detCochain D a = 1 := by
  rw [detCochain_apply]
  exact Matrix.det_isEmpty

/-- The determinant cochain is normalized because derivations annihilate the unit. -/
lemma detCochain_mem_normalized (D : Fin n → Derivation k A A) :
    detCochain D ∈ hochschildBimoduleNormalizedCochains k A A n := by
  rw [mem_hochschildBimoduleNormalizedCochains]
  intro a i hi
  rw [detCochain_apply]
  exact Matrix.det_eq_zero_of_row_eq_zero i (fun j ↦ by simp [hi])

/-- The determinant cochain of a tuple of derivations is a Hochschild cocycle with coefficients
in `A`. -/
lemma detCochain_mem_cocycles (D : Fin n → Derivation k A A) :
    detCochain D ∈ hochschildBimoduleCocycles k A A n :=
  mem_hochschildBimoduleCocycles_iff.mpr <|
    hochschildBimoduleCoboundary_eq_zero_of_update_mul (detCochain D) (detCochain_update_mul D)

end Cochain

section Normalized

variable {k A : Type*} [CommRing k] [CommRing A] [Algebra k A] {n : ℕ}

/-- The determinant cochain regarded as an element of the normalized Hochschild cochain complex. -/
noncomputable def normalizedDetCochain (D : Fin n → Derivation k A A) :
    (hochschildBimoduleNormalizedCochainComplex k A A).X n :=
  (hochschildBimoduleNormalizedCochainComplexXIso k A A n).inv
    ⟨detCochain D, detCochain_mem_normalized D⟩

@[simp] lemma normalizedDetCochain_coe (D : Fin n → Derivation k A A) :
    ((hochschildBimoduleNormalizedCochainComplexXIso k A A n).hom
      (normalizedDetCochain D) : (Fin n → A) →ₘₗ[k] A) = detCochain D := by
  rw [normalizedDetCochain, Iso.inv_hom_id_apply, Submodule.coe_mk]

@[simp] lemma normalizedDetCochain_d (D : Fin n → Derivation k A A) :
    (hochschildBimoduleNormalizedCochainComplex k A A).d n (n + 1) (normalizedDetCochain D) =
      0 := by
  rw [hochschildBimoduleNormalizedCochainComplex_d_eq_zero_iff, normalizedDetCochain,
    Iso.inv_hom_id_apply, Submodule.coe_mk]
  exact detCochain_mem_cocycles D

/-- The determinant cochain regarded as a cycle of the normalized Hochschild cochain complex. -/
noncomputable def normalizedDetCocycle (D : Fin n → Derivation k A A) :
    (hochschildBimoduleNormalizedCochainComplex k A A).cycles n :=
  (hochschildBimoduleNormalizedCochainComplex k A A).moduleCatCyclesMk
    (normalizedDetCochain D) (n + 1) (by simp) (normalizedDetCochain_d D)

@[simp] lemma iCycles_normalizedDetCocycle (D : Fin n → Derivation k A A) :
    (hochschildBimoduleNormalizedCochainComplex k A A).iCycles n (normalizedDetCocycle D) =
      normalizedDetCochain D :=
  HomologicalComplex.iCycles_moduleCatCyclesMk _ _ _ _ _ _

/-- Evaluating the underlying cochain of the normalized determinant cycle gives the determinant
of the derivation evaluations. -/
lemma normalizedDetCocycle_apply (D : Fin n → Derivation k A A) (a : Fin n → A) :
    ((hochschildBimoduleNormalizedCochainComplexXIso k A A n).hom
      ((hochschildBimoduleNormalizedCochainComplex k A A).iCycles n (normalizedDetCocycle D)) :
        (Fin n → A) →ₘₗ[k] A) a = (Matrix.of (fun i j ↦ D j (a i))).det := by
  rw [iCycles_normalizedDetCocycle, normalizedDetCochain_coe, detCochain_apply]

end Normalized

end TauCeti
