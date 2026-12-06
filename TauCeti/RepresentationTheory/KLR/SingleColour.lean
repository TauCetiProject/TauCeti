/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.KLR.Presentation
public import TauCeti.Algebra.NilHecke.Basic

import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NoncommRing

/-!
# The single-colour quiver Hecke algebra

When there is exactly one colour, the quiver Hecke presentation is the nilHecke presentation,
with the sign change `ψᵣ ↦ -∂ᵣ`. The isomorphism is constructed directly from the universal
properties of the two presented algebras, over every commutative coefficient ring and for
any number of strands. Neither a basis theorem nor a polynomial representation is needed.

## References

* R. Rouquier, *Quiver Hecke algebras and 2-Lie algebras*, §3.2.2.
* M. Khovanov and A. Lauda, *A diagrammatic approach to categorification of quantum groups I*,
  §2.2 (the nilHecke presentation).
-/

public section

noncomputable section

open MvPolynomial

namespace TauCeti.KLR.QuiverHeckeAlgebra

variable {I k : Type*} [Fintype I] [DecidableEq I] [CommRing k]
  {A : SymmetrizableDatum I} (P : Parameters A k) (n : ℕ)

/-- With one colour, the unique sequence idempotent is the unit. -/
@[simp]
theorem e_eq_one [Subsingleton I] (i : Fin n → I) : e (P := P) i = 1 := by
  let : Unique (Fin n → I) := { default := i, uniq := fun _ => Subsingleton.elim _ _ }
  simpa only [Finset.univ_unique, Finset.sum_singleton,
    Subsingleton.elim (default : Fin n → I) i] using (sum_e (P := P) (n := n))

variable [Unique I]

private theorem nilHeckeRelations :
    Relations (P := P) (fun _ : Fin n → I => (1 : NilHeckeAlgebra k n))
      NilHeckeAlgebra.x (fun r => -NilHeckeAlgebra.d r) where
  idempotents i j := by simp [Subsingleton.elim i j]
  sum_idempotents := by simp
  dot_idempotent _ _ := by simp
  crossing_idempotent _ _ := by simp
  dots r s := (NilHeckeAlgebra.commute_x r s).eq
  distant_dot r s h₀ h₁ := by
    simpa using (NilHeckeAlgebra.commute_d_x r s h₀ h₁).neg_left.eq
  distant_crossing h := by
    simpa using (NilHeckeAlgebra.commute_d (.inl h)).neg_left.neg_right.eq
  psi_mul_y r i := by
    simp only [ite_eq_left (Subsingleton.elim (i _) (i _)), mul_one]
    linear_combination (norm := noncomm_ring) NilHeckeAlgebra.x_mul_d (R := k) r
  y_mul_psi r i := by
    simp only [ite_eq_left (Subsingleton.elim (i _) (i _)), mul_one]
    linear_combination (norm := noncomm_ring) NilHeckeAlgebra.d_mul_x (R := k) r
  quadratic r i := by
    simp [Subsingleton.elim (i ⟨r, by omega⟩) (i ⟨r + 1, by omega⟩)]
  braid := by
    intro r s h i
    have hi (a : Fin n) : i a = default := Subsingleton.elim _ _
    simp [hi, NilHeckeAlgebra.d_braid (.inl h)]

/-- Send dots to nilHecke dots and crossings to negative nilHecke divided differences. -/
def toNilHecke : QuiverHeckeAlgebra P n →ₐ[k] NilHeckeAlgebra k n :=
  lift (fun _ => 1) NilHeckeAlgebra.x (fun r => -NilHeckeAlgebra.d r)
    (nilHeckeRelations P n)

@[simp]
theorem toNilHecke_y (r : Fin n) :
    toNilHecke P n (y r) = NilHeckeAlgebra.x r := lift_y _ r

@[simp]
theorem toNilHecke_psi (r : Fin (n - 1)) :
    toNilHecke P n (psi r) = -NilHeckeAlgebra.d r := lift_psi _ r

private theorem negativeCrossingRelations :
    NilHeckeAlgebra.Relations (y (P := P) (n := n)) (fun r => -psi r) where
  dots r s := commute_y r s
  square r := by
    simpa using psi_mul_self_mul_e (P := P) r (fun _ => default)
  distant h := (commute_psi (P := P) (.inl h)).neg_left.neg_right
  braid h := by
    have hb := psi_braid (P := P) h (fun _ => default)
    simp only [e_eq_one, mul_one, ite_true, Parameters.braidPolynomial_self,
      map_zero] at hb
    simpa using congrArg Neg.neg (sub_eq_zero.mp hb).symm
  commute_d_x r s h₀ h₁ := (commute_psi_y (P := P) r s h₀ h₁).neg_left
  x_mul_d r := by
    have h := psi_mul_y (P := P) r (fun _ => default)
    simp only [e_eq_one, mul_one, ite_true] at h
    linear_combination (norm := noncomm_ring) h
  d_mul_x r := by
    have h := y_mul_psi (P := P) r (fun _ => default)
    simp only [e_eq_one, mul_one, ite_true] at h
    linear_combination (norm := noncomm_ring) h

/-- Send nilHecke dots to dots and divided differences to negative KLR crossings. -/
def fromNilHecke : NilHeckeAlgebra k n →ₐ[k] QuiverHeckeAlgebra P n :=
  NilHeckeAlgebra.lift y (fun r => -psi r) (negativeCrossingRelations P n)

@[simp]
theorem fromNilHecke_x (r : Fin n) : fromNilHecke P n (NilHeckeAlgebra.x r) = y r :=
  NilHeckeAlgebra.lift_x _ r

@[simp]
theorem fromNilHecke_d (r : Fin (n - 1)) :
    fromNilHecke P n (NilHeckeAlgebra.d r) = -psi r := NilHeckeAlgebra.lift_d _ r

/-- The one-colour quiver Hecke algebra is the nilHecke algebra, with negative crossings. -/
def nilHeckeEquiv : QuiverHeckeAlgebra P n ≃ₐ[k] NilHeckeAlgebra k n :=
  AlgEquiv.ofAlgHom (toNilHecke P n) (fromNilHecke P n)
    (by apply NilHeckeAlgebra.hom_ext <;> intro i <;> simp)
    (by apply hom_ext <;> intro i <;> simp)

@[simp]
theorem nilHeckeEquiv_y (r : Fin n) :
    nilHeckeEquiv P n (y r) = NilHeckeAlgebra.x r := by
  simp only [nilHeckeEquiv, AlgEquiv.ofAlgHom_apply, toNilHecke_y]

@[simp]
theorem nilHeckeEquiv_psi (r : Fin (n - 1)) :
    nilHeckeEquiv P n (psi r) = -NilHeckeAlgebra.d r := by
  simp only [nilHeckeEquiv, AlgEquiv.ofAlgHom_apply, toNilHecke_psi]

@[simp]
theorem nilHeckeEquiv_symm_x (r : Fin n) :
    (nilHeckeEquiv P n).symm (NilHeckeAlgebra.x r) = y r := by
  simp only [nilHeckeEquiv, AlgEquiv.ofAlgHom_symm_apply, fromNilHecke_x]

@[simp]
theorem nilHeckeEquiv_symm_d (r : Fin (n - 1)) :
    (nilHeckeEquiv P n).symm (NilHeckeAlgebra.d r) = -psi r := by
  simp only [nilHeckeEquiv, AlgEquiv.ofAlgHom_symm_apply, fromNilHecke_d]

end TauCeti.KLR.QuiverHeckeAlgebra
