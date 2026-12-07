/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Bialternant
public import TauCeti.Combinatorics.Young.Rect.Partitions
public import Mathlib.Order.Hom.PowersetCard
import TauCeti.LinearAlgebra.Matrix.Compound
import TauCeti.LinearAlgebra.Matrix.Nonsingular.Basic
import TauCeti.RingTheory.MvPolynomial.Symmetric.Discriminant

/-!
# Schur polynomials evaluated on subsets of independent variables

Evaluate the Schur polynomials in an `a × b` rectangle on every `a`-element subset
of an alphabet of `a+b` independent variables. The resulting columns are linearly
independent over the full polynomial ring, over any commutative coefficient ring.

Multiplying each evaluation by its Vandermonde denominator gives a minor of the
full Vandermonde matrix, with columns indexed by the diagram's beta-numbers.
Higher Cramer's rule and regularity of the Vandermonde polynomial give independence
without a field or characteristic hypothesis. This supplies an integral test for
relations with symmetric-polynomial coefficients in Grassmannian presentations.

The Schur convention and bialternant formula are those of I. G. Macdonald,
*Symmetric Functions and Hall Polynomials*, Chapter I, §3. The argument uses
`Matrix.compound_mul_higherAdjugate` for the minors of a Vandermonde matrix.
-/

public section

noncomputable section

namespace TauCeti

open MvPolynomial Set.powersetCard

variable (R : Type*) [CommRing R] (a b : ℕ)

private theorem compound_vandermonde_entry (S : Set.powersetCard (Fin (a + b)) a)
    (μ : Set.Iic (YoungDiagram.rect a b)) :
    (Matrix.vandermonde (X : Fin (a + b) → MvPolynomial _ R)).compound a S
        (⟨YoungDiagram.rectBetaSet μ, YoungDiagram.card_rectBetaSet μ⟩ :
          Set.powersetCard (Fin (a + b)) a) =
      Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin a)) •
        (rename (ofFinEmbEquiv.symm S) (diagramSchurPoly a R μ) *
          rename (ofFinEmbEquiv.symm S)
            (alternant (Fin a) R (fun j : Fin a ↦ a - 1 - (j : ℕ)))) := by
  rw [Matrix.compound_apply]
  have hmat :
      (Matrix.vandermonde (X : Fin (a + b) → MvPolynomial _ R)).submatrix
        (ofFinEmbEquiv.symm S)
        (ofFinEmbEquiv.symm (⟨YoungDiagram.rectBetaSet μ, YoungDiagram.card_rectBetaSet μ⟩ :
          Set.powersetCard (Fin (a + b)) a)) =
      (Matrix.of fun i j : Fin a ↦
        (X (ofFinEmbEquiv.symm S i) : MvPolynomial _ R) ^ μ.val.betaNumber a j).submatrix
          id Fin.revPerm := by
    apply Matrix.ext
    intro i j
    simp only [Matrix.submatrix_apply, Matrix.vandermonde_apply,
      ofFinEmbEquiv_symm_apply, YoungDiagram.orderEmbOfFin_rectBetaSet, YoungDiagram.rectBeta_val,
      Matrix.of_apply, id_eq, Fin.revPerm_apply]
  rw [hmat, Matrix.det_permute']
  have hdet : (Matrix.of fun i j : Fin a ↦
      (X (ofFinEmbEquiv.symm S i) : MvPolynomial _ R) ^ μ.val.betaNumber a j).det =
      rename (ofFinEmbEquiv.symm S)
        (alternant (Fin a) R fun j ↦ μ.val.betaNumber a j) := by
    rw [alternant_def, AlgHom.map_det]
    congr 1
    ext i j
    simp
  rw [hdet, ← diagramSchurPoly_mul_alternant a μ.val
    (YoungDiagram.le_rect_iff.mp μ.property).1, map_mul]
  simp [Units.smul_def]

/-- Rectangular Schur polynomials evaluated on all subsets of an independent alphabet
are linearly independent even over the full polynomial ring in that alphabet.
The coefficient ring may have zero divisors or positive characteristic. -/
theorem linearIndependent_subset_diagramSchurPoly :
    LinearIndependent (MvPolynomial (Fin (a + b)) R)
      (fun μ : Set.Iic (YoungDiagram.rect a b) ↦
        fun S : Set.powersetCard (Fin (a + b)) a ↦
          rename (ofFinEmbEquiv.symm S) (diagramSchurPoly a R μ)) := by
  classical
  let V := Matrix.vandermonde (X : Fin (a + b) → MvPolynomial _ R)
  have hreg : IsLeftRegular V.det := by
    rw [Matrix.det_vandermonde]
    exact isRegular_vandermonde.left
  have hi : LinearIndependent (MvPolynomial (Fin (a + b)) R) (V.compound a).col :=
    Matrix.mulVec_injective_iff.mp
      (Matrix.mulVec_injective_of_mul_eq_smul_one hreg (V.compound_mul_higherAdjugate a))
  have hcols := hi.comp
    (fun μ : Set.Iic (YoungDiagram.rect a b) ↦
      (⟨YoungDiagram.rectBetaSet μ, YoungDiagram.card_rectBetaSet μ⟩ :
        Set.powersetCard (Fin (a + b)) a))
    (fun _ _ h ↦ YoungDiagram.rectBetaSet_injective (congrArg Subtype.val h))
  let D : (Set.powersetCard (Fin (a + b)) a → MvPolynomial (Fin (a + b)) R) →ₗ[
      MvPolynomial (Fin (a + b)) R] _ :=
    LinearMap.pi fun S ↦ (LinearMap.mulLeft _
      (rename (ofFinEmbEquiv.symm S)
        (alternant (Fin a) R (fun j : Fin a ↦ a - 1 - (j : ℕ))))).comp
        (LinearMap.proj S)
  apply LinearIndependent.of_comp D
  have heq : (fun μ ↦ (V.compound a).col
        (⟨YoungDiagram.rectBetaSet μ, YoungDiagram.card_rectBetaSet μ⟩ :
          Set.powersetCard (Fin (a + b)) a)) =
      fun μ : Set.Iic (YoungDiagram.rect a b) ↦
        Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin a)) •
        D (fun S ↦ rename (ofFinEmbEquiv.symm S) (diagramSchurPoly a R μ)) := by
    funext μ S
    simpa [V, Matrix.col, Matrix.transpose_apply, D, mul_comm] using
      compound_vandermonde_entry R a b S μ
  simp only [Function.comp_def] at hcols
  rw [heq] at hcols
  exact (LinearIndependent.group_smul_iff _
    (fun _ ↦ Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin a)))).mp hcols

end TauCeti
