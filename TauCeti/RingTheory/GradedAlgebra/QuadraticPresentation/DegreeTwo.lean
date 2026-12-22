/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.GradedAlgebra.QuadraticPresentation.Components

/-!
# The relation space and the degree-two quotient of a presentation

Transport along the balanced square equivalence identifies the relation space with
the kernel of multiplication. In degree two the quotient by these relations identifies
with the homogeneous piece itself. The two identifications are compatible with the
inclusion of relations and with ordered multiplication on representatives.

The quotient uses the ground-linear restriction of the right relation module, as in
`RelativeQuadraticAlgebra.squareQuotientEquiv`.
-/

public noncomputable section

namespace TauCeti.RelativeQuadraticAlgebra

open InternalGrading

attribute [local instance] pieceLeftModule pieceRightModule pieceLeftTower pieceRightTower
  pieceActionsComm

variable {k S V A : Type*} [CommRing k] [Ring S] [Algebra k S]
  [AddCommGroup V] [Module k V] [Module S V] [Module Sᵐᵒᵖ V]
  [IsScalarTower k S V] [IsScalarTower k Sᵐᵒᵖ V] [SMulCommClass S Sᵐᵒᵖ V]
  [Ring A] [Algebra k A] {R : Relations k S V}
  {G : InternalGrading k A ℤ} [SetLike.GradedMonoid G.piece]
  (e : RelativeQuadraticAlgebra R ≃ₐ[k] A)
  (h₀ : ∀ x, e x ∈ G.piece 0 ↔ x ∈ lengthPiece R 0)
  (h₁ : ∀ x, e x ∈ G.piece 1 ↔ x ∈ lengthPiece R 1)

attribute [local instance 100] BalancedTensorProduct.leftModule BalancedTensorProduct.rightModule
  BalancedTensorProduct.leftIsScalarTower BalancedTensorProduct.rightIsScalarTower
  BalancedTensorProduct.outerSMulCommClass

local notation "T" => BalancedTensorProduct k S V V
local notation "L" => Submodule.restrictScalars k (rightRelations R)

/-- The transported relation submodule is the whole kernel of ordered multiplication. -/
theorem map_presentationSquareEquiv_rightRelations :
    (L).map (presentationSquareEquiv e h₀ h₁).toLinearMap =
      LinearMap.ker (G.firstLetterMul 1) := by
  ext z
  obtain ⟨x, rfl⟩ := (presentationSquareEquiv e h₀ h₁).surjective z
  rw [Submodule.mem_map_equiv, LinearEquiv.symm_apply_apply, LinearMap.mem_ker,
    ← G.mem_degreeTwoRelations_iff, presentationSquareEquiv_mem_degreeTwoRelations_iff]
  simp

/-- The relation space recovered as a kernel, with the ground-linear structure. -/
def presentationRelationsEquiv : L ≃ₗ[k] LinearMap.ker (G.firstLetterMul 1) :=
  (presentationSquareEquiv e h₀ h₁).ofSubmodules _ _
    (map_presentationSquareEquiv_rightRelations e h₀ h₁)

@[simp]
theorem coe_presentationRelationsEquiv (z : L) :
    (presentationRelationsEquiv e h₀ h₁ z : G.firstLetterStrand 1) =
      presentationSquareEquiv e h₀ h₁ z := by
  simp [presentationRelationsEquiv]

@[simp]
theorem coe_presentationRelationsEquiv_symm (z : LinearMap.ker (G.firstLetterMul 1)) :
    ((presentationRelationsEquiv e h₀ h₁).symm z : T) =
      (presentationSquareEquiv e h₀ h₁).symm z := by
  simp [presentationRelationsEquiv]

section Quotient

variable (h₂ : ∀ x, e x ∈ G.piece 2 ↔ x ∈ lengthPiece R 2)

omit [SetLike.GradedMonoid G.piece] in
/-- The balanced square modulo the presented relations computes degree two. -/
def presentationDegreeTwoEquiv : (T ⧸ L) ≃ₗ[k] G.piece 2 :=
  (squareQuotientEquiv R).trans (e.toLinearEquiv.ofSubmodules _ _ (by
    ext a
    rw [Submodule.mem_map_equiv, ← h₂]
    simp))

omit [SetLike.GradedMonoid G.piece] in
@[simp]
theorem presentationDegreeTwoEquiv_mk (z : T) :
    (presentationDegreeTwoEquiv e h₂ (Submodule.Quotient.mk z) : A) =
      e (eval₂ (base R) (ι R) (ι_smul R) (ι_op_smul R) z) := by
  simp [presentationDegreeTwoEquiv]

omit [SetLike.GradedMonoid G.piece] in
/-- An ordered product of generators lifts to the tensor in the same order. -/
@[simp]
theorem presentationDegreeTwoEquiv_symm_mul (x y : V)
    (h : e (ι R x) * e (ι R y) ∈ G.piece 2) :
    (presentationDegreeTwoEquiv e h₂).symm ⟨e (ι R x) * e (ι R y), h⟩ =
      Submodule.Quotient.mk (BalancedTensorProduct.tmul k S x y) := by
  apply (presentationDegreeTwoEquiv e h₂).symm_apply_eq.mpr
  apply Subtype.ext
  simp

/-- On representatives, the quotient comparison is multiplication after transport. -/
theorem presentationDegreeTwoEquiv_mk_eq_firstLetterMul (z : T) :
    (presentationDegreeTwoEquiv e h₂ (Submodule.Quotient.mk z) : A) =
      G.firstLetterMul 1 (presentationSquareEquiv e h₀ h₁ z) := by
  rw [presentationDegreeTwoEquiv_mk, firstLetterMul_presentationSquareEquiv]

end Quotient

end TauCeti.RelativeQuadraticAlgebra
