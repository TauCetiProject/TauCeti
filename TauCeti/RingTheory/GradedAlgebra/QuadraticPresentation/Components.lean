/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.TensorAlgebra.RelativeQuadratic.Embedding
public import TauCeti.LinearAlgebra.TensorAlgebra.RelativeQuadratic.Square
public import TauCeti.RingTheory.GradedAlgebra.Koszul.QuadraticCover

/-!
# Recovering the data of a relative quadratic presentation

Let an algebra equivalence from a relative quadratic algebra to a graded algebra
identify lengths zero and one with the corresponding homogeneous pieces. The base
algebra and the generator bimodule can then be read off from the grading. Changing
the balancing ring along the first identification transports the original relation
bimodule to the kernel of multiplication of the degree-one piece.

We work over a commutative ground ring and allow a noncommutative degree-zero algebra.
The comparison uses neither a splitting of the relations nor projectivity.

## References

* L. Positselski, *Relative nonhomogeneous Koszul duality*, arXiv:1911.07402,
  Remark 1.4 and the subsequent construction of the quadratic approximation.
-/

public noncomputable section

namespace TauCeti.RelativeQuadraticAlgebra

open MulOpposite InternalGrading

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

/-- The chosen base algebra identifies with degree zero under the presentation. -/
def presentationBaseEquiv : S ≃ₐ[k] G.piece 0 := by
  let f := (e.toAlgHom.comp (base R)).codRestrict (SetLike.GradeZero.subalgebra G.piece)
    (fun s ↦ (h₀ _).2 (base_mem_lengthPiece_zero R s))
  refine AlgEquiv.ofBijective f ⟨fun _ _ h ↦ base_injective R (e.injective
    (congrArg Subtype.val h)), ?_⟩
  intro a
  have ha := (h₀ (e.symm a)).mp (by rw [e.apply_symm_apply]; exact a.prop)
  rw [← range_base] at ha
  obtain ⟨s, hs⟩ := ha
  exact ⟨s, Subtype.ext ((congrArg e hs).trans (e.apply_symm_apply a))⟩

@[simp]
theorem coe_presentationBaseEquiv (s : S) :
    (presentationBaseEquiv e h₀ s : A) = e (base R s) := (rfl)

@[simp]
theorem base_presentationBaseEquiv_symm (a : G.piece 0) :
    base R ((presentationBaseEquiv e h₀).symm a) = e.symm a := by
  apply e.injective
  rw [← coe_presentationBaseEquiv e h₀, AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply]

omit [SetLike.GradedMonoid G.piece] in
/-- The presented generators identify with the degree-one piece. -/
def presentationGeneratorEquiv : V ≃ₗ[k] G.piece 1 := by
  let f := (e.toLinearMap.comp (ι R)).codRestrict (G.piece 1)
    (fun v ↦ (h₁ _).2 (ι_mem_lengthPiece_one R v))
  refine LinearEquiv.ofBijective f ⟨fun _ _ h ↦ ι_injective R (e.injective
    (congrArg Subtype.val h)), ?_⟩
  intro a
  have ha := (h₁ (e.symm a)).mp (by rw [e.apply_symm_apply]; exact a.prop)
  rw [← range_ι] at ha
  obtain ⟨v, hv⟩ := ha
  exact ⟨v, Subtype.ext ((congrArg e hv).trans (e.apply_symm_apply a))⟩

omit [SetLike.GradedMonoid G.piece] in
@[simp]
theorem coe_presentationGeneratorEquiv (v : V) :
    (presentationGeneratorEquiv e h₁ v : A) = e (ι R v) := (rfl)

omit [SetLike.GradedMonoid G.piece] in
@[simp]
theorem ι_presentationGeneratorEquiv_symm (a : G.piece 1) :
    ι R ((presentationGeneratorEquiv e h₁).symm a) = e.symm a := by
  apply e.injective
  rw [← coe_presentationGeneratorEquiv e h₁, LinearEquiv.apply_symm_apply,
    AlgEquiv.apply_symm_apply]

theorem presentationGeneratorEquiv_smul (s : S) (v : V) :
    presentationGeneratorEquiv e h₁ (s • v) =
      presentationBaseEquiv e h₀ s • presentationGeneratorEquiv e h₁ v := by
  apply Subtype.ext
  simp

theorem presentationGeneratorEquiv_op_smul (s : S) (v : V) :
    presentationGeneratorEquiv e h₁ (op s • v) =
      op (presentationBaseEquiv e h₀ s) • presentationGeneratorEquiv e h₁ v := by
  apply Subtype.ext
  simp

/-- Transport the balanced square of generators from the presented base to degree zero. -/
def presentationSquareEquiv : BalancedTensorProduct k S V V ≃ₗ[k] G.firstLetterStrand 1 :=
  BalancedTensorProduct.congrAlong (presentationBaseEquiv e h₀).toEquiv
    (presentationGeneratorEquiv e h₁) (presentationGeneratorEquiv e h₁)
    (presentationGeneratorEquiv_op_smul e h₀ h₁) (presentationGeneratorEquiv_smul e h₀ h₁)

@[simp]
theorem presentationSquareEquiv_tmul (x y : V) :
    presentationSquareEquiv e h₀ h₁ (BalancedTensorProduct.tmul k S x y) =
      BalancedTensorProduct.tmul k (G.piece 0) (presentationGeneratorEquiv e h₁ x)
        (presentationGeneratorEquiv e h₁ y) :=
  BalancedTensorProduct.congrAlong_tmul ..

@[simp]
theorem presentationSquareEquiv_symm_tmul (x y : G.piece 1) :
    (presentationSquareEquiv e h₀ h₁).symm (BalancedTensorProduct.tmul k (G.piece 0) x y) =
      BalancedTensorProduct.tmul k S ((presentationGeneratorEquiv e h₁).symm x)
        ((presentationGeneratorEquiv e h₁).symm y) :=
  BalancedTensorProduct.congrAlong_symm_tmul ..

/-- Multiplication of transported tensors agrees with evaluation in the presentation. -/
theorem firstLetterMul_presentationSquareEquiv (z : BalancedTensorProduct k S V V) :
    (G.firstLetterMul 1 (presentationSquareEquiv e h₀ h₁ z) : A) =
      e (eval₂ (base R) (ι R) (ι_smul R) (ι_op_smul R) z) := by
  induction z using BalancedTensorProduct.induction_on with
  | ht x y =>
    rw [presentationSquareEquiv_tmul, G.firstLetterMul_tmul (presentationGeneratorEquiv e h₁ x)
      (presentationGeneratorEquiv e h₁ y)]
    simp
  | ha x y hx hy => rw [map_add, map_add, Submodule.coe_add, hx, hy, map_add, map_add]

/-- Exactly the original relations become the defining relations of the canonical cover. -/
@[simp↓]
theorem presentationSquareEquiv_mem_degreeTwoRelations_iff (z : BalancedTensorProduct k S V V) :
    presentationSquareEquiv e h₀ h₁ z ∈ G.degreeTwoRelations ↔ z ∈ R := by
  rw [mem_degreeTwoRelations_iff, ← Submodule.coe_eq_zero,
    firstLetterMul_presentationSquareEquiv, map_eq_zero_iff e e.injective,
    ← LinearMap.mem_ker, ker_eval₂_base_ι]
  simp

end TauCeti.RelativeQuadraticAlgebra
