/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.GradedAlgebra.QuadraticPresentation.Components
import TauCeti.LinearAlgebra.TensorAlgebra.RelativeQuadratic.GradedMaps

/-!
# Comparing a chosen quadratic presentation with the canonical cover

The maps in degrees zero and one determine a map of quadratic algebras from the
chosen presentation to the cover. The inverse is canonical evaluation followed by
the inverse of the presentation. In particular evaluation is bijective. The comparison
between the two presentations preserves and reflects tensor length in every degree,
even though we only require agreement with the target grading in degrees zero and one.

## References

* L. Positselski, *Relative nonhomogeneous Koszul duality*, arXiv:1911.07402,
  Remark 1.4 and the ensuing discussion of quadratic approximation.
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

private def toCover : RelativeQuadraticAlgebra R →ₐ[k] G.quadraticCover := by
  let j := G.quadraticCoverBase.comp (presentationBaseEquiv e h₀).toAlgHom
  let f := G.quadraticCoverGenerator.comp (presentationGeneratorEquiv e h₁).toLinearMap
  have hl (s : S) (v : V) : f (s • v) = j s * f v := by
    simp [f, j, presentationGeneratorEquiv_smul e h₀ h₁, quadraticCoverGenerator,
      quadraticCoverBase]
  have hr (s : S) (v : V) : f (op s • v) = f v * j s := by
    simp [f, j, presentationGeneratorEquiv_op_smul e h₀ h₁, quadraticCoverGenerator,
      quadraticCoverBase]
  refine lift R j f hl hr fun z hz ↦ ?_
  let P := G.degreeTwoRelations
  have hm : eval₂ j f hl hr = (eval₂ (base P) (ι P) (ι_smul P) (ι_op_smul P)).comp
      (presentationSquareEquiv e h₀ h₁).toLinearMap :=
    BalancedTensorProduct.hom_ext fun x y ↦ by simp [f, P, quadraticCoverGenerator]
  rw [hm, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
  exact eval₂_base_ι_eq_zero P ((presentationSquareEquiv_mem_degreeTwoRelations_iff
    e h₀ h₁ z).2 hz)

@[simp]
private theorem toCover_base (s : S) :
    toCover e h₀ h₁ (base R s) =
      G.quadraticCoverBase (presentationBaseEquiv e h₀ s) := by
  unfold toCover
  exact lift_base ..

@[simp]
private theorem toCover_ι (v : V) :
    toCover e h₀ h₁ (ι R v) =
      G.quadraticCoverGenerator (presentationGeneratorEquiv e h₁ v) := by
  unfold toCover
  exact lift_ι ..

/-- Canonical evaluation, with values in the chosen presentation. -/
def coverPresentationEquiv : G.quadraticCover ≃ₐ[k] RelativeQuadraticAlgebra R := by
  refine AlgEquiv.ofAlgHom (e.symm.toAlgHom.comp G.quadraticCoverEval) (toCover e h₀ h₁)
    (hom_ext R ?_ ?_) (hom_ext G.degreeTwoRelations ?_ ?_)
  · intro s
    simp
  · intro v
    simp
  · intro s
    obtain ⟨t, rfl⟩ := (presentationBaseEquiv e h₀).surjective s
    -- State the goal with the cover inclusion so its evaluation lemma applies.
    change toCover e h₀ h₁ (e.symm (G.quadraticCoverEval
      (G.quadraticCoverBase (presentationBaseEquiv e h₀ t)))) = _
    simp only [quadraticCoverEval_base, coe_presentationBaseEquiv, AlgEquiv.symm_apply_apply,
      toCover_base]
    rfl
  · intro v
    obtain ⟨w, rfl⟩ := (presentationGeneratorEquiv e h₁).surjective v
    -- The cover generator is an abbreviation for the inclusion in this quotient.
    change toCover e h₀ h₁ (e.symm (G.quadraticCoverEval
      (G.quadraticCoverGenerator (presentationGeneratorEquiv e h₁ w)))) = _
    simp only [quadraticCoverEval_generator, coe_presentationGeneratorEquiv,
      AlgEquiv.symm_apply_apply, toCover_ι]
    rfl

@[simp]
theorem coverPresentationEquiv_apply (x : G.quadraticCover) :
    coverPresentationEquiv e h₀ h₁ x = e.symm (G.quadraticCoverEval x) := (rfl)

@[simp]
theorem coverPresentationEquiv_symm_base (s : S) :
    (coverPresentationEquiv e h₀ h₁).symm (base R s) =
      G.quadraticCoverBase (presentationBaseEquiv e h₀ s) :=
  toCover_base e h₀ h₁ s

@[simp]
theorem coverPresentationEquiv_symm_ι (v : V) :
    (coverPresentationEquiv e h₀ h₁).symm (ι R v) =
      G.quadraticCoverGenerator (presentationGeneratorEquiv e h₁ v) :=
  toCover_ι e h₀ h₁ v

/-- The comparison preserves and reflects the natural grading by word length. -/
theorem coverPresentationEquiv_mem_lengthPiece_iff {n : ℕ} {x : G.quadraticCover} :
    coverPresentationEquiv e h₀ h₁ x ∈ lengthPiece R n ↔
      x ∈ lengthPiece G.degreeTwoRelations n := by
  refine map_mem_iff_of_injective G.degreeTwoRelations (lengthPiece R)
    (coverPresentationEquiv e h₀ h₁) (coverPresentationEquiv e h₀ h₁).injective ?_ ?_
  · intro s
    rw [coverPresentationEquiv_apply, ← h₀, e.apply_symm_apply]
    exact (G.quadraticCoverEval_base s).symm ▸ s.prop
  · intro v
    rw [coverPresentationEquiv_apply, ← h₁, e.apply_symm_apply]
    exact (G.quadraticCoverEval_generator v).symm ▸ v.prop

include h₀ h₁ in
/-- A presentation matching the two lowest pieces suffices for bijectivity of evaluation. -/
theorem quadraticCoverEval_bijective_of_presentation :
    Function.Bijective G.quadraticCoverEval := by
  have he : G.quadraticCoverEval = ((coverPresentationEquiv e h₀ h₁).trans e).toAlgHom := by
    ext x
    simp
  rw [he]
  exact ((coverPresentationEquiv e h₀ h₁).trans e).bijective

end TauCeti.RelativeQuadraticAlgebra
