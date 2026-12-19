/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.GradedAlgebra.QuadraticPresentation.Comparison
public import TauCeti.RingTheory.GradedAlgebra.Coarsen
import TauCeti.Algebra.GradedFunLike

/-!
# Recovery of a relative quadratic algebra

The tensor-length grading of a relative quadratic algebra extends by zero to the integers.
For a graded presentation the comparison with the quadratic cover is a graded isomorphism,
and evaluation recovers the algebra in its given grading. Applied to the identity presentation
this makes quadratic approximation idempotent, including on algebras with negative weights.

## References

* L. Positselski, *Relative nonhomogeneous Koszul duality*, arXiv:1911.07402,
  Remark 1.4 and the ensuing discussion of quadratic approximation.
-/

public noncomputable section

namespace TauCeti.RelativeQuadraticAlgebra

open InternalGrading

attribute [local instance] pieceLeftModule pieceRightModule pieceLeftTower pieceRightTower
  pieceActionsComm

variable {k S V : Type*} [CommRing k] [Ring S] [Algebra k S]
  [AddCommGroup V] [Module k V] [Module S V] [Module Sᵐᵒᵖ V]
  [IsScalarTower k S V] [IsScalarTower k Sᵐᵒᵖ V] [SMulCommClass S Sᵐᵒᵖ V]
  (R : Relations k S V)

/-- Tensor length viewed as an integer grading on a relative quadratic algebra. -/
abbrev integerLengthGrading : InternalGrading k (RelativeQuadraticAlgebra R) ℤ :=
  ofDecomposition (coarsenGrading (lengthPiece R) (Nat.castAddMonoidHom ℤ))

@[simp]
theorem integerLengthGrading_piece_natCast (n : ℕ) :
    (integerLengthGrading R).piece (n : ℤ) = lengthPiece R n := by
  rw [integerLengthGrading, ofDecomposition_piece]
  exact coarsenGrading_apply_of_injective _ (f := Nat.castAddMonoidHom ℤ) Int.ofNat_injective n

@[simp]
theorem integerLengthGrading_piece_zero :
    (integerLengthGrading R).piece 0 = lengthPiece R 0 :=
  integerLengthGrading_piece_natCast R 0

@[simp]
theorem integerLengthGrading_piece_one :
    (integerLengthGrading R).piece 1 = lengthPiece R 1 :=
  integerLengthGrading_piece_natCast R 1

@[simp]
theorem integerLengthGrading_piece_ofNat (n : ℕ) [n.AtLeastTwo] :
    (integerLengthGrading R).piece (ofNat(n) : ℤ) = lengthPiece R ofNat(n) := by
  rw [← Nat.cast_ofNat, integerLengthGrading_piece_natCast]

/-- An integer length outside the natural numbers has zero component. -/
theorem integerLengthGrading_piece_eq_bot_of_neg {p : ℤ} (hp : p < 0) :
    (integerLengthGrading R).piece p = ⊥ := by
  rw [integerLengthGrading, ofDecomposition_piece]
  apply eq_bot_iff.mpr
  refine coarsenGrading_le_iff.mpr fun n hn ↦ ?_
  exact (hp.not_ge (hn ▸ Int.natCast_nonneg n)).elim

variable {R} {A : Type*} [Ring A] [Algebra k A]
  {G : InternalGrading k A ℤ}
  (e : RelativeQuadraticAlgebra R ≃ₐ[k] A)
  (he : ∀ (n : ℕ) x, x ∈ lengthPiece R n → e x ∈ G.piece (n : ℤ))

include he in
/-- A homogeneous presentation reflects the grading, including in negative degrees. -/
theorem presentation_mem_piece_iff (p : ℤ) (x : RelativeQuadraticAlgebra R) :
    e x ∈ G.piece p ↔ x ∈ (integerLengthGrading R).piece p := by
  refine Graded.map_mem_iff_of_injective_of_map_mem _ _ e e.injective ?_
  intro i
  have h : (integerLengthGrading R).piece i ≤ (G.piece i).comap e.toLinearMap := by
    rw [integerLengthGrading, ofDecomposition_piece]
    exact coarsenGrading_le_iff.mpr fun n hn ↦ hn ▸ he n
  exact fun y hy ↦ h hy

include he in
/-- Each natural length is detected by the corresponding component of the presentation. -/
theorem presentation_mem_piece_natCast_iff (n : ℕ) (x : RelativeQuadraticAlgebra R) :
    e x ∈ G.piece (n : ℤ) ↔ x ∈ lengthPiece R n := by
  rw [presentation_mem_piece_iff e he, integerLengthGrading_piece_natCast]

variable [SetLike.GradedMonoid G.piece]

/-- Canonical evaluation as an equivalence for an algebra given by a graded
quadratic presentation. The inverse is the map induced by the chosen generators. -/
def presentationEvalEquiv : G.quadraticCover ≃ₐ[k] A :=
  (coverPresentationEquiv e (presentation_mem_piece_natCast_iff e he 0)
    (presentation_mem_piece_natCast_iff e he 1)).trans e

@[simp]
theorem presentationEvalEquiv_apply (x : G.quadraticCover) :
    presentationEvalEquiv e he x = G.quadraticCoverEval x := by
  simp [presentationEvalEquiv]

/-- Evaluation identifies the graded pieces in every integer degree. -/
theorem presentationEvalEquiv_mem_piece_iff (p : ℤ) (x : G.quadraticCover) :
    presentationEvalEquiv e he x ∈ G.piece p ↔
      x ∈ (integerLengthGrading G.degreeTwoRelations).piece p := by
  rw [presentationEvalEquiv, AlgEquiv.trans_apply, presentation_mem_piece_iff e he]
  rcases lt_or_ge p 0 with hp | hp
  · simp only [integerLengthGrading_piece_eq_bot_of_neg _ hp, Submodule.mem_bot,
      EmbeddingLike.map_eq_zero_iff]
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hp
    rw [integerLengthGrading_piece_natCast, integerLengthGrading_piece_natCast,
      coverPresentationEquiv_mem_lengthPiece_iff]

/-- In a presented algebra, lifting a base element amounts to changing the base to degree zero. -/
@[simp]
theorem presentationEvalEquiv_symm_base (s : S) :
    (presentationEvalEquiv e he).symm (e (base R s)) =
      G.quadraticCoverBase
        (presentationBaseEquiv e (presentation_mem_piece_natCast_iff e he 0) s) := by
  apply (presentationEvalEquiv e he).injective
  rw [AlgEquiv.apply_symm_apply, presentationEvalEquiv_apply, quadraticCoverEval_base,
    coe_presentationBaseEquiv]

/-- The inverse sends a presented generator to its class in the canonical cover. -/
@[simp]
theorem presentationEvalEquiv_symm_ι (v : V) :
    (presentationEvalEquiv e he).symm (e (ι R v)) =
      G.quadraticCoverGenerator
        (presentationGeneratorEquiv e (presentation_mem_piece_natCast_iff e he 1) v) := by
  apply (presentationEvalEquiv e he).injective
  rw [AlgEquiv.apply_symm_apply, presentationEvalEquiv_apply, quadraticCoverEval_generator,
    coe_presentationGeneratorEquiv]

variable (R)

/-- The quadratic approximation of a relative quadratic quotient is the quotient itself.
Taking the relations of any quadratic cover gives idempotence of quadratic approximation. -/
def quadraticCoverEquiv :
    (integerLengthGrading R).quadraticCover ≃ₐ[k] RelativeQuadraticAlgebra R :=
  presentationEvalEquiv (G := integerLengthGrading R) (R := R) AlgEquiv.refl fun n x hx ↦ by
    rw [integerLengthGrading_piece_natCast]
    exact hx

@[simp]
theorem quadraticCoverEquiv_apply (x : (integerLengthGrading R).quadraticCover) :
    quadraticCoverEquiv R x = (integerLengthGrading R).quadraticCoverEval x := by
  unfold quadraticCoverEquiv
  exact presentationEvalEquiv_apply ..

-- Keep the nested cover type out of the simp index. The base and generator maps distinguish
-- the two rules.
/-- The inverse sends a base element to the degree-zero copy of the base. -/
@[simp]
theorem quadraticCoverEquiv_symm_base (s : S) :
    DFunLike.coe (F := no_index _) (β := no_index _)
      (AlgEquiv.symm (A₁ := no_index _) (quadraticCoverEquiv R)) (base R s) =
      (integerLengthGrading R).quadraticCoverBase
        ⟨base R s, by
          have h := base_mem_lengthPiece_zero R s
          rw [← integerLengthGrading_piece_natCast] at h
          exact h⟩ := by
  apply (quadraticCoverEquiv R).symm_apply_eq.mpr
  refine ((quadraticCoverEquiv_apply R _).trans ?_).symm
  exact quadraticCoverEval_base ..

/-- The inverse sends a generator to its class in the canonical cover. -/
@[simp]
theorem quadraticCoverEquiv_symm_ι (v : V) :
    DFunLike.coe (F := no_index _) (β := no_index _)
      (AlgEquiv.symm (A₁ := no_index _) (quadraticCoverEquiv R)) (ι R v) =
      (integerLengthGrading R).quadraticCoverGenerator
        ⟨ι R v, by
          have h := ι_mem_lengthPiece_one R v
          rw [← integerLengthGrading_piece_natCast] at h
          exact h⟩ := by
  apply (quadraticCoverEquiv R).symm_apply_eq.mpr
  refine ((quadraticCoverEquiv_apply R _).trans ?_).symm
  exact quadraticCoverEval_generator ..

/-- The cover equivalence preserves and reflects tensor length. -/
theorem quadraticCoverEquiv_mem_lengthPiece_iff {n : ℕ}
    {x : (integerLengthGrading R).quadraticCover} :
    quadraticCoverEquiv R x ∈ lengthPiece R n ↔
      x ∈ lengthPiece (integerLengthGrading R).degreeTwoRelations n := by
  unfold quadraticCoverEquiv
  rw [← integerLengthGrading_piece_natCast R n, presentationEvalEquiv_mem_piece_iff,
    integerLengthGrading_piece_natCast]

end TauCeti.RelativeQuadraticAlgebra
