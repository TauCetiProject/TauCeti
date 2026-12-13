/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/

/- Adapted from an earlier unpublished formalization by The Tau Ceti contributors. -/

module

public import TauCeti.RingTheory.GradedAlgebra.Koszul.Quadraticity

/-!
# Word length in the canonical quadratic presentation

Start with the actual image of the base, then multiply by one generator on the left
at every step. The resulting length submodules map onto precisely the corresponding
homogeneous components. For a right Koszul algebra the canonical cover has an integer
algebra grading with these submodules in nonnegative degrees. Evaluation preserves
degrees and restricts to an equivalence on each homogeneous component.
-/

public noncomputable section

namespace TauCeti.InternalGrading

universe u v

variable {k : Type v} {A : Type u} [CommRing k] [Ring A] [Algebra k A]
    (G : InternalGrading k A ℤ)

attribute [local instance] pieceLeftModule pieceRightModule pieceLeftTower pieceRightTower
  pieceActionsComm

/-- Submodules spanned by words of each length in the canonical quadratic quotient. -/
def quadraticWordPiece [SetLike.GradedMonoid G.piece] : ℕ → Submodule k G.quadraticCover
  | 0 => LinearMap.range G.quadraticCoverBase.toLinearMap
  | n + 1 => Submodule.map₂ (LinearMap.mul k G.quadraticCover)
      (LinearMap.range G.quadraticCoverGenerator) (quadraticWordPiece n)

/-- The length-zero submodule is the image of the base in the quadratic cover. -/
@[simp] theorem quadraticWordPiece_zero [SetLike.GradedMonoid G.piece] :
    G.quadraticWordPiece 0 = LinearMap.range G.quadraticCoverBase.toLinearMap := by
  rw [quadraticWordPiece]

/-- Words of successor length are spanned by prepending one generator to shorter words. -/
@[simp] theorem quadraticWordPiece_succ [SetLike.GradedMonoid G.piece] (n : ℕ) :
    G.quadraticWordPiece (n + 1) = Submodule.map₂ (LinearMap.mul k G.quadraticCover)
      (LinearMap.range G.quadraticCoverGenerator) (G.quadraticWordPiece n) := by
  rw [quadraticWordPiece]

variable {G} [GradedAlgebra G.piece]

/-- The canonical evaluation takes the length-`n` submodule onto the given degree-`n` piece. -/
theorem IsRightKoszul.map_quadraticWordPiece (h : G.IsRightKoszul)
    (n : ℕ) :
    (G.quadraticWordPiece n).map G.quadraticCoverEval.toLinearMap = G.piece (n : ℤ) := by
  induction n with
  | zero =>
    have he : G.quadraticCoverEval.toLinearMap.comp G.quadraticCoverBase.toLinearMap =
        (G.piece 0).subtype := by
      ext s
      exact G.quadraticCoverEval_base s
    rw [quadraticWordPiece_zero, ← LinearMap.range_comp, he, Submodule.range_subtype, Nat.cast_zero]
  | succ n ih =>
    apply le_antisymm
    · rw [Submodule.map_le_iff_le_comap, quadraticWordPiece_succ]
      apply Submodule.map₂_le.2
      rintro _ ⟨v, rfl⟩ y hy
      have hey : G.quadraticCoverEval y ∈ G.piece (n : ℤ) := by
        rw [← ih, ← AlgHom.toLinearMap_apply]
        exact Submodule.mem_map_of_mem hy
      rw [Submodule.mem_comap, LinearMap.mul_apply', AlgHom.toLinearMap_apply, map_mul,
        quadraticCoverEval_generator]
      simpa only [Nat.cast_succ, add_comm (n : ℤ) 1] using SetLike.mul_mem_graded v.prop hey
    · intro a ha
      obtain ⟨z, hz⟩ := h.firstLetterMul_surjective n ⟨a, ha⟩
      suffices he : (G.firstLetterMul n z).val ∈
          (G.quadraticWordPiece (n + 1)).map G.quadraticCoverEval.toLinearMap by rwa [hz] at he
      clear hz
      induction z using BalancedTensorProduct.induction_on with
      | ht v b =>
        have hb : b.val ∈ (G.quadraticWordPiece n).map G.quadraticCoverEval.toLinearMap :=
          ih.symm ▸ b.prop
        obtain ⟨y, hy, hey⟩ := Submodule.mem_map.mp hb
        rw [quadraticWordPiece_succ, Submodule.mem_map]
        refine ⟨G.quadraticCoverGenerator v * y,
          Submodule.apply_mem_map₂ _ (LinearMap.mem_range_self _ v) hy, ?_⟩
        rw [AlgHom.toLinearMap_apply] at hey
        rw [AlgHom.toLinearMap_apply, map_mul, quadraticCoverEval_generator, G.firstLetterMul_tmul,
          hey]
      | ha x y hx hy =>
        simpa only [map_add, Submodule.coe_add] using Submodule.add_mem _ hx hy

/-- Evaluation restricts to a ground-linear equivalence between words of length `n` and
the given homogeneous component of internal degree `n`. -/
def IsRightKoszul.quadraticWordPieceEquiv (h : G.IsRightKoszul)
    (n : ℕ) : G.quadraticWordPiece n ≃ₗ[k] G.piece (n : ℤ) :=
  (h.quadraticCoverEquiv.toLinearEquiv.submoduleMap (G.quadraticWordPiece n)).trans
    (LinearEquiv.ofEq _ _ (by
      rw [AlgEquiv.toLinearEquiv_toLinearMap, h.quadraticCoverEquiv_toLinearMap,
        h.map_quadraticWordPiece]))

-- Ignore bundled type keys affected by numeric cast normalization so both rules match
-- degree-zero and degree-one applications across module boundaries.
/-- The equivalence on a word-length submodule applies the canonical evaluation. -/
@[simp] theorem IsRightKoszul.coe_quadraticWordPieceEquiv_apply (h : G.IsRightKoszul) (n : ℕ)
    (x : G.quadraticWordPiece n) :
    (DFunLike.coe (F := no_index _) (h.quadraticWordPieceEquiv n) x).val =
      G.quadraticCoverEval x.val := by
  rw [quadraticWordPieceEquiv, LinearEquiv.trans_apply, LinearEquiv.coe_ofEq_apply,
    LinearEquiv.submoduleMap_apply]
  exact h.quadraticCoverEquiv_apply _

/-- The inverse equivalence on a homogeneous component agrees with the inverse canonical
algebra equivalence. -/
@[simp] theorem IsRightKoszul.coe_quadraticWordPieceEquiv_symm_apply (h : G.IsRightKoszul)
    (n : ℕ) (a : G.piece (n : ℤ)) :
    (DFunLike.coe (α := no_index _)
      (LinearEquiv.symm (M₂ := no_index _) (h.quadraticWordPieceEquiv n)) a).val =
      h.quadraticCoverEquiv.symm a.val := by
  apply h.quadraticCoverEval_injective
  rw [h.quadraticCoverEval_quadraticCoverEquiv_symm,
    ← h.coe_quadraticWordPieceEquiv_apply n, LinearEquiv.apply_symm_apply]

/-- The internal grading on the canonical quadratic cover obtained from evaluation. -/
def IsRightKoszul.quadraticCoverGrading (h : G.IsRightKoszul) :
    InternalGrading k G.quadraticCover ℤ :=
  G.map h.quadraticCoverEquiv.symm.toLinearEquiv

/-- A class has degree `p` in the quadratic cover exactly when its evaluation has degree `p`. -/
@[simp] theorem IsRightKoszul.mem_quadraticCoverGrading_piece_iff (h : G.IsRightKoszul) (p : ℤ)
    (x : G.quadraticCover) :
    x ∈ h.quadraticCoverGrading.piece p ↔ G.quadraticCoverEval x ∈ G.piece p := by
  simpa only [quadraticCoverGrading, AlgEquiv.toLinearEquiv_symm, LinearEquiv.symm_symm,
    AlgEquiv.coe_toLinearEquiv, h.quadraticCoverEquiv_apply] using
    G.mem_map_piece_iff h.quadraticCoverEquiv.symm.toLinearEquiv p x

/-- The degree of a word in the quadratic cover agrees with its length. -/
theorem IsRightKoszul.quadraticCoverGrading_piece_natCast (h : G.IsRightKoszul) (n : ℕ) :
    h.quadraticCoverGrading.piece (n : ℤ) = G.quadraticWordPiece n := by
  ext x
  rw [h.mem_quadraticCoverGrading_piece_iff, ← h.map_quadraticWordPiece n]
  constructor
  · rintro ⟨y, hy, hxy⟩
    exact h.quadraticCoverEval_injective hxy ▸ hy
  · intro hx
    exact Submodule.mem_map_of_mem hx

/-- The recursive lift of a homogeneous element lies in the corresponding word-length piece. -/
theorem IsRightKoszul.quadraticWordLift_mem_quadraticWordPiece (h : G.IsRightKoszul) (n : ℕ)
    (a : G.piece (n : ℤ)) : h.quadraticWordLift n a ∈ G.quadraticWordPiece n := by
  rw [← h.quadraticCoverGrading_piece_natCast, h.mem_quadraticCoverGrading_piece_iff,
    h.quadraticCoverEval_quadraticWordLift]
  exact a.prop

/-- A canonical quadratic cover of a right Koszul algebra has no negative degrees. -/
theorem IsRightKoszul.quadraticCoverGrading_piece_eq_bot_of_neg (h : G.IsRightKoszul)
    {p : ℤ} (hp : p < 0) : h.quadraticCoverGrading.piece p = ⊥ := by
  rw [quadraticCoverGrading, InternalGrading.map_piece, h.piece_eq_bot_of_neg p hp,
    Submodule.map_bot]

/-- The canonical cover's word grading is compatible with the unit and multiplication. -/
instance IsRightKoszul.quadraticCoverGradedAlgebra (h : G.IsRightKoszul) :
    GradedAlgebra h.quadraticCoverGrading.piece := by
  letI : SetLike.GradedMonoid h.quadraticCoverGrading.piece :=
    { one_mem := by
        rw [h.mem_quadraticCoverGrading_piece_iff, map_one]
        exact SetLike.one_mem_graded G.piece
      mul_mem := by
        intro p q x y hx hy
        rw [h.mem_quadraticCoverGrading_piece_iff, map_mul]
        exact SetLike.mul_mem_graded ((h.mem_quadraticCoverGrading_piece_iff p x).1 hx)
          ((h.mem_quadraticCoverGrading_piece_iff q y).1 hy) }
  exact h.quadraticCoverGrading.isInternal.gradedAlgebra

/-- Evaluation from the canonical quadratic cover is homogeneous of degree zero. -/
theorem IsRightKoszul.isHomogeneous_quadraticCoverEval (h : G.IsRightKoszul) :
    LinearMap.IsHomogeneous G.quadraticCoverEval.toLinearMap h.quadraticCoverGrading.piece
      G.piece 0 := by
  simpa only [quadraticCoverGrading, AlgEquiv.toLinearEquiv_symm, LinearEquiv.symm_symm,
    h.quadraticCoverEquiv_toLinearMap] using
    G.isHomogeneous_map_symm h.quadraticCoverEquiv.symm.toLinearEquiv

/-- The inverse of canonical evaluation is also homogeneous of degree zero. -/
theorem IsRightKoszul.isHomogeneous_quadraticCoverEquiv_symm (h : G.IsRightKoszul) :
    LinearMap.IsHomogeneous h.quadraticCoverEquiv.symm.toLinearEquiv.toLinearMap G.piece
      h.quadraticCoverGrading.piece 0 :=
  G.isHomogeneous_map h.quadraticCoverEquiv.symm.toLinearEquiv

end TauCeti.InternalGrading
