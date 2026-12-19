/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.TensorAlgebra.RelativeQuadratic.GradedMaps
public import TauCeti.RingTheory.GradedAlgebra.Coarsen
public import TauCeti.RingTheory.GradedAlgebra.QuadraticCover.Basic

/-!
# The graded quadratic approximation

The tensor-length grading of the quadratic cover extends by zero to an integer grading.
An algebra homomorphism to a multiplicatively graded target preserves degrees if it sends
the base to degree zero and the generators to degree one. In particular evaluation is graded
even when the algebra has negative pieces or is not generated in degrees zero and one.

## References

* L. Positselski, *Relative nonhomogeneous Koszul duality*, arXiv:1911.07402v10,
  p. 13, Remark 1.4 and the ensuing construction of `qA`.
  Here the quadratic approximation extends to integer gradings and, in
  `QuadraticCover/Map`, to graded maps with arbitrary degree-zero components.
-/

public noncomputable section

namespace TauCeti.InternalGrading

open RelativeQuadraticAlgebra

attribute [local instance] pieceLeftModule pieceRightModule pieceLeftTower pieceRightTower
  pieceActionsComm

variable {k A : Type*} [CommRing k] [Ring A] [Algebra k A]
    (G : InternalGrading k A ℤ)

section Length

variable [SetLike.GradedMonoid G.piece]

/-- The grading of the quadratic cover by tensor length, extended by zero to negative degrees. -/
def quadraticCoverLengthGrading : InternalGrading k G.quadraticCover ℤ :=
  (ofDecomposition (lengthPiece G.degreeTwoRelations)).coarsen (Nat.castAddMonoidHom ℤ)

private theorem quadraticCoverLengthGrading_piece :
    G.quadraticCoverLengthGrading.piece =
      coarsenGrading (lengthPiece G.degreeTwoRelations) (Nat.castAddMonoidHom ℤ) := by
  rw [quadraticCoverLengthGrading, coarsen_piece, ofDecomposition_piece]

/-- Tensor length is additive under multiplication and the unit has length zero. -/
@[no_expose] instance quadraticCoverLengthGradedAlgebra :
    GradedAlgebra G.quadraticCoverLengthGrading.piece := by
  rw [G.quadraticCoverLengthGrading_piece]
  infer_instance

/-- The degree of each word in the cover is its length. -/
@[simp] theorem quadraticCoverLengthGrading_piece_natCast (n : ℕ) :
    G.quadraticCoverLengthGrading.piece (n : ℤ) = lengthPiece G.degreeTwoRelations n := by
  rw [G.quadraticCoverLengthGrading_piece]
  exact coarsenGrading_apply_of_injective _ (f := Nat.castAddMonoidHom ℤ) Int.ofNat_injective n

/-- The quadratic cover has no negative degrees, regardless of the support of the input. -/
theorem quadraticCoverLengthGrading_piece_eq_bot_of_neg {p : ℤ} (hp : p < 0) :
    G.quadraticCoverLengthGrading.piece p = ⊥ := by
  rw [G.quadraticCoverLengthGrading_piece]
  apply eq_bot_iff.mpr
  refine coarsenGrading_le_iff.mpr fun n hn ↦ ?_
  exact (hp.not_ge (hn ▸ Int.natCast_nonneg n)).elim

/-- The base of the cover has degree zero. -/
theorem quadraticCoverBase_mem (s : G.piece 0) :
    G.quadraticCoverBase s ∈ G.quadraticCoverLengthGrading.piece 0 := by
  rw [G.quadraticCoverLengthGrading_piece]
  exact mem_coarsenGrading_of_mem (Nat.castAddMonoidHom ℤ)
    (base_mem_lengthPiece_zero G.degreeTwoRelations s)

/-- The generators of the cover have degree one. -/
theorem quadraticCoverGenerator_mem (v : G.piece 1) :
    G.quadraticCoverGenerator v ∈ G.quadraticCoverLengthGrading.piece 1 := by
  rw [G.quadraticCoverLengthGrading_piece]
  exact mem_coarsenGrading_of_mem (Nat.castAddMonoidHom ℤ)
    (ι_mem_lengthPiece_one G.degreeTwoRelations v)

/-- An algebra homomorphism out of the cover preserves degrees if it sends the base
into degree zero and the generators into degree one in a multiplicatively graded family. -/
theorem map_mem_of_mem_quadraticCoverLengthGrading {B : Type*} [Semiring B] [Algebra k B]
    (ℬ : ℤ → Submodule k B) [SetLike.GradedMul ℬ] (f : G.quadraticCover →ₐ[k] B)
    (hb : ∀ s, f (G.quadraticCoverBase s) ∈ ℬ 0)
    (hg : ∀ v, f (G.quadraticCoverGenerator v) ∈ ℬ 1)
    {p : ℤ} {x : G.quadraticCover} (hx : x ∈ G.quadraticCoverLengthGrading.piece p) :
    f x ∈ ℬ p := by
  have : SetLike.GradedMul (fun i : ℕ ↦ ℬ (i : ℤ)) := by
    constructor
    intro i j a b ha hb
    rw [Nat.cast_add]
    exact SetLike.mul_mem_graded ha hb
  have h : G.quadraticCoverLengthGrading.piece p ≤ (ℬ p).comap f.toLinearMap := by
    rw [G.quadraticCoverLengthGrading_piece]
    refine coarsenGrading_le_iff.mpr fun n hn y hy ↦ ?_
    subst p
    exact map_mem_of_mem_lengthPiece G.degreeTwoRelations (fun i : ℕ ↦ ℬ (i : ℤ)) f hb hg hy
  exact h hx

/-- Canonical evaluation preserves the internal degree. -/
theorem quadraticCoverEval_mem {p : ℤ} {x : G.quadraticCover}
    (hx : x ∈ G.quadraticCoverLengthGrading.piece p) :
    G.quadraticCoverEval x ∈ G.piece p :=
  G.map_mem_of_mem_quadraticCoverLengthGrading G.piece G.quadraticCoverEval
    (fun s ↦ by rw [G.quadraticCoverEval_base]; exact s.prop)
    (fun v ↦ by rw [G.quadraticCoverEval_generator]; exact v.prop) hx

/-- A word of length `n` evaluates in degree `n`. -/
theorem quadraticCoverEval_mem_of_mem_lengthPiece {n : ℕ} {x : G.quadraticCover}
    (hx : x ∈ lengthPiece G.degreeTwoRelations n) : G.quadraticCoverEval x ∈ G.piece (n : ℤ) :=
  G.quadraticCoverEval_mem (by rw [G.quadraticCoverLengthGrading_piece_natCast]; exact hx)

/-- Evaluation is homogeneous of degree zero as a linear map. -/
theorem isHomogeneous_quadraticCoverEval :
    LinearMap.IsHomogeneous G.quadraticCoverEval.toLinearMap
      G.quadraticCoverLengthGrading.piece G.piece 0 := by
  rw [LinearMap.isHomogeneous_def]
  intro p x hx
  rw [add_zero]
  exact G.quadraticCoverEval_mem hx

/-- Injective evaluation reflects the degree of a homogeneous element. -/
theorem mem_quadraticCoverLengthGrading_piece_iff (hi : Function.Injective G.quadraticCoverEval)
    (p : ℤ) (x : G.quadraticCover) :
    x ∈ G.quadraticCoverLengthGrading.piece p ↔ G.quadraticCoverEval x ∈ G.piece p :=
  (Graded.map_mem_iff_of_injective_of_map_mem G.quadraticCoverLengthGrading.piece
    G.piece G.quadraticCoverEval hi (fun _ _ hx ↦ G.quadraticCoverEval_mem hx)).symm

/-- Surjective evaluation maps each length piece onto the corresponding homogeneous piece. -/
theorem map_quadraticCoverEval_lengthPiece (hs : Function.Surjective G.quadraticCoverEval)
    (n : ℕ) :
    (lengthPiece G.degreeTwoRelations n).map G.quadraticCoverEval.toLinearMap =
      G.piece (n : ℤ) := by
  have hr : LinearMap.range G.quadraticCoverEval.toLinearMap = ⊤ :=
    LinearMap.range_eq_top.mpr hs
  rw [← G.quadraticCoverLengthGrading_piece_natCast,
    G.isHomogeneous_quadraticCoverEval.map_piece_eq_inf_range, add_zero, hr, inf_top_eq]

private theorem isHomogeneous_ofBijective_quadraticCoverEval
    (h : Function.Bijective G.quadraticCoverEval) :
    LinearMap.IsHomogeneous (AlgEquiv.ofBijective G.quadraticCoverEval h).toLinearEquiv.toLinearMap
      G.quadraticCoverLengthGrading.piece G.piece 0 := by
  rw [AlgEquiv.toLinearEquiv_toLinearMap, AlgEquiv.toLinearMap_ofBijective]
  exact G.isHomogeneous_quadraticCoverEval

/-- If evaluation is bijective it identifies every length piece with its homogeneous piece. -/
def quadraticCoverLengthEquiv (h : Function.Bijective G.quadraticCoverEval) (n : ℕ) :
    lengthPiece G.degreeTwoRelations n ≃ₗ[k] G.piece (n : ℤ) :=
  (LinearEquiv.ofEq _ _ (G.quadraticCoverLengthGrading_piece_natCast n).symm).trans
    ((G.isHomogeneous_ofBijective_quadraticCoverEval h).pieceEquiv n)

variable (h : Function.Bijective G.quadraticCoverEval)

-- Exclude the bundled type keys from simp indexing so the rules still match
-- when the natural casts of zero and one have already been simplified.
/-- On each length piece the equivalence applies evaluation. -/
@[simp] theorem coe_quadraticCoverLengthEquiv_apply (n : ℕ)
    (x : lengthPiece G.degreeTwoRelations n) :
    (DFunLike.coe (F := no_index _) (G.quadraticCoverLengthEquiv h n) x).val =
      G.quadraticCoverEval x.val := by
  rw [quadraticCoverLengthEquiv, LinearEquiv.trans_apply,
    LinearMap.IsHomogeneous.coe_pieceEquiv_apply, LinearEquiv.coe_ofEq_apply,
    AlgEquiv.coe_toLinearEquiv, AlgEquiv.ofBijective_apply]

/-- The inverse on each piece is the restriction of the inverse algebra equivalence. -/
@[simp] theorem coe_quadraticCoverLengthEquiv_symm_apply (n : ℕ) (a : G.piece (n : ℤ)) :
    (DFunLike.coe (α := no_index _)
      (LinearEquiv.symm (M₂ := no_index _) (G.quadraticCoverLengthEquiv h n)) a).val =
      (AlgEquiv.ofBijective G.quadraticCoverEval h).symm a.val := by
  rw [quadraticCoverLengthEquiv, LinearEquiv.symm_trans_apply, LinearEquiv.ofEq_symm,
    LinearEquiv.coe_ofEq_apply, LinearMap.IsHomogeneous.coe_pieceEquiv_symm_apply,
    AlgEquiv.coe_symm_toLinearEquiv]

end Length

/-- Canonical evaluation as a graded algebra homomorphism. -/
def gradedQuadraticCoverEval [GradedAlgebra G.piece] :
    G.quadraticCoverLengthGrading.piece →ₐᵍ[k] G.piece :=
  ⟨G.quadraticCoverEval, fun hx ↦ G.quadraticCoverEval_mem hx⟩

/-- The underlying function of graded evaluation is the original evaluation. -/
@[simp] theorem gradedQuadraticCoverEval_apply [GradedAlgebra G.piece] (x : G.quadraticCover) :
    G.gradedQuadraticCoverEval x = G.quadraticCoverEval x := (rfl)

/-- Forgetting the grading recovers the original algebra homomorphism. -/
@[simp] theorem gradedQuadraticCoverEval_toAlgHom [GradedAlgebra G.piece] :
    G.gradedQuadraticCoverEval.toAlgHom = G.quadraticCoverEval := (rfl)

variable [GradedAlgebra G.piece]

/-- The graded inverse of evaluation for a quadratic algebra. -/
def gradedQuadraticCoverEvalInv (h : Function.Bijective G.quadraticCoverEval) :
    G.piece →ₐᵍ[k] G.quadraticCoverLengthGrading.piece :=
  ⟨(AlgEquiv.ofBijective G.quadraticCoverEval h).symm.toAlgHom, fun {p x} hx ↦ by
    apply (G.mem_quadraticCoverLengthGrading_piece_iff h.1 p _).mpr
    exact (AlgEquiv.ofBijective_apply_symm_apply G.quadraticCoverEval h x).symm ▸ hx⟩

variable (h : Function.Bijective G.quadraticCoverEval)

/-- Evaluation cancels its graded inverse. -/
@[simp] theorem quadraticCoverEval_gradedQuadraticCoverEvalInv (a : A) :
    G.quadraticCoverEval (G.gradedQuadraticCoverEvalInv h a) = a :=
  AlgEquiv.ofBijective_apply_symm_apply G.quadraticCoverEval h a

/-- The graded inverse cancels evaluation. -/
@[simp] theorem gradedQuadraticCoverEvalInv_quadraticCoverEval (x : G.quadraticCover) :
    G.gradedQuadraticCoverEvalInv h (G.quadraticCoverEval x) = x :=
  AlgEquiv.ofBijective_symm_apply_apply G.quadraticCoverEval h x

/-- The graded inverse sends a degree-zero element to the base of the cover. -/
@[simp] theorem gradedQuadraticCoverEvalInv_base (s : G.piece 0) :
    G.gradedQuadraticCoverEvalInv h s.val = G.quadraticCoverBase s := by
  rw [← G.quadraticCoverEval_base s, G.gradedQuadraticCoverEvalInv_quadraticCoverEval]

/-- The graded inverse sends a degree-one element to the corresponding generator. -/
@[simp] theorem gradedQuadraticCoverEvalInv_generator (v : G.piece 1) :
    G.gradedQuadraticCoverEvalInv h v.val = G.quadraticCoverGenerator v := by
  rw [← G.quadraticCoverEval_generator v, G.gradedQuadraticCoverEvalInv_quadraticCoverEval]

/-- Evaluation composed with its graded inverse is the graded identity on the algebra. -/
@[simp] theorem gradedQuadraticCoverEval_comp_gradedQuadraticCoverEvalInv :
    G.gradedQuadraticCoverEval.comp (G.gradedQuadraticCoverEvalInv h) =
      GradedAlgHom.id k G.piece := by
  apply GradedAlgHom.ext
  intro a
  rw [GradedAlgHom.comp_apply, gradedQuadraticCoverEval_apply,
    quadraticCoverEval_gradedQuadraticCoverEvalInv, GradedAlgHom.coe_id, id_eq]

/-- The graded inverse composed with evaluation is the graded identity on the cover. -/
@[simp] theorem gradedQuadraticCoverEvalInv_comp_gradedQuadraticCoverEval :
    (G.gradedQuadraticCoverEvalInv h).comp G.gradedQuadraticCoverEval =
      GradedAlgHom.id k G.quadraticCoverLengthGrading.piece := by
  apply GradedAlgHom.ext
  intro x
  rw [GradedAlgHom.comp_apply, gradedQuadraticCoverEval_apply,
    gradedQuadraticCoverEvalInv_quadraticCoverEval, GradedAlgHom.coe_id, id_eq]

end TauCeti.InternalGrading
