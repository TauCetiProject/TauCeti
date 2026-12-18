/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.GradedAlgebra.AlgHom
public import TauCeti.LinearAlgebra.TensorAlgebra.RelativeQuadratic.Grading
public import TauCeti.RingTheory.GradedAlgebra.Coarsen
public import TauCeti.RingTheory.GradedAlgebra.Koszul.QuadraticCover

/-!
# The graded quadratic approximation

The tensor-length grading of the quadratic cover extends by zero to an integer grading.
A map out of the cover is graded as soon as it sends the base and generators to degrees
zero and one respectively. In particular evaluation is graded even when the algebra has
negative pieces or is not generated in degrees zero and one.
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
def quadraticCoverLengthGrading : InternalGrading k G.quadraticCover ℤ where
  piece := coarsenGrading (lengthPiece G.degreeTwoRelations) (Nat.castAddMonoidHom ℤ)
  isInternal := DirectSum.Decomposition.isInternal _

/-- Tensor length is additive under multiplication and the unit has length zero. -/
@[no_expose] instance quadraticCoverLengthGradedAlgebra :
    GradedAlgebra G.quadraticCoverLengthGrading.piece :=
  inferInstanceAs (GradedAlgebra
    (coarsenGrading (lengthPiece G.degreeTwoRelations) (Nat.castAddMonoidHom ℤ)))

/-- The degree of each word in the cover is its length. -/
theorem quadraticCoverLengthGrading_piece_natCast (n : ℕ) :
    G.quadraticCoverLengthGrading.piece (n : ℤ) = lengthPiece G.degreeTwoRelations n :=
  coarsenGrading_apply_of_injective _ (f := Nat.castAddMonoidHom ℤ) Int.ofNat_injective n

/-- The quadratic cover has no negative degrees, regardless of the support of the input. -/
theorem quadraticCoverLengthGrading_piece_eq_bot_of_neg {p : ℤ} (hp : p < 0) :
    G.quadraticCoverLengthGrading.piece p = ⊥ := by
  apply eq_bot_iff.mpr
  refine coarsenGrading_le_iff.mpr fun n hn ↦ ?_
  exact (hp.not_ge (hn ▸ Int.natCast_nonneg n)).elim

/-- The base of the cover has degree zero. -/
theorem quadraticCoverBase_mem (s : G.piece 0) :
    G.quadraticCoverBase s ∈ G.quadraticCoverLengthGrading.piece 0 :=
  mem_coarsenGrading_of_mem (Nat.castAddMonoidHom ℤ)
    (base_mem_lengthPiece_zero G.degreeTwoRelations s)

/-- The generators of the cover have degree one. -/
theorem quadraticCoverGenerator_mem (v : G.piece 1) :
    G.quadraticCoverGenerator v ∈ G.quadraticCoverLengthGrading.piece 1 :=
  mem_coarsenGrading_of_mem (Nat.castAddMonoidHom ℤ)
    (ι_mem_lengthPiece_one G.degreeTwoRelations v)

/-- To check that a map from the quadratic cover is graded, it suffices to check its
values on the base and on degree-one generators. -/
theorem map_mem_quadraticCoverLengthGrading {B : Type*} [Semiring B] [Algebra k B]
    (H : InternalGrading k B ℤ) [SetLike.GradedMul H.piece] (f : G.quadraticCover →ₐ[k] B)
    (hb : ∀ s, f (G.quadraticCoverBase s) ∈ H.piece 0)
    (hg : ∀ v, f (G.quadraticCoverGenerator v) ∈ H.piece 1)
    {p : ℤ} {x : G.quadraticCover} (hx : x ∈ G.quadraticCoverLengthGrading.piece p) :
    f x ∈ H.piece p := by
  by_cases hp : p < 0
  · rw [G.quadraticCoverLengthGrading_piece_eq_bot_of_neg hp, Submodule.mem_bot] at hx
    rw [hx, map_zero]
    exact zero_mem _
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le (le_of_not_gt hp)
  rw [G.quadraticCoverLengthGrading_piece_natCast, mem_lengthPiece] at hx
  clear hp
  induction hx with
  | base s => exact hb s
  | gen v => exact hg v
  | zero n => rw [map_zero]; exact zero_mem _
  | add _ _ ihx ihy => rw [map_add]; exact add_mem ihx ihy
  | smul c _ ih => rw [map_smul]; exact Submodule.smul_mem _ c ih
  | mul _ _ ihx ihy => rw [map_mul, Nat.cast_add]; exact SetLike.mul_mem_graded ihx ihy

/-- Canonical evaluation preserves the internal degree. -/
theorem quadraticCoverEval_mem {p : ℤ} {x : G.quadraticCover}
    (hx : x ∈ G.quadraticCoverLengthGrading.piece p) :
    G.quadraticCoverEval x ∈ G.piece p :=
  G.map_mem_quadraticCoverLengthGrading G G.quadraticCoverEval
    (fun s ↦ by rw [G.quadraticCoverEval_base]; exact s.prop)
    (fun v ↦ by rw [G.quadraticCoverEval_generator]; exact v.prop) hx

/-- A word of length `n` evaluates in degree `n`. -/
theorem quadraticCoverEval_mem_lengthPiece {n : ℕ} {x : G.quadraticCover}
    (hx : x ∈ lengthPiece G.degreeTwoRelations n) : G.quadraticCoverEval x ∈ G.piece (n : ℤ) :=
  G.quadraticCoverEval_mem (by rw [G.quadraticCoverLengthGrading_piece_natCast]; exact hx)

end Length

/-- Canonical evaluation as a graded algebra homomorphism. -/
def gradedQuadraticCoverEval [GradedAlgebra G.piece] :
    G.quadraticCoverLengthGrading.piece →ₐᵍ[k] G.piece :=
  ⟨G.quadraticCoverEval, fun hx ↦ G.quadraticCoverEval_mem hx⟩

/-- The underlying function of graded evaluation is the original evaluation. -/
@[simp] theorem gradedQuadraticCoverEval_apply [GradedAlgebra G.piece] (x : G.quadraticCover) :
    G.gradedQuadraticCoverEval x = G.quadraticCoverEval x := (rfl)

end TauCeti.InternalGrading
