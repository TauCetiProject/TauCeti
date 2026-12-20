/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.DiscreteSeries.MaximalCompact
import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Frame.Stabilizer

/-!
# Negative-line rotations in the compact stabilizer of a frame

Let `X` be a frame whose Gram matrix `Xᴴ diag(ε) X` for the form `diag ε` is not negative
semidefinite, and let `ε` have at least as many negative signs as the columns of `X` and of a test
matrix together. Then `X` can be moved by an element `u` of `U(ε)` so that, for every test matrix
`Y`, the maximal compact subgroup `K_ε` contains the rotations of a negative line killing `Y` that
fix `u X` (`Matrix.exists_forall_exists_maxCompact_rotation`).

This is `Matrix.exists_indefiniteUnitaryGroup_forall_exists_negativeLineRotation_mul_eq_self`,
stated for `U(p, q)`, transported to `U(ε)` for any signs `ε` along the sorting isomorphism
`TauCeti.Fock.indefiniteUnitaryGroupEquiv`.

## Main results

* `Matrix.exists_forall_exists_maxCompact_rotation`: the compact stabilizer of a moved frame
  contains the negative-line rotations that fix any given test matrix of the right size.

## Attribution

Adapted from the choice of the isometry in `New.Exchange.exists_isometry_fock_functional_eq_zero`
in `src/New/Determinant/Exchange/NegativeIndices.lean` of the community Riemann Hypothesis
repository (https://github.com/leanprover-community/riemann-hypothesis, commit `bc0e48a9c6`,
Apache 2.0; it descends from https://github.com/lsernau/grh-lean). The source chooses the isometry
by Witt's theorem and asks `ε` to have exactly as many negative signs as the columns of the frame
and the test matrix together; here an inequality suffices.
-/

public section

open Matrix LieAlgebra.Orthogonal
open TauCeti.Matrix.indefiniteUnitaryGroup
open scoped ComplexOrder

namespace TauCeti.Fock

variable {R : Type*} [Fintype R] [DecidableEq R] {ε : R → ℤˣ}

/-- Sorting the indices of `ε` turns a Gram matrix for `diag ε` into one for `diag(1, -1)`. -/
private theorem conjTranspose_submatrix_mul_signMatrix_mul_submatrix {b : Type*}
    (X : Matrix ({i // ε i = 1} ⊕ {i // ¬ε i = 1}) b ℂ) :
    (X.submatrix (Equiv.sumCompl fun i ↦ ε i = 1).symm id)ᴴ * signMatrix ε *
        X.submatrix (Equiv.sumCompl fun i ↦ ε i = 1).symm id =
      Xᴴ * indefiniteDiagonal {i // ε i = 1} {i // ¬ε i = 1} ℂ * X := by
  rw [signMatrix_eq_reindex_indefiniteDiagonal, reindex_apply, conjTranspose_submatrix,
    submatrix_mul_equiv, submatrix_mul_equiv, submatrix_id_id]

/-- Let `X` be a frame whose Gram matrix `Xᴴ diag(ε) X` is not negative semidefinite, and let the
negative signs of `ε` be at least as many as the columns of `X` and of a test matrix together.
Then there is `u ∈ U(ε)` such that for every test matrix `Y` some matrix `D`, supported on the
negative block, kills `Y`, and for every `η` on the unit circle the maximal compact subgroup
contains `1 + (η - 1) • D`, of determinant `η`, fixing `u X`. -/
theorem _root_.Matrix.exists_forall_exists_maxCompact_rotation {a b : Type*} [Fintype a]
    [Fintype b] (X : Matrix R b ℂ) (hX : ¬ (-(Xᴴ * signMatrix ε * X)).PosSemidef)
    (hcard : Fintype.card b + Fintype.card a ≤ Fintype.card {i // ε i = -1}) :
    ∃ u : unitaryGroup ε, ∀ Y : Matrix R a ℂ, ∃ D : Matrix R R ℂ,
      (∀ i j, ε i ≠ -1 ∨ ε j ≠ -1 → D i j = 0) ∧ D * Y = 0 ∧
      ∀ η : Circle, ∃ g : unitaryGroup ε, (g : GL R ℂ) ∈ maxCompact ε ∧
        ((g : GL R ℂ) : Matrix R R ℂ) = 1 + ((η : ℂ) - 1) • D ∧
        ((g : GL R ℂ) : Matrix R R ℂ).det = η ∧
        ((g : GL R ℂ) : Matrix R R ℂ) * (((u : GL R ℂ) : Matrix R R ℂ) * X) =
          ((u : GL R ℂ) : Matrix R R ℂ) * X := by
  -- Sort the indices into positive and negative ones, so that `diag ε` becomes `diag(1, -1)`,
  -- and transport the negative-line rotations of `U(p, q)` along the sorting `e`.
  set e : R ≃ {i // ε i = 1} ⊕ {i // ¬ε i = 1} := (Equiv.sumCompl fun i ↦ ε i = 1).symm
  have he_pos {i : R} (hi : ε i ≠ -1) :
      e i = Sum.inl ⟨i, (Int.units_eq_one_or _).resolve_right hi⟩ :=
    Equiv.sumCompl_symm_apply_of_pos _
  let X' : Matrix ({i // ε i = 1} ⊕ {i // ¬ε i = 1}) b ℂ := X.submatrix e.symm id
  have hX' : ¬ (-(X'ᴴ * indefiniteDiagonal {i // ε i = 1} {i // ¬ε i = 1} ℂ * X') :
      Matrix b b ℂ).PosSemidef := by
    rwa [← conjTranspose_submatrix_mul_signMatrix_mul_submatrix, show X'.submatrix e id = X by
      simp [X']]
  have hcard' : Fintype.card b + Fintype.card a ≤ Fintype.card {i // ¬ε i = 1} := by
    simpa [Int.units_ne_iff_eq_neg] using hcard
  obtain ⟨u', hu'⟩ :=
    exists_indefiniteUnitaryGroup_forall_exists_negativeLineRotation_mul_eq_self X' hX' hcard'
  refine ⟨indefiniteUnitaryGroupEquiv ε u', fun Y ↦ ?_⟩
  obtain ⟨r, hr, hrot⟩ := hu' (Y.submatrix e.symm id)
  let D' : Matrix ({i // ε i = 1} ⊕ {i // ¬ε i = 1}) ({i // ε i = 1} ⊕ {i // ¬ε i = 1}) ℂ :=
    fromBlocks 0 0 0 (vecMulVec (star r) r)
  have hval (z : unitary ℂ) :
      ((negativeLineRotation (p := {i // ε i = 1}) r hr z).val : Matrix _ _ ℂ) =
        1 + ((z : ℂ) - 1) • D' := by
    rw [val_negativeLineRotation, ← fromBlocks_one, fromBlocks_smul, fromBlocks_add]
    simp
  -- The rotation by `-1` fixes the test matrix, so `D'` kills it.
  have hD' : D' * Y.submatrix e.symm id = 0 := by
    have h := (hrot ⟨-1, by simp [Unitary.mem_iff]⟩).2.2.2
    rw [hval, Matrix.add_mul, Matrix.one_mul, add_eq_left, Matrix.smul_mul, smul_eq_zero] at h
    exact h.resolve_left (by norm_num)
  -- The transported matrices and their products are computed in the sorted coordinates.
  have hcoe (g : TauCeti.Matrix.indefiniteUnitaryGroup {i // ε i = 1} {i // ¬ε i = 1} ℂ) :
      ((indefiniteUnitaryGroupEquiv ε g : GL R ℂ) : Matrix R R ℂ) = g.val.val.submatrix e e := by
    rw [coe_indefiniteUnitaryGroupEquiv, Equiv.coe_reindexGL]
  have hsubX (M : Matrix ({i // ε i = 1} ⊕ {i // ¬ε i = 1}) ({i // ε i = 1} ⊕ {i // ¬ε i = 1}) ℂ) :
      M.submatrix e e * X = (M * X').submatrix e id := by
    conv_lhs => rw [show X = X'.submatrix e id by simp [X']]
    exact submatrix_mul_equiv _ _ _ _ _
  refine ⟨D'.submatrix e e, fun i j hij ↦ ?_, ?_, fun η ↦ ?_⟩
  · rcases hij with hi | hj
    · rw [submatrix_apply, he_pos hi]
      rcases e j with _ | _ <;> simp [D']
    · rw [submatrix_apply, he_pos hj]
      rcases e i with _ | _ <;> simp [D']
  · conv_lhs => rw [show Y = (Y.submatrix e.symm id).submatrix e id by simp]
    rw [submatrix_mul_equiv, hD']
    simp
  · let z : unitary ℂ := ⟨η, Circle.coe_mem_unitary η⟩
    obtain ⟨hu, hdet, hfix, -⟩ := hrot z
    refine ⟨indefiniteUnitaryGroupEquiv ε (negativeLineRotation r hr z),
      indefiniteUnitaryGroupEquiv_mem_maxCompact_iff.2 hu, ?_, ?_, ?_⟩
    · rw [hcoe, hval]
      simp [z, e, submatrix_add, submatrix_smul, submatrix_one_equiv]
    · rw [hcoe, det_submatrix_equiv_self, hdet]
    · simp only [hcoe, hsubX, submatrix_mul_equiv, hfix]

end TauCeti.Fock
