/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Quiver.EulerForm
import Mathlib.Algebra.Order.Star.Real
import TauCeti.Data.Matrix.DotProduct
import TauCeti.LinearAlgebra.Matrix.ZMatrix
import TauCeti.LinearAlgebra.Matrix.PosDef.Basic

/-!
# A positive weight criterion for the Tits form

A nonnegative vector pairing strictly positively with all vertex simples certifies
positive definiteness. The matrix of the polarized form has nonpositive off-diagonal
entries, so the alternative in `Matrix.exists_nonneg_mulVec_nonpos_of_not_posDef`
would contradict such a pairing by symmetry.
-/

open scoped Matrix

namespace TauCeti

universe u v

variable (V : Type u) [q : _root_.Quiver.{v} V] [Fintype V] [∀ a b : V, Fintype (a ⟶ b)]
  [DecidableEq V]

/-- The Tits form is positive definite if its polarization pairs a nonnegative dimension vector
strictly positively with every simple dimension vector. -/
public theorem titsForm_posDef_of_forall_titsPolarForm_single_pos {d : V → ℤ}
    (hd : 0 ≤ d) (hp : ∀ i, 0 < titsPolarForm V (Pi.single i 1) d) : (titsForm V).PosDef := by
  let B := (titsPolarForm V).toMatrix (Pi.basisFun ℤ V)
  let A := B.map (Int.castRingHom ℝ)
  let dR := Int.castRingHom ℝ ∘ d
  have hB : B.IsSymm :=
    (LinearMap.BilinForm.isSymm_toMatrix_iff_isSymm _).mpr ⟨titsPolarForm_comm V⟩
  have hA : A.IsSymm := hB.map _
  have hoff (i j : V) (hij : i ≠ j) : A i j ≤ 0 :=
    Int.cast_nonpos.mpr (toMatrix_titsPolarForm_apply_nonpos_of_ne V i j hij)
  have hdR : 0 ≤ dR := fun i ↦ Int.cast_nonneg (hd i)
  have hpR (i : V) : 0 < (A *ᵥ dR) i := by
    dsimp only [A, dR]
    rw [← RingHom.map_mulVec]
    have h := dotProduct_toMatrix_titsPolarForm_mulVec V (Pi.single i 1) d
    rw [single_one_dotProduct] at h
    exact Int.cast_pos.mpr (lt_of_lt_of_eq (hp i) h.symm)
  apply (titsForm_posDef_iff_posDef_toMatrix V).mpr
  apply (Matrix.posDef_map_intCast_iff (K := ℝ)).mp
  by_contra h
  obtain ⟨x, hx, hx0, hAx⟩ := Matrix.exists_nonneg_mulVec_nonpos_of_not_posDef hA hoff h
  have hpos := TauCeti.dotProduct_pos hpR hx hx0
  rw [dotProduct_comm, hA.dotProduct_mulVec_comm] at hpos
  exact hpos.not_ge (by
    simpa only [dotProduct_zero] using dotProduct_le_dotProduct_of_nonneg_left hAx hdR)

end TauCeti
