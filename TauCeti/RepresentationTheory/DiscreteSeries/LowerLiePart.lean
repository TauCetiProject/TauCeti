/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Normed.Operator.Mul
public import Mathlib.Topology.Algebra.Module.Star
public import TauCeti.Algebra.Lie.Unitary.Form
public import TauCeti.Analysis.HeisenbergModel.Fock.Basic

/-!
# Entry masks and the lower Lie part for `U(ε)`

Let `n` be a finite index type, `ε, ε' : n → ℤˣ` sign vectors and `o : n → ℤ` an ordering
of the indices. This file builds the entry-mask layer of the holomorphic discrete series
of `U(ε)`:

* `TauCeti.DiscreteSeries.entryMask`: the continuous linear map keeping the entries
  `(i, j)` of a matrix that satisfy a decidable relation and putting `0` elsewhere.
* `TauCeti.DiscreteSeries.lowerMask ε' o`: the part of a matrix strictly below the
  diagonal for the order `o`, inside the blocks of `ε'`.
* `TauCeti.DiscreteSeries.lowerLiePart ε ε' o c`: the real linear map
  `X ↦ N - J Nᴴ J`, where `J = TauCeti.Fock.signMatrix ε` and `N` is
  `lowerMask ε' o X` plus `c` times the diagonal of `X`; its values lie in the unitary
  Lie algebra `Matrix.unitaryLieAlgebraOf J`
  (`TauCeti.DiscreteSeries.lowerLiePart_mem_unitaryLie`).

## Provenance

Adapted from `New.entryMask` (`src/Lib/DiscreteSeries/FlenstedJensen/Defs.lean`) and
`New.lowerMask`, `New.lowerLiePart`, `New.lowerLiePart_mem_unitaryLie`
(`src/Lib/DiscreteSeries/Holomorphic/HighestVectorExtension.lean`) of `grh-lean`
(https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC),
with one formulation change: the source's Lie algebra `New.unitaryLie (signMatrix ε)`
is the landed `Matrix.unitaryLieAlgebraOf (TauCeti.Fock.signMatrix ε)`, whose membership
is stated as `Xᴴ * J = -(J * X)`.
-/

public section

open Matrix ContinuousLinearMap
open scoped Matrix.Norms.L2Operator

namespace TauCeti.DiscreteSeries

variable {n : Type*} [Fintype n] [DecidableEq n]

/-! ### Entry masks -/

/-- The continuous linear map that keeps the entries `(i, j)` of a matrix satisfying
`r i j` and puts `0` elsewhere. -/
noncomputable def entryMask (r : n → n → Prop) [DecidableRel r] : Matrix n n ℂ →L[ℂ] Matrix n n ℂ :=
  LinearMap.toContinuousLinearMap
    ({ toFun := fun Z ↦ Matrix.of fun i j ↦ if r i j then Z i j else 0
       map_add' := fun Z W ↦ by
         ext i j
         by_cases h : r i j <;> simp [h]
       map_smul' := fun c Z ↦ by
         ext i j
         by_cases h : r i j <;> simp [h] } : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ)

omit [DecidableEq n] in
@[simp]
theorem entryMask_apply (r : n → n → Prop) [DecidableRel r] (Z : Matrix n n ℂ)
    (i j : n) : entryMask r Z i j = if r i j then Z i j else 0 := by
  simp [entryMask]

/-- The part of a matrix strictly below the diagonal for the order `o`, inside the
blocks of `ε'`: it keeps the entry `(i, j)` when `o j < o i` and `ε' i = ε' j`. -/
noncomputable def lowerMask (ε' : n → ℤˣ) (o : n → ℤ) : Matrix n n ℂ →L[ℂ] Matrix n n ℂ :=
  entryMask fun i j ↦ o j < o i ∧ ε' i = ε' j

omit [DecidableEq n] in
@[simp]
theorem lowerMask_apply (ε' : n → ℤˣ) (o : n → ℤ) (Z : Matrix n n ℂ) (i j : n) :
    lowerMask ε' o Z i j = if o j < o i ∧ ε' i = ε' j then Z i j else 0 := by
  simp [lowerMask]

/-! ### The lower Lie part -/

/-- The real linear map `X ↦ N - J Nᴴ J` on complex matrices, where
`J = TauCeti.Fock.signMatrix ε` and `N` is `lowerMask ε' o X` plus `c` times the
diagonal of `X`. -/
noncomputable def lowerLiePart (ε ε' : n → ℤˣ) (o : n → ℤ) (c : ℂ) :
    Matrix n n ℂ →L[ℝ] Matrix n n ℂ :=
  (1 - mulLeftRight ℝ (Matrix n n ℂ) (TauCeti.Fock.signMatrix ε)
      (TauCeti.Fock.signMatrix ε) * starL' (A := Matrix n n ℂ) ℝ) *
    (lowerMask ε' o + c • entryMask Eq).restrictScalars ℝ

/-- The lower Lie part of `Z` is `N - J Nᴴ J`, where `J = TauCeti.Fock.signMatrix ε` and
`N = lowerMask ε' o Z + c • entryMask Eq Z`. -/
theorem lowerLiePart_apply (ε ε' : n → ℤˣ) (o : n → ℤ) (c : ℂ) (Z : Matrix n n ℂ) :
    lowerLiePart ε ε' o c Z
      = (lowerMask ε' o Z + c • entryMask Eq Z)
        - TauCeti.Fock.signMatrix ε
          * (lowerMask ε' o Z + c • entryMask Eq Z)ᴴ * TauCeti.Fock.signMatrix ε := by
  simp [lowerLiePart, starL'_apply, Matrix.star_eq_conjTranspose]

/-- The values of `lowerLiePart` lie in the unitary Lie algebra of `U(diag ε)`. -/
theorem lowerLiePart_mem_unitaryLie (ε ε' : n → ℤˣ) (o : n → ℤ) (c : ℂ)
    (Z : Matrix n n ℂ) :
    lowerLiePart ε ε' o c Z ∈ Matrix.unitaryLieAlgebraOf (TauCeti.Fock.signMatrix ε) := by
  have J_sq : TauCeti.Fock.signMatrix ε * TauCeti.Fock.signMatrix ε = 1 :=
    TauCeti.Fock.signMatrix_mul_signMatrix
  have J_herm : (TauCeti.Fock.signMatrix ε)ᴴ = TauCeti.Fock.signMatrix ε :=
    TauCeti.Fock.conjTranspose_signMatrix
  rw [Matrix.mem_unitaryLieAlgebraOf_iff, lowerLiePart_apply]
  have h_left : ((lowerMask ε' o Z + c • entryMask Eq Z)
        - TauCeti.Fock.signMatrix ε * (lowerMask ε' o Z + c • entryMask Eq Z)ᴴ
          * TauCeti.Fock.signMatrix ε)ᴴ * TauCeti.Fock.signMatrix ε
      = (lowerMask ε' o Z + c • entryMask Eq Z)ᴴ * TauCeti.Fock.signMatrix ε
        - TauCeti.Fock.signMatrix ε * (lowerMask ε' o Z + c • entryMask Eq Z) := by
    simp [conjTranspose_sub, conjTranspose_mul, J_herm, Matrix.sub_mul, Matrix.mul_assoc,
      J_sq]
  have h_right : TauCeti.Fock.signMatrix ε
        * ((lowerMask ε' o Z + c • entryMask Eq Z)
          - TauCeti.Fock.signMatrix ε * (lowerMask ε' o Z + c • entryMask Eq Z)ᴴ
            * TauCeti.Fock.signMatrix ε)
      = TauCeti.Fock.signMatrix ε * (lowerMask ε' o Z + c • entryMask Eq Z)
        - (lowerMask ε' o Z + c • entryMask Eq Z)ᴴ * TauCeti.Fock.signMatrix ε := by
    simp only [Matrix.mul_sub, ← Matrix.mul_assoc, J_sq, Matrix.one_mul]
  rw [h_left, h_right, neg_sub]

end TauCeti.DiscreteSeries
