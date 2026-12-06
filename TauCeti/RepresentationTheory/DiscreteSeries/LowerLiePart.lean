/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Unitary.Form
public import TauCeti.Topology.Algebra.Module.Matrix
public import TauCeti.Analysis.HeisenbergModel.Fock.Basic

/-!
# The lower Lie part for `U(ε)`

Let `n` be a finite index type, `ε, ε' : n → ℤˣ` sign vectors and `o : n → ℤ` an ordering
of the indices. The lower Lie part `lowerLiePart ε ε' o c` is a real-linear map from complex
matrices into the unitary Lie algebra `𝔲(J)` of `J = TauCeti.Fock.signMatrix ε`: it takes the
part of a matrix strictly below the diagonal for `o` inside the blocks of `ε'`, adds `c` times
its diagonal, and sends the result into `𝔲(J)` by `N ↦ N - J Nᴴ J`, which is twice the
projection onto `𝔲(J)` along the `J`-Hermitian matrices. It is built from the entry masks
`Matrix.entryMask` of `TauCeti/Topology/Algebra/Module/Matrix.lean`.

These are the real Lie algebra directions of an exponential chart for the coefficient of a
highest vector: the opposite root directions inside the blocks of `ε'` (the `E_ab` with
`ε' a = ε' b` and `o a < o b`) annihilate the highest vector, so among the
`ε'`-block-diagonal directions only the strictly lower part inside the blocks and the
diagonal contribute to the derivative of that coefficient.

* `TauCeti.DiscreteSeries.lowerMask ε' o`: the part of a matrix strictly below the
  diagonal for the order `o`, inside the blocks of `ε'`.
* `TauCeti.DiscreteSeries.lowerLiePart ε ε' o c`: the real linear map
  `X ↦ N - J Nᴴ J`, where `J = TauCeti.Fock.signMatrix ε` and `N` is
  `lowerMask ε' o X` plus `c` times the diagonal of `X`; its values lie in the unitary
  Lie algebra `Matrix.unitaryLieAlgebraOf J`
  (`TauCeti.DiscreteSeries.lowerLiePart_mem_unitaryLieAlgebraOf`).

## Provenance

Adapted from `New.lowerMask`, `New.lowerLiePart`, `New.lowerLiePart_mem_unitaryLie`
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

variable {n : Type*}

/-- The part of a matrix strictly below the diagonal for the order `o`, inside the
blocks of `ε'`: it keeps the entry `(i, j)` when `o j < o i` and `ε' i = ε' j`. -/
noncomputable def lowerMask (ε' : n → ℤˣ) (o : n → ℤ) : Matrix n n ℂ →L[ℂ] Matrix n n ℂ :=
  entryMask fun i j ↦ o j < o i ∧ ε' i = ε' j

@[simp]
theorem lowerMask_apply (ε' : n → ℤˣ) (o : n → ℤ) (Z : Matrix n n ℂ) (i j : n) :
    lowerMask ε' o Z i j = if o j < o i ∧ ε' i = ε' j then Z i j else 0 := by
  simp [lowerMask]

/-! ### The lower Lie part -/

variable [Fintype n] [DecidableEq n]

/-- The real linear map `X ↦ N - J Nᴴ J` on complex matrices, where
`J = TauCeti.Fock.signMatrix ε` and `N` is `lowerMask ε' o X` plus `c` times the
diagonal of `X`. -/
noncomputable def lowerLiePart (ε ε' : n → ℤˣ) (o : n → ℤ) (c : ℂ) :
    Matrix n n ℂ →L[ℝ] Matrix n n ℂ :=
  (1 - mulLeftRight ℝ (Matrix n n ℂ) (TauCeti.Fock.signMatrix ε)
      (TauCeti.Fock.signMatrix ε) * starL' (A := Matrix n n ℂ) ℝ) *
    (lowerMask ε' o + c • Matrix.entryMask (R := ℂ) Eq).restrictScalars ℝ

/-- The lower Lie part of `Z` is `N - J Nᴴ J`, where `J = TauCeti.Fock.signMatrix ε` and
`N = lowerMask ε' o Z + c • Matrix.entryMask Eq Z`. -/
theorem lowerLiePart_apply (ε ε' : n → ℤˣ) (o : n → ℤ) (c : ℂ) (Z : Matrix n n ℂ) :
    lowerLiePart ε ε' o c Z
      = (lowerMask ε' o Z + c • Matrix.entryMask (R := ℂ) Eq Z)
        - TauCeti.Fock.signMatrix ε
          * (lowerMask ε' o Z + c • Matrix.entryMask (R := ℂ) Eq Z)ᴴ
          * TauCeti.Fock.signMatrix ε := by
  simp [lowerLiePart, starL'_apply, Matrix.star_eq_conjTranspose]

/-- The values of `lowerLiePart` lie in the unitary Lie algebra of `U(diag ε)`. -/
theorem lowerLiePart_mem_unitaryLieAlgebraOf (ε ε' : n → ℤˣ) (o : n → ℤ) (c : ℂ)
    (Z : Matrix n n ℂ) :
    lowerLiePart ε ε' o c Z ∈ Matrix.unitaryLieAlgebraOf (TauCeti.Fock.signMatrix ε) :=
  lowerLiePart_apply ε ε' o c Z ▸ sub_mul_conjTranspose_mul_mem_unitaryLieAlgebraOf
    TauCeti.Fock.conjTranspose_signMatrix TauCeti.Fock.signMatrix_mul_signMatrix _

end TauCeti.DiscreteSeries
