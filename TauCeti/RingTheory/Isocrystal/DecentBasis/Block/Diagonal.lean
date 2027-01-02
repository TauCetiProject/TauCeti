/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Isocrystal.DecentBasis
import TauCeti.Data.Matrix.Block
import TauCeti.RingTheory.Isocrystal.DecentBasis.Realization
import TauCeti.RingTheory.Isocrystal.DecentBasis.Subquotient

/-!
# Newton slopes of block diagonal semilinear maps

For a block diagonal matrix the coordinate projections intertwine the semilinear maps.
The quotient basis theorem therefore gives a subfamily of the ambient Newton slopes on
each block. Conversely, when the scalar endomorphism fixes the slope parameter, the
product theorem `LinearMap.HasNewtonSlopes.piMap` combines the tuples on the blocks.
Neither argument requires a valuation or the existence of Newton slopes for arbitrary maps.
-/

public section

open Function

namespace Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {κ : ι → Type*} [∀ i, Fintype (κ i)]

variable {L : Type*} [Field L] {σ : L →+* L} {π : L} {M : ∀ i, Matrix (κ i) (κ i) L}

/-- Concatenate tuples of Newton slopes of the blocks to obtain Newton slopes of the
block diagonal matrix. -/
theorem hasNewtonSlopes_mulVecSemilinear_blockDiagonal' (hσπ : σ π = π)
    {η : ι → Type*} {s : ∀ i, η i → ℚ}
    (hs : ∀ i, ((M i).mulVecSemilinear σ).HasNewtonSlopes π (s i)) :
    ((blockDiagonal' M).mulVecSemilinear σ).HasNewtonSlopes π (Sigma.uncurry s) := by
  let e := LinearEquiv.piCurry L fun i (_ : κ i) ↦ L
  let Ψ := e.toLinearMap ∘ₛₗ (blockDiagonal' M).mulVecSemilinear σ ∘ₛₗ e.symm.toLinearMap
  refine (LinearMap.HasNewtonSlopes.piMap (Ψ := Ψ) hσπ ?_ hs).of_linearEquiv e.symm ?_
  · intro x i
    funext j
    simp only [Ψ, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, e,
      LinearEquiv.piCurry_apply, LinearEquiv.piCurry_symm_apply, Sigma.curry, Sigma.uncurry,
      mulVecSemilinear_apply, blockDiagonal'_mulVec_apply, Function.comp_def]
  · intro x
    simp only [Ψ, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, e.symm_apply_apply]

/-- Each diagonal block has a tuple of Newton slopes indexed by a subset of the indices
of any given tuple for the full matrix. -/
theorem exists_set_hasNewtonSlopes_of_blockDiagonal' {α : Type*} {s : α → ℚ}
    (hs : ((blockDiagonal' M).mulVecSemilinear σ).HasNewtonSlopes π s) (i : ι) :
    ∃ t : Set α, ((M i).mulVecSemilinear σ).HasNewtonSlopes π fun j : t ↦ s j := by
  let p := LinearMap.funLeft L L (Sigma.mk i : κ i → Sigma κ)
  have hp : Surjective p := sigma_mk_injective.surjective_comp_right
  refine hs.exists_set_of_surjective hp fun x ↦ ?_
  funext j
  simp only [p, LinearMap.funLeft_apply, mulVecSemilinear_apply, blockDiagonal'_mulVec_apply]
  rfl

end Matrix
