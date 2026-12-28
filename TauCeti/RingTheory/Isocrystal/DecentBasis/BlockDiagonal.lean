/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Isocrystal.DecentBasis
import Mathlib.LinearAlgebra.Isomorphisms
import TauCeti.LinearAlgebra.Matrix.Block.MulVec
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
  let Ψ : (∀ i, κ i → L) →ₛₗ[σ] (∀ i, κ i → L) :=
    { toFun x i := (M i).mulVecSemilinear σ (x i)
      map_add' x y := funext fun i ↦ map_add ((M i).mulVecSemilinear σ) _ _
      map_smul' a x := funext fun i ↦ map_smulₛₗ ((M i).mulVecSemilinear σ) a (x i) }
  refine (LinearMap.HasNewtonSlopes.piMap (Ψ := Ψ) hσπ (fun _ _ ↦ rfl) hs).of_linearEquiv
    (LinearEquiv.piCurry L fun i (_ : κ i) ↦ L).symm fun x ↦ ?_
  funext ⟨i, j⟩
  rw [LinearEquiv.piCurry_symm_apply, LinearEquiv.piCurry_symm_apply,
    mulVecSemilinear_apply, blockDiagonal'_mulVec_apply]
  dsimp only [Sigma.uncurry, Ψ, LinearMap.coe_mk, AddHom.coe_mk]
  rw [mulVecSemilinear_apply]
  rfl

/-- Each diagonal block has a tuple of Newton slopes indexed by a subset of the indices
of any given tuple for the full matrix. -/
theorem exists_set_hasNewtonSlopes_of_blockDiagonal' {α : Type*} {s : α → ℚ}
    (hs : ((blockDiagonal' M).mulVecSemilinear σ).HasNewtonSlopes π s) (i : ι) :
    ∃ t : Set α, ((M i).mulVecSemilinear σ).HasNewtonSlopes π fun j : t ↦ s j := by
  let p := LinearMap.funLeft L L (Sigma.mk i : κ i → Sigma κ)
  have hp : Surjective p := sigma_mk_injective.surjective_comp_right
  let Φ := (blockDiagonal' M).mulVecSemilinear σ
  have h : Semiconj p Φ ((M i).mulVecSemilinear σ) := by
    intro x
    funext j
    simp only [p, Φ, LinearMap.funLeft_apply, mulVecSemilinear_apply, blockDiagonal'_mulVec_apply]
    rfl
  have hk : ∀ x ∈ LinearMap.ker p, Φ x ∈ LinearMap.ker p := by
    intro x hx
    rw [LinearMap.mem_ker, h x, LinearMap.mem_ker.mp hx, map_zero]
  obtain ⟨e, r, a, hr, ha, he⟩ := LinearMap.hasNewtonSlopes_iff.mp hs
  obtain ⟨t, b, -, hb⟩ := LinearMap.exists_basis_mapQ_iterate_eq hk he
  have ht := (LinearMap.hasNewtonSlopes_iff (s := fun j : t ↦ s j) (π := π)
    (Φ := (LinearMap.ker p).mapQ (LinearMap.ker p) Φ hk)).mpr
    ⟨b, r, fun j : t ↦ a j, hr, fun j ↦ ha j, hb⟩
  refine ⟨t, ht.of_linearEquiv (p.quotKerEquivOfSurjective hp) ?_⟩
  intro y
  induction y using Submodule.Quotient.induction_on with
  | _ x =>
    rw [Submodule.mapQ_apply, LinearMap.quotKerEquivOfSurjective_apply_mk,
      LinearMap.quotKerEquivOfSurjective_apply_mk, h x]

end Matrix
