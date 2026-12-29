/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.SemidirectProduct.Equivariant
public import TauCeti.Topology.Algebra.Group.Semidirect.Product
public import TauCeti.Topology.Algebra.GroupAction.TypeTags

/-!
# Continuity of the action on an equivariant semidirect product

Continuity can be checked on the two coordinates for arbitrary group factors.
For the diagonal action of `G` on `V ⋊ M` associated to an equivariant linear action of
`M` on `V`, continuity of the scalar actions on `V` and `M` gives continuity on the
semidirect product with its product topology.
-/

public section

open SemidirectProduct (continuous_iff continuous_left continuous_right)
open scoped LinearEquiv SemidirectProduct

/-- A coordinatewise scalar action on a semidirect product is continuous as soon as the
actions on the factors are continuous. -/
theorem SemidirectProduct.continuousSMul_of_smul_left_right {G N M : Type*} [Group N] [Group M]
    {ψ : M →* MulAut N} [TopologicalSpace G] [TopologicalSpace N] [TopologicalSpace M]
    [SMul G N] [SMul G M] [SMul G (N ⋊[ψ] M)] [ContinuousSMul G N] [ContinuousSMul G M]
    (hl : ∀ (g : G) (x : N ⋊[ψ] M), (g • x).left = g • x.left)
    (hr : ∀ (g : G) (x : N ⋊[ψ] M), (g • x).right = g • x.right) :
    ContinuousSMul G (N ⋊[ψ] M) where
  continuous_smul := by
    refine continuous_iff.2 ⟨?_, ?_⟩
    · simp only [hl]
      exact continuous_fst.smul (continuous_left.comp continuous_snd)
    · simp only [hr]
      exact continuous_fst.smul (continuous_right.comp continuous_snd)

variable {G L V M : Type*} [Group G] [Semiring L] [MulAction G L]
  [AddCommGroup V] [Module L V] [DistribMulAction G V] [SMulDistribClass G L V]

namespace MulDistribMulActionHom

variable [Group M] [MulDistribMulAction G M] (φ : M →*[G] (V ≃ₗ[L] V))

/-- The action of `G` on `V ⋊ M` is continuous when its actions on `V` and on `M` are. -/
instance [TopologicalSpace G] [TopologicalSpace V] [TopologicalSpace M] [ContinuousSMul G V]
    [ContinuousSMul G M] : ContinuousSMul G (Multiplicative V ⋊[φ.toMulAut] M) :=
  SemidirectProduct.continuousSMul_of_smul_left_right (smul_left φ) (smul_right φ)

end MulDistribMulActionHom
