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

For the diagonal action of `G` on `V ⋊ M` associated to an equivariant linear action of
`M` on `V`, continuity of the scalar actions on `V` and `M` gives continuity on the
semidirect product with its product topology.
-/

public section

open SemidirectProduct (continuous_iff continuous_left continuous_right)
open scoped LinearEquiv SemidirectProduct

variable {G L V M : Type*} [Group G] [Semiring L] [MulAction G L]
  [AddCommGroup V] [Module L V] [DistribMulAction G V] [SMulDistribClass G L V]

namespace MulDistribMulActionHom

variable [Group M] [MulDistribMulAction G M] (φ : M →*[G] (V ≃ₗ[L] V))

/-- The action of `G` on `V ⋊ M` is continuous when its actions on `V` and on `M` are. -/
instance [TopologicalSpace G] [TopologicalSpace V] [TopologicalSpace M] [ContinuousSMul G V]
    [ContinuousSMul G M] : ContinuousSMul G (Multiplicative V ⋊[φ.toMulAut] M) where
  continuous_smul := by
    refine continuous_iff.2 ⟨?_, ?_⟩
    · simp only [smul_left]
      exact (Multiplicative.continuousSMul (M := G) (A := V)).continuous_smul.comp
        (continuous_fst.prodMk (continuous_left.comp continuous_snd))
    · simp only [smul_right]
      exact continuous_fst.smul (continuous_right.comp continuous_snd)

end MulDistribMulActionHom
