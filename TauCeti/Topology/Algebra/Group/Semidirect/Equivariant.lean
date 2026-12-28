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
    · have h : Continuous (fun x : G × (Multiplicative V ⋊[φ.toMulAut] M) ↦
          Multiplicative.ofAdd (x.1 • x.2.left.toAdd)) :=
        continuous_ofAdd.comp (continuous_smul.comp
          (continuous_fst.prodMk (continuous_toAdd.comp (continuous_left.comp continuous_snd))))
      exact h.congr fun x ↦ by
        rw [smul_left]
        apply Multiplicative.toAdd.injective
        rw [toAdd_ofAdd, Multiplicative.toAdd_smul]
    · have h : Continuous (fun x : G × (Multiplicative V ⋊[φ.toMulAut] M) ↦
          x.1 • x.2.right) :=
        continuous_smul.comp (continuous_fst.prodMk (continuous_right.comp continuous_snd))
      exact h.congr fun x ↦ (smul_right φ x.1 x.2).symm

end MulDistribMulActionHom
