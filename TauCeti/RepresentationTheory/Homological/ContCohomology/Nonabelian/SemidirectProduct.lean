/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Algebra.Group.Semidirect.Equivariant
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Nonabelian.ExactSequence

/-!
# The equivariant semidirect product extension

For an equivariant linear action of `M` on `V`, the inclusion of `V` and the projection
onto `M` give `MulDistribMulActionHom.isGroupExtension_semidirectProduct`. This supplies
the extension hypothesis of `IsGroupExtension.equivOfRightInverse` for nonabelian `H¹`.
-/

public section

open TauCeti.NonabelianH1
open SemidirectProduct (inl continuous_inl rightHom continuous_rightHom isEmbedding_inl
  rightHom_surjective range_inl_eq_ker_rightHom)
open scoped LinearEquiv SemidirectProduct

variable {G L V M : Type*} [Group G] [Semiring L] [MulAction G L]
  [AddCommGroup V] [Module L V] [DistribMulAction G V] [SMulDistribClass G L V]

namespace MulDistribMulActionHom

variable [Group M] [MulDistribMulAction G M]
variable [TopologicalSpace V] [TopologicalSpace M]
  (φ : M →*[G] (V ≃ₗ[L] V))

/-- For an equivariant linear action `φ` of `M` on `V`, the sequence `1 → V → V ⋊ M → M → 1`
is `G`-equivariant and short exact. The maps are continuous and the kernel inclusion
is a topological embedding. -/
theorem isGroupExtension_semidirectProduct :
    IsGroupExtension G (⟨inl, continuous_inl⟩ : Multiplicative V →ₜ* _ ⋊[φ.toMulAut] M)
      ⟨rightHom, continuous_rightHom⟩ where
  map_smul_left g v := by
    refine SemidirectProduct.ext ?_ ?_
    · exact (smul_left φ g (inl v)).symm
    · exact ((smul_right φ g (inl v)).trans (smul_one g)).symm
  map_smul_right g x := smul_right φ g x
  isEmbedding := isEmbedding_inl
  surjective := rightHom_surjective
  mulExact := MonoidHom.mulExact_iff.mpr (range_inl_eq_ker_rightHom (φ := φ.toMulAut)).symm

end MulDistribMulActionHom
