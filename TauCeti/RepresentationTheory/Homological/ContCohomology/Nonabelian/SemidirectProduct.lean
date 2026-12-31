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

The kernel inclusion and the projection form an extension whenever both are equivariant.
For an equivariant linear action of `M` on `V`, the inclusion of `V` and the projection
onto `M` give `MulDistribMulActionHom.isGroupExtension_semidirectProduct`. This supplies
the extension hypothesis of `IsGroupExtension.equivOfRightInverse` for nonabelian `H¹`.
-/

public section

open TauCeti.NonabelianH1
open SemidirectProduct (inl continuous_inl rightHom continuous_rightHom isEmbedding_inl
  rightHom_surjective range_inl_eq_ker_rightHom)
open scoped LinearEquiv SemidirectProduct

/-- For any kernel, equivariance of the inclusion and projection gives an extension of
`G`-groups. No coordinate formula away from the kernel is needed for the left factor. -/
theorem SemidirectProduct.isGroupExtension {G N M : Type*} [Group G] [Group N] [Group M]
    {ψ : M →* MulAut N} [TopologicalSpace N] [TopologicalSpace M]
    [MulDistribMulAction G N] [MulDistribMulAction G M] [MulDistribMulAction G (N ⋊[ψ] M)]
    (hi : ∀ (g : G) (n : N), g • (inl n : N ⋊[ψ] M) = inl (g • n))
    (hr : ∀ (g : G) (x : N ⋊[ψ] M), (g • x).right = g • x.right) :
    IsGroupExtension G (⟨inl, continuous_inl⟩ : N →ₜ* N ⋊[ψ] M)
      ⟨rightHom, continuous_rightHom⟩ where
  map_smul_left g n := (hi g n).symm
  map_smul_right := hr
  isEmbedding := isEmbedding_inl
  surjective := rightHom_surjective
  mulExact := MonoidHom.mulExact_iff.mpr (range_inl_eq_ker_rightHom (φ := ψ)).symm

variable {G L V M : Type*} [Group G] [Semiring L] [MulAction G L]
  [AddCommGroup V] [Module L V] [DistribMulAction G V] [SMulDistribClass G L V]

namespace MulDistribMulActionHom

variable [Group M] [MulDistribMulAction G M]
variable [TopologicalSpace V] [TopologicalSpace M]
  (φ : M →*[G] (V ≃ₗ[L] V))

/-- The kernel inclusion and the projection form an extension whenever both are equivariant.
For an equivariant linear action `φ` of `M` on `V`, the sequence `1 → V → V ⋊ M → M → 1`
is `G`-equivariant and short exact. The maps are continuous and the kernel inclusion
is a topological embedding. -/
theorem isGroupExtension_semidirectProduct :
    IsGroupExtension G (⟨inl, continuous_inl⟩ : Multiplicative V →ₜ* _ ⋊[φ.toMulAut] M)
      ⟨rightHom, continuous_rightHom⟩ :=
  SemidirectProduct.isGroupExtension (smul_inl φ) (smul_right φ)

end MulDistribMulActionHom
