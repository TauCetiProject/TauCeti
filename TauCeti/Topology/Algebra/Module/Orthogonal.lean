/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.SesquilinearForm.Orthogonal
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Basic
public import Mathlib.Topology.Separation.Basic

/-!
# Topological properties of orthogonal complements for sesquilinear pairings

For any sesquilinear pairing `B : M₁ →ₛₗ[I₁] M₂ →ₛₗ[I₂] M` into a `T₁` topological module `M`,
the orthogonal complement `S.orthogonalBilin B` of a submodule `S : Submodule R₁ M₁` is closed
whenever `B x` is continuous for every `x ∈ S`.

For the continuous dual pairing `topDualPairing` over `T1` scalars, taking the closure of
a submodule does not change its continuous annihilator.

## Main results

* `Submodule.isClosed_orthogonalBilin`: the orthogonal complement `S.orthogonalBilin B` is closed
  when `B x` is continuous for all `x ∈ S` and `M` is `T₁`.
* `Submodule.orthogonalBilin_topologicalClosure_topDualPairing_flip`: a submodule and its
  closure have the same continuous annihilator.
-/

public section

namespace Submodule

/-- Closing a submodule does not change its continuous annihilator over `T1` scalars. -/
@[simp]
theorem orthogonalBilin_topologicalClosure_topDualPairing_flip
    {𝕜 V : Type*} [CommSemiring 𝕜] [TopologicalSpace 𝕜] [ContinuousAdd 𝕜]
    [ContinuousConstSMul 𝕜 𝕜] [T1Space 𝕜] [AddCommMonoid V] [TopologicalSpace V]
    [ContinuousAdd V] [Module 𝕜 V] [ContinuousConstSMul 𝕜 V] (S : Submodule 𝕜 V) :
    S.topologicalClosure.orthogonalBilin (topDualPairing 𝕜 V).flip =
      S.orthogonalBilin (topDualPairing 𝕜 V).flip := by
  refine le_antisymm (Submodule.orthogonalBilin_le S.le_topologicalClosure) (fun f hf ↦ ?_)
  simp only [mem_orthogonalBilin, LinearMap.flip_apply, topDualPairing_apply] at hf ⊢
  have hker : (S : Set V) ⊆ f ⁻¹' {0} := hf
  have hclosed : IsClosed (f ⁻¹' {0}) := isClosed_singleton.preimage f.continuous
  have hclosure : (S.topologicalClosure : Set V) ⊆ f ⁻¹' {0} := by
    rw [topologicalClosure_coe]
    exact closure_minimal hker hclosed
  simpa only [Set.subset_def, Set.mem_preimage, Set.mem_singleton_iff, SetLike.mem_coe]
    using hclosure

variable {R R₁ R₂ M M₁ M₂ : Type*}
  [CommSemiring R] [CommSemiring R₁] [CommSemiring R₂]
  [AddCommMonoid M] [Module R M] [TopologicalSpace M] [T1Space M]
  [AddCommMonoid M₁] [Module R₁ M₁]
  [AddCommMonoid M₂] [Module R₂ M₂] [TopologicalSpace M₂]
  {I₁ : R₁ →+* R} {I₂ : R₂ →+* R}

/-- The orthogonal complement of a submodule with respect to a sesquilinear pairing that is
continuous in the second variable on each element of the submodule is closed, provided the codomain
is `T₁`. -/
theorem isClosed_orthogonalBilin (B : M₁ →ₛₗ[I₁] M₂ →ₛₗ[I₂] M) (S : Submodule R₁ M₁)
    (hB : ∀ x ∈ S, Continuous (B x)) :
    IsClosed (S.orthogonalBilin B : Set M₂) := by
  have heq : (S.orthogonalBilin B : Set M₂) = ⋂ x ∈ S, {y : M₂ | B x y = 0} := by
    ext y
    simp
  rw [heq]
  exact isClosed_biInter fun x hx ↦ isClosed_singleton.preimage (hB x hx)

end Submodule
