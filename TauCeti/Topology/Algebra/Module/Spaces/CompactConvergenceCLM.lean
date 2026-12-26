/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Module.Spaces.CompactConvergenceCLM
public import Mathlib.Topology.Algebra.Module.Spaces.ContinuousLinearMap
public import TauCeti.Topology.Algebra.Module.Spaces.UniformConvergenceCLM
import Mathlib.Analysis.LocallyConvex.Bounded
import Mathlib.Topology.Algebra.Module.UniformConvergence

/-!
# Compact convergence: evaluation of compositions and scalars acting on the codomain

The native pre/postcomposition operators preserve the topology of uniform convergence on compact
sets. Their generated application rules return a continuous semilinear map through a native type
copy; the pointwise rules here evaluate that map without unfolding those copies at call sites.
They are intended for explicit rewriting: the generated map-valued rules fire first under `simp`.
If continuous semilinear maps `L a` depend continuously on a parameter `a`, uniformly on bounded
sets, then so does `T ∘ L a`, uniformly on compact sets, for a fixed `T`
(`ContinuousLinearMap.continuous_precompCompactConvergenceCLM_apply`).

Mathlib makes `E →SL_c[σ] F` a topological vector space over the field `𝕜₂` of `F` for which the
maps are semilinear (`CompactConvergenceCLM.continuousSMul`). Scalars of any other normed field
`𝕜` acting continuously on `F`, and commuting with `𝕜₂`, act continuously as well
(`CompactConvergenceCLM.instContinuousSMul`), since a continuous map sends a compact set to a
compact, hence bounded, set. For instance the complex distributions `𝓓'(Ω, ℂ)`, which are real
linear maps on real test functions, form a complex topological vector space.
-/

public section

open scoped CompactConvergenceCLM

namespace ContinuousLinearMap

section

variable {𝕜₁ 𝕜₂ 𝕜₃ : Type*} [NormedField 𝕜₁] [NormedField 𝕜₂] [NormedField 𝕜₃]
  {σ : 𝕜₁ →+* 𝕜₂} {τ : 𝕜₂ →+* 𝕜₃} {ρ : 𝕜₁ →+* 𝕜₃} [RingHomCompTriple σ τ ρ]
  {E F G : Type*} [AddCommGroup E] [Module 𝕜₁ E] [AddCommGroup F] [Module 𝕜₂ F]
  [AddCommGroup G] [Module 𝕜₃ G] [TopologicalSpace E] [TopologicalSpace F] [TopologicalSpace G]
  [IsTopologicalAddGroup G] [ContinuousConstSMul 𝕜₃ G]

/-- Native compact-convergence precomposition evaluates by ordinary function composition. -/
theorem precompCompactConvergenceCLM_apply_apply
    (L : E →SL[σ] F) (f : F →SL_c[τ] G) (x : E) :
    (L.precompCompactConvergenceCLM G f) x = f (L x) := by
  rw [precompCompactConvergenceCLM_apply]
  -- The generated rule returns composition through the native uniform-convergence type copy.
  rfl

/-- Native compact-convergence postcomposition evaluates by ordinary function composition. -/
theorem postcompCompactConvergenceCLM_apply_apply
    [IsTopologicalAddGroup F] [ContinuousConstSMul 𝕜₂ F]
    (L : F →SL[τ] G) (f : E →SL_c[σ] F) (x : E) :
    (L.postcompCompactConvergenceCLM E f) x = L (f x) := by
  rw [postcompCompactConvergenceCLM_apply]
  -- The same type-copy reduction evaluates composition and leaves both map topologies intact.
  rfl

/-- **Precomposition is continuous in the operator.** If the continuous semilinear maps
`L a : E → F` depend continuously on a parameter `a`, uniformly on bounded sets, then so does
`T ∘ L a`, uniformly on compact sets, for a fixed continuous semilinear map `T : F → G`. -/
theorem continuous_precompCompactConvergenceCLM_apply {A : Type*} [TopologicalSpace A]
    [IsTopologicalAddGroup E] [ContinuousSMul 𝕜₁ E] [IsTopologicalAddGroup F]
    {L : A → E →SL[σ] F} (hL : Continuous L) (T : F →SL_c[τ] G) :
    Continuous fun a ↦ (L a).precompCompactConvergenceCLM G T := by
  let : UniformSpace F := IsTopologicalAddGroup.rightUniformSpace F
  have : IsUniformAddGroup F := isUniformAddGroup_of_addCommGroup
  let : UniformSpace G := IsTopologicalAddGroup.rightUniformSpace G
  have : IsUniformAddGroup G := isUniformAddGroup_of_addCommGroup
  -- Composition with `T` is uniformly continuous for uniform convergence on bounded sets.
  have h : Continuous fun a ↦ (T : F →SL[τ] G).comp (L a) := by
    refine (UniformConvergenceCLM.isEmbedding_coeFn ρ G
      {S : Set E | Bornology.IsVonNBounded 𝕜₁ S}).continuous_iff.2 ?_
    exact (UniformOnFun.postcomp_uniformContinuous
      (T : F →SL[τ] G).uniformContinuous).continuous.comp
        ((UniformConvergenceCLM.isEmbedding_coeFn σ F
          {S : Set E | Bornology.IsVonNBounded 𝕜₁ S}).continuous.comp hL)
  -- Compact sets are bounded, so bounded convergence is finer than compact convergence.
  exact continuous_le_rng (UniformConvergenceCLM.topologicalSpace_mono ρ G
    (𝔖₁ := {S | Bornology.IsVonNBounded 𝕜₁ S}) (𝔖₂ := {S | IsCompact S})
    fun _ hs ↦ hs.isVonNBounded 𝕜₁) h

end

end ContinuousLinearMap

namespace CompactConvergenceCLM

variable {𝕜₁ 𝕜₂ : Type*} [NormedField 𝕜₁] [NormedField 𝕜₂] {σ : 𝕜₁ →+* 𝕜₂}
  {E F : Type*} [AddCommGroup E] [Module 𝕜₁ E] [TopologicalSpace E] [AddCommGroup F]
  [Module 𝕜₂ F] [TopologicalSpace F] [IsTopologicalAddGroup F]
  (𝕜 : Type*) [NormedField 𝕜] [Module 𝕜 F] [SMulCommClass 𝕜₂ 𝕜 F] [ContinuousSMul 𝕜 F]

/-- **Scalars acting on the codomain act continuously for compact convergence.** If a normed field
`𝕜` acts continuously on `F`, commuting with the scalars of the semilinear maps, then
`E →SL_c[σ] F` is a topological vector space over `𝕜`: the image of a compact set under a
continuous map is compact, hence von Neumann bounded over `𝕜`. -/
instance instContinuousSMul : ContinuousSMul 𝕜 (E →SL_c[σ] F) := by
  let : UniformSpace F := IsTopologicalAddGroup.rightUniformSpace F
  have : IsUniformAddGroup F := isUniformAddGroup_of_addCommGroup
  let φ : (E →SL_c[σ] F) →ₗ[𝕜] E → F := ⟨⟨DFunLike.coe, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
  exact UniformOnFun.continuousSMul_induced_of_image_bounded 𝕜 E F (E →SL_c[σ] F) φ ⟨rfl⟩
    fun u s hs ↦ (hs.image u.continuous).isVonNBounded 𝕜

end CompactConvergenceCLM
