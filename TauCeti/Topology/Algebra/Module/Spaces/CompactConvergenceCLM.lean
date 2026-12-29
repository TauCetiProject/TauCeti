/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Module.Spaces.CompactConvergenceCLM
public import Mathlib.Topology.Algebra.Module.Spaces.ContinuousLinearMap
public import TauCeti.Topology.Algebra.Module.Spaces.UniformConvergenceCLM
import Mathlib.Topology.Algebra.Module.UniformConvergence

/-!
# Compact convergence: compositions and scalars acting on the codomain

The native pre/postcomposition operators preserve the topology of uniform convergence on compact
sets. Their generated application rules return a continuous semilinear map through a native type
copy; the pointwise rules here evaluate that map without unfolding those copies at call sites.
They are intended for explicit rewriting: the generated map-valued rules fire first under `simp`.

Postcomposition also passes from bounded to compact convergence: if `A x : E →SL[σ] F` depends
continuously on `x` for uniform convergence on bounded sets, then so does `T ∘ A x` for a fixed `T`,
for uniform convergence on compact sets
(`ContinuousLinearMap.continuous_postcomp_compactConvergence`).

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

/-- Compact-convergence precomposition commutes with every scalar action on the codomain that
commutes with the scalars of the maps, not only with those of `𝕜₃`: for instance with complex
scalars on complex-valued real-linear functionals. -/
theorem precompCompactConvergenceCLM_smul {R : Type*} [Monoid R] [DistribMulAction R G]
    [SMulCommClass 𝕜₃ R G] [ContinuousConstSMul R G] (L : E →SL[σ] F) (c : R)
    (f : F →SL_c[τ] G) :
    L.precompCompactConvergenceCLM G (c • f) = c • L.precompCompactConvergenceCLM G f := by
  ext x
  rw [precompCompactConvergenceCLM_apply_apply]
  -- Both sides evaluate `c • f` at `L x`, through the same native type copy as above.
  rfl

/-- Native compact-convergence postcomposition evaluates by ordinary function composition. -/
theorem postcompCompactConvergenceCLM_apply_apply
    [IsTopologicalAddGroup F] [ContinuousConstSMul 𝕜₂ F]
    (L : F →SL[τ] G) (f : E →SL_c[σ] F) (x : E) :
    (L.postcompCompactConvergenceCLM E f) x = L (f x) := by
  rw [postcompCompactConvergenceCLM_apply]
  -- The same type-copy reduction evaluates composition and leaves both map topologies intact.
  rfl

end ContinuousLinearMap

namespace ContinuousLinearMap

variable {𝕜₁ 𝕜₂ 𝕜₃ : Type*} [NormedField 𝕜₁] [NormedField 𝕜₂] [NormedField 𝕜₃]
  {σ : 𝕜₁ →+* 𝕜₂} {τ : 𝕜₂ →+* 𝕜₃} {ρ : 𝕜₁ →+* 𝕜₃}
  {E F G : Type*} [AddCommGroup E] [Module 𝕜₁ E] [AddCommGroup F] [Module 𝕜₂ F]
  [AddCommGroup G] [Module 𝕜₃ G] [TopologicalSpace E] [TopologicalSpace F] [TopologicalSpace G]

/-- **Postcomposition carries bounded convergence to compact convergence.** If `A x` depends
continuously on `x`, uniformly on bounded sets, then for a fixed `T` the composition `T ∘ A x`
depends continuously on `x`, uniformly on compact sets: compact sets are bounded, and `T` is
uniformly continuous. -/
theorem continuous_postcomp_compactConvergence {X : Type*} [TopologicalSpace X]
    [IsTopologicalAddGroup E] [ContinuousSMul 𝕜₁ E] [IsTopologicalAddGroup F]
    [IsTopologicalAddGroup G] {A : X → E →SL[σ] F} (hA : Continuous A) (T : F →SL_c[τ] G)
    {f : X → E →SL_c[ρ] G} (hf : ∀ x e, f x e = T (A x e)) : Continuous f := by
  let _ : UniformSpace F := IsTopologicalAddGroup.rightUniformSpace F
  have : IsUniformAddGroup F := isUniformAddGroup_of_addCommGroup
  let _ : UniformSpace G := IsTopologicalAddGroup.rightUniformSpace G
  have : IsUniformAddGroup G := isUniformAddGroup_of_addCommGroup
  rw [(UniformConvergenceCLM.isEmbedding_coeFn ρ G {S : Set E | IsCompact S}).continuous_iff]
  -- Bounded convergence, then compact convergence, then postcomposition by `T`.
  refine ((UniformOnFun.postcomp_uniformContinuous
    (uniformContinuous_addMonoidHom_of_continuous T.continuous)).continuous.comp <|
    (UniformOnFun.uniformContinuous_ofFun_toFun_of_subset _ {S : Set E | IsCompact S} _
      fun _ (hS : IsCompact _) ↦ hS.isVonNBounded 𝕜₁).continuous.comp <|
    (UniformConvergenceCLM.isEmbedding_coeFn σ F _).continuous.comp hA).congr fun x ↦ ?_
  exact funext fun e ↦ (hf x e).symm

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
