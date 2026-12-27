/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.VectorBundle.Basic
import TauCeti.Topology.VectorBundle.Section.Basic
import TauCeti.Topology.VectorBundle.Smul

/-!
# Fibrewise affine homeomorphisms of a topological vector bundle

For a nonzero scalar `c` and a continuous section `σ` of a topological vector bundle `E → B`, the
map `v ↦ c • v + σ` of the total space scales each fibre by `c` and then translates it by the
value of `σ` at its base point. It is a homeomorphism covering the identity of `B`, with inverse
`v ↦ c⁻¹ • (v - σ)` (`TauCeti.VectorBundle.affineHomeomorph`): both maps are continuous because
fibrewise scalar multiplication, sums and differences of continuous maps into the total space
are.

For `c = 1` it is the translation by `σ`, of which
`TauCeti.vectorBundleTranslateDiffeomorph` is the smooth form, and for `σ = 0` the fibrewise
dilation by `c`.
-/

public section

open Bundle

namespace TauCeti.VectorBundle

variable {𝕜 B F : Type*} [NontriviallyNormedField 𝕜] [TopologicalSpace B]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] {E : B → Type*}
  [∀ x, AddCommGroup (E x)] [∀ x, Module 𝕜 (E x)] [∀ x, TopologicalSpace (E x)]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle 𝕜 F E]

/-- **The fibrewise affine homeomorphism** `v ↦ c • v + σ` of the total space of a topological
vector bundle, for a nonzero scalar `c` and a continuous section `σ`: it scales each fibre by `c`
and then translates it by the value of `σ` at its base point, covering the identity of the base.
Its inverse is `v ↦ c⁻¹ • (v - σ)` (`TauCeti.VectorBundle.affineHomeomorph_symm_apply`). -/
def affineHomeomorph (c : 𝕜) (hc : c ≠ 0) (σ : ∀ b, E b)
    (hσ : Continuous fun b ↦ TotalSpace.mk' F b (σ b)) : TotalSpace F E ≃ₜ TotalSpace F E where
  toFun v := TotalSpace.mk' F v.proj (c • v.snd + σ v.proj)
  invFun v := TotalSpace.mk' F v.proj (c⁻¹ • (v.snd - σ v.proj))
  left_inv v := by simp [smul_smul, inv_mul_cancel₀ hc]
  right_inv v := by simp [smul_smul, mul_inv_cancel₀ hc]
  continuous_toFun :=
    (continuous_const.smul_totalSpace continuous_id).add_totalSpace (b := TotalSpace.proj) 𝕜
      (hσ.comp (FiberBundle.continuous_proj F E))
  continuous_invFun :=
    continuous_const.smul_totalSpace
      (continuous_id.sub_totalSpace (b := TotalSpace.proj) 𝕜
        (hσ.comp (FiberBundle.continuous_proj F E)))

@[simp]
theorem affineHomeomorph_apply (c : 𝕜) (hc : c ≠ 0) (σ : ∀ b, E b)
    (hσ : Continuous fun b ↦ TotalSpace.mk' F b (σ b)) (v : TotalSpace F E) :
    affineHomeomorph c hc σ hσ v = TotalSpace.mk' F v.proj (c • v.snd + σ v.proj) :=
  (rfl)

@[simp]
theorem affineHomeomorph_symm_apply (c : 𝕜) (hc : c ≠ 0) (σ : ∀ b, E b)
    (hσ : Continuous fun b ↦ TotalSpace.mk' F b (σ b)) (v : TotalSpace F E) :
    (affineHomeomorph c hc σ hσ).symm v = TotalSpace.mk' F v.proj (c⁻¹ • (v.snd - σ v.proj)) :=
  (rfl)

end TauCeti.VectorBundle
