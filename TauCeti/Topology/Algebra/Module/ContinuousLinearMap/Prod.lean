/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.PiProd
public import Mathlib.Topology.Algebra.Module.Spaces.ContinuousLinearMap

/-!
# The algebra homomorphism given by products of continuous endomorphisms

Continuous endomorphisms `f` of `M₁` and `g` of `M₂` act componentwise on `M₁ × M₂` by
`f.prodMap g`. This file bundles `(f, g) ↦ f.prodMap g` as a homomorphism of algebras, the
continuous counterpart of Mathlib's `LinearMap.prodMapAlgHom`, and shows that it is continuous for
the topologies of uniform convergence on bounded sets.

## Main definitions

* `ContinuousLinearMap.prodMapAlgHom`: `ContinuousLinearMap.prodMap` as a homomorphism of algebras.

## Main results

* `ContinuousLinearMap.continuous_prodMapAlgHom`: this homomorphism is continuous.
-/

public section

namespace ContinuousLinearMap

section Algebra

variable (R M₁ M₂ : Type*) [CommSemiring R]
  [TopologicalSpace M₁] [AddCommGroup M₁] [Module R M₁] [IsTopologicalAddGroup M₁]
  [ContinuousConstSMul R M₁]
  [TopologicalSpace M₂] [AddCommGroup M₂] [Module R M₂] [IsTopologicalAddGroup M₂]
  [ContinuousConstSMul R M₂]

/-- `ContinuousLinearMap.prodMap` as a homomorphism of algebras. -/
def prodMapAlgHom : (M₁ →L[R] M₁) × (M₂ →L[R] M₂) →ₐ[R] (M₁ × M₂ →L[R] M₁ × M₂) where
  toFun p := p.1.prodMap p.2
  map_one' := by ext <;> simp
  map_mul' _ _ := by ext <;> simp
  map_zero' := by ext <;> simp
  map_add' _ _ := by ext <;> simp
  commutes' _ := by ext <;> simp

variable {R M₁ M₂}

@[simp]
theorem prodMapAlgHom_apply (p : (M₁ →L[R] M₁) × (M₂ →L[R] M₂)) :
    prodMapAlgHom R M₁ M₂ p = p.1.prodMap p.2 := (rfl)

end Algebra

/-- The homomorphism `(f, g) ↦ f.prodMap g` is continuous for the topologies of uniform convergence
on bounded sets, in particular for the operator norms on normed spaces. -/
@[fun_prop]
theorem continuous_prodMapAlgHom {𝕜 E F : Type*} [NormedField 𝕜]
    [TopologicalSpace E] [AddCommGroup E] [Module 𝕜 E] [IsTopologicalAddGroup E]
    [ContinuousConstSMul 𝕜 E]
    [TopologicalSpace F] [AddCommGroup F] [Module 𝕜 F] [IsTopologicalAddGroup F]
    [ContinuousConstSMul 𝕜 F] : Continuous (prodMapAlgHom 𝕜 E F) := by
  have h (p : (E →L[𝕜] E) × (F →L[𝕜] F)) : prodMapAlgHom 𝕜 E F p =
      (inl 𝕜 E F).comp (p.1.comp (fst 𝕜 E F)) + (inr 𝕜 E F).comp (p.2.comp (snd 𝕜 E F)) := by
    ext <;> simp
  rw [funext h]
  exact (((inl 𝕜 E F).postcomp (E × F)).continuous.comp
      (((fst 𝕜 E F).precomp E).continuous.comp continuous_fst)).add
    (((inr 𝕜 E F).postcomp (E × F)).continuous.comp
      (((snd 𝕜 E F).precomp F).continuous.comp continuous_snd))

end ContinuousLinearMap
