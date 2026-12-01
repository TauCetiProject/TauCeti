/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.PiProd
public import Mathlib.Topology.Algebra.Module.Equiv.Basic
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Restrict

/-!
# Restricting operators to a range

Equality after restriction to the range of a continuous linear map is equivalent to equality
after precomposition with that map. This identifies derivatives on parametrized tangent planes.

The range of a product `f × g` of continuous linear maps is the product of their ranges, as
topological modules (`ContinuousLinearMap.rangeProdMapEquiv`).
-/

public section

namespace ContinuousLinearMap

/-- Two operators agree on the range of `T` exactly when their composites with `T` agree. -/
theorem comp_subtypeL_range_eq_iff
    {R₁ R₂ R₃ E G F : Type*} [Semiring R₁] [Semiring R₂] [Semiring R₃]
    {σ₁₂ : R₁ →+* R₂} {σ₂₃ : R₂ →+* R₃} {σ₁₃ : R₁ →+* R₃}
    [RingHomSurjective σ₁₂] [RingHomCompTriple σ₁₂ σ₂₃ σ₁₃]
    [TopologicalSpace E] [AddCommMonoid E] [Module R₁ E]
    [TopologicalSpace G] [AddCommMonoid G] [Module R₂ G]
    [TopologicalSpace F] [AddCommMonoid F] [Module R₃ F]
    (T : E →SL[σ₁₂] G) (M₁ M₂ : G →SL[σ₂₃] F) :
    M₁.comp T.range.subtypeL = M₂.comp T.range.subtypeL ↔ M₁.comp T = M₂.comp T := by
  constructor
  · intro h
    simpa only [comp_assoc, subtypeL_comp_codRestrict] using congrArg (·.comp T.rangeRestrict) h
  · intro h
    ext v
    obtain ⟨x, hx⟩ := LinearMap.mem_range.mp v.property
    rw [coe_coe] at hx
    simpa only [comp_apply, Submodule.subtypeL_apply, ← hx] using congrArg (· x) h

section Prod

variable {R M₁ M₂ N₁ N₂ : Type*} [Semiring R]
  [TopologicalSpace M₁] [AddCommMonoid M₁] [Module R M₁]
  [TopologicalSpace M₂] [AddCommMonoid M₂] [Module R M₂]
  [TopologicalSpace N₁] [AddCommMonoid N₁] [Module R N₁]
  [TopologicalSpace N₂] [AddCommMonoid N₂] [Module R N₂]

/-- The range of the product `f × g` of two continuous linear maps is the product of their
ranges. -/
def rangeProdMapEquiv (f : M₁ →L[R] N₁) (g : M₂ →L[R] N₂) :
    (f.prodMap g).range ≃L[R] f.range × g.range where
  toLinearEquiv := (LinearEquiv.ofEq _ _ (by rw [coe_prodMap, LinearMap.range_prodMap])).trans
    (Submodule.prodEquiv _ _)
  continuous_toFun := ((continuous_fst.comp continuous_subtypeVal).subtype_mk _).prodMk
    ((continuous_snd.comp continuous_subtypeVal).subtype_mk _)
  continuous_invFun := ((continuous_subtypeVal.comp continuous_fst).prodMk
    (continuous_subtypeVal.comp continuous_snd)).subtype_mk _

-- The three lemmas below are not `simp` lemmas: their left-hand sides mention the range of
-- `f.prodMap g`, which `simp` rewrites through `ContinuousLinearMap.coe_prodMap`.

/-- The first component of `rangeProdMapEquiv f g x` is the first coordinate of `x`. -/
theorem coe_rangeProdMapEquiv_apply_fst (f : M₁ →L[R] N₁) (g : M₂ →L[R] N₂)
    (x : (f.prodMap g).range) : ((rangeProdMapEquiv f g x).1 : N₁) = (x : N₁ × N₂).1 :=
  (rfl)

/-- The second component of `rangeProdMapEquiv f g x` is the second coordinate of `x`. -/
theorem coe_rangeProdMapEquiv_apply_snd (f : M₁ →L[R] N₁) (g : M₂ →L[R] N₂)
    (x : (f.prodMap g).range) : ((rangeProdMapEquiv f g x).2 : N₂) = (x : N₁ × N₂).2 :=
  (rfl)

/-- The inverse of `rangeProdMapEquiv f g` pairs the two components. -/
theorem coe_rangeProdMapEquiv_symm_apply (f : M₁ →L[R] N₁) (g : M₂ →L[R] N₂)
    (x : f.range × g.range) :
    ((rangeProdMapEquiv f g).symm x : N₁ × N₂) = ((x.1 : N₁), (x.2 : N₂)) :=
  (rfl)

end Prod

end ContinuousLinearMap
