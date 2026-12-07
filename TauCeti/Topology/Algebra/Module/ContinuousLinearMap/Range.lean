/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Operator.Banach
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.PiProd
public import Mathlib.Topology.Algebra.Module.Equiv.Submodule
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Restrict
public import Mathlib.Topology.UniformSpace.CompleteSeparated
public import TauCeti.Topology.Algebra.Module.Submodule

/-!
# Restricting operators to a range

Equality after restriction to the range of a continuous linear map is equivalent to equality
after precomposition with that map. This identifies derivatives on parametrized tangent planes.

The range of a product `f × g` of continuous linear maps is the product of their ranges, as
topological modules (`ContinuousLinearMap.rangeProdMapEquiv`).

A continuous linear map whose range is a complete submodule of a separated uniform space has closed
range (`ContinuousLinearMap.isClosed_range_of_range_eq`). If moreover the map is injective,
defined on a Banach space and the submodule is complete, it is an isomorphism onto that submodule
(`ContinuousLinearMap.equivOfRangeEq`).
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

/-- A continuous linear map whose range is a complete submodule `S` of a separated uniform space
has closed range. -/
theorem isClosed_range_of_range_eq {R₁ R₂ E G : Type*} [Semiring R₁] [Semiring R₂]
    {σ₁₂ : R₁ →+* R₂} [RingHomSurjective σ₁₂] [TopologicalSpace E] [AddCommMonoid E]
    [Module R₁ E] [UniformSpace G] [T0Space G] [AddCommMonoid G] [Module R₂ G]
    {T : E →SL[σ₁₂] G} {S : Submodule R₂ G} [CompleteSpace S]
    (h : LinearMap.range (T : E →ₛₗ[σ₁₂] G) = S) : IsClosed (Set.range T) := by
  rw [← coe_coe, ← LinearMap.coe_range, h]
  exact (completeSpace_coe_iff_isComplete.1 inferInstance).isClosed

section equivOfRangeEq

variable {𝕜 𝕜' E G : Type*} [NontriviallyNormedField 𝕜] [NontriviallyNormedField 𝕜']
  {σ : 𝕜 →+* 𝕜'} {σ' : 𝕜' →+* 𝕜} [RingHomInvPair σ σ'] [RingHomInvPair σ' σ]
  [RingHomIsometric σ] [RingHomIsometric σ']
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup G] [NormedSpace 𝕜' G] {T : E →SL[σ] G}
  {S : Submodule 𝕜' G} [CompleteSpace S]

/-- An injective continuous linear map `T` from a Banach space whose range is a complete submodule
`S` of a normed space, as an isomorphism onto `S` (by the open mapping theorem). Unlike
`ContinuousLinearMap.equivRange`, this needs no completeness of `G`. -/
noncomputable def equivOfRangeEq (hT : Function.Injective T)
    (h : LinearMap.range (T : E →ₛₗ[σ] G) = S) : E ≃SL[σ] S :=
  ((LinearEquiv.ofInjective (T : E →ₛₗ[σ] G) hT).trans
    (LinearEquiv.ofEq _ _ h)).toContinuousLinearEquivOfContinuous
      (T.continuous.subtype_mk fun x ↦ h ▸ LinearMap.mem_range_self (T : E →ₛₗ[σ] G) x)

/-- `equivOfRangeEq hT h` sends `x` to `T x`. -/
@[simp]
theorem coe_equivOfRangeEq_apply (hT : Function.Injective T)
    (h : LinearMap.range (T : E →ₛₗ[σ] G) = S) (x : E) : (equivOfRangeEq hT h x : G) = T x :=
  (rfl)

end equivOfRangeEq

section Prod

variable {R M₁ M₂ N₁ N₂ : Type*} [Semiring R]
  [TopologicalSpace M₁] [AddCommMonoid M₁] [Module R M₁]
  [TopologicalSpace M₂] [AddCommMonoid M₂] [Module R M₂]
  [TopologicalSpace N₁] [AddCommMonoid N₁] [Module R N₁]
  [TopologicalSpace N₂] [AddCommMonoid N₂] [Module R N₂]

/-- The range of the product `f × g` of two continuous linear maps is the product of their
ranges. -/
def rangeProdMapEquiv (f : M₁ →L[R] N₁) (g : M₂ →L[R] N₂) :
    (f.prodMap g).range ≃L[R] f.range × g.range :=
  (ContinuousLinearEquiv.ofEq _ _ (by rw [coe_prodMap, LinearMap.range_prodMap])).trans
    (Submodule.prodContEquiv f.range g.range)

-- The three lemmas below are not `simp` lemmas: their left-hand sides mention the range of
-- `f.prodMap g`, which `simp` rewrites through `ContinuousLinearMap.coe_prodMap`.

/-- The first component of `rangeProdMapEquiv f g x` is the first coordinate of `x`. -/
theorem coe_rangeProdMapEquiv_apply_fst (f : M₁ →L[R] N₁) (g : M₂ →L[R] N₂)
    (x : (f.prodMap g).range) : ((rangeProdMapEquiv f g x).1 : N₁) = (x : N₁ × N₂).1 :=
  Submodule.coe_prodContEquiv_apply_fst _ _ _

/-- The second component of `rangeProdMapEquiv f g x` is the second coordinate of `x`. -/
theorem coe_rangeProdMapEquiv_apply_snd (f : M₁ →L[R] N₁) (g : M₂ →L[R] N₂)
    (x : (f.prodMap g).range) : ((rangeProdMapEquiv f g x).2 : N₂) = (x : N₁ × N₂).2 :=
  Submodule.coe_prodContEquiv_apply_snd _ _ _

/-- The inverse of `rangeProdMapEquiv f g` pairs the two components. -/
theorem coe_rangeProdMapEquiv_symm_apply (f : M₁ →L[R] N₁) (g : M₂ →L[R] N₂)
    (x : f.range × g.range) :
    ((rangeProdMapEquiv f g).symm x : N₁ × N₂) = ((x.1 : N₁), (x.2 : N₂)) :=
  Submodule.coe_prodContEquiv_symm_apply _ _ _

end Prod

end ContinuousLinearMap
