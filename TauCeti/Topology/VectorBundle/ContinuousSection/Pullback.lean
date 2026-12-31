/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.ContinuousMap.Algebra
public import TauCeti.Topology.VectorBundle.ContinuousSection
public import TauCeti.Topology.VectorBundle.Pullback
import TauCeti.Topology.FiberBundle.Pullback

/-!
# Pullback of continuous sections

Let `E` be a vector bundle over `B`. A continuous section `s` of `E` pulls back along a continuous
map `f : B' → B` to the continuous section `y ↦ s (f y)` of `f *ᵖ E`. This is semilinear along
precomposition with `f`, the ring homomorphism `C(B, 𝕜) → C(B', 𝕜)`
(`TauCeti.ContinuousSection.pullback`). For a homeomorphism it is an isomorphism, semilinear along
the isomorphism `C(B, 𝕜) ≃ C(B', 𝕜)` (`TauCeti.ContinuousSection.pullbackEquiv`), so the module of
sections of a bundle depends on the base only up to homeomorphism.

## Main definitions

* `TauCeti.ContinuousSection.pullback`: pullback of continuous sections along a continuous map.
* `TauCeti.ContinuousSection.pullbackEquiv`: pullback along a homeomorphism, as a semilinear
  equivalence.
-/

public section

noncomputable section

open Bundle

namespace TauCeti.ContinuousSection

variable {𝕜 B B' F : Type*} [NontriviallyNormedField 𝕜] [TopologicalSpace B] [TopologicalSpace B']
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] {E : B → Type*} [TopologicalSpace (TotalSpace F E)]
  [∀ x, NormedAddCommGroup (E x)] [∀ x, NormedSpace 𝕜 (E x)] [FiberBundle F E]
  [VectorBundle 𝕜 F E]

/-- **Pullback of continuous sections** along a continuous map `f : B' → B`, semilinear along
precomposition with `f`. -/
def pullback (f : C(B', B)) : ContinuousSection 𝕜 F E →ₛₗ[
    (ContinuousMap.compRightAlgHom 𝕜 𝕜 f : C(B, 𝕜) →+* C(B', 𝕜))]
      ContinuousSection 𝕜 F (f *ᵖ E) where
  toFun s := .mk 𝕜 (sectionPullback f s) <| by
    simpa only [sectionPullback_apply] using
      Pullback.continuous_section_comp s.continuous f.continuous
  -- The fibre of `f *ᵖ E` over `y` is the fibre `E (f y)` with its own operations.
  map_add' s t := ext fun y ↦ by
    simp only [add_apply _ _ y, coe_mk, sectionPullback_apply]
    exact add_apply s t (f y)
  map_smul' g s := ext fun y ↦ by
    simp only [continuousMap_smul_apply _ _ y, coe_mk, sectionPullback_apply]
    exact continuousMap_smul_apply g s (f y)

/-- The pullback of `s` along `f` has the value `s (f y)` at `y`. -/
@[simp]
theorem pullback_apply (f : C(B', B)) (s : ContinuousSection 𝕜 F E) (y : B') :
    pullback f s y = s (f y) := by
  rw [pullback, LinearMap.coe_mk, AddHom.coe_mk, coe_mk, sectionPullback_apply]

/-- Pullback along a surjective map is injective: a section of `E` is determined by its values. -/
theorem pullback_injective {f : C(B', B)} (hf : Function.Surjective f) :
    Function.Injective (pullback f : ContinuousSection 𝕜 F E → ContinuousSection 𝕜 F (f *ᵖ E)) :=
  fun s t h ↦ ext <| hf.forall.2 fun y ↦ by
    rw [← pullback_apply, h, pullback_apply]

/-- Along a homeomorphism, every continuous section of the pullback of `E` is pulled back from a
unique continuous section of `E`. -/
theorem pullback_bijective (f : B' ≃ₜ B) : Function.Bijective
    (pullback f.toContinuousMap :
      ContinuousSection 𝕜 F E → ContinuousSection 𝕜 F (f.toContinuousMap *ᵖ E)) := by
  refine ⟨pullback_injective f.surjective, fun t ↦ ?_⟩
  -- The fibre of `f.toContinuousMap *ᵖ E` over `y` is `E (f y)` by definition, so `t` is a family
  -- of elements of these. The types of its values depend on `f y`, so this is not a rewriting step.
  let s : ∀ b, E b := f.toEquiv.piCongrLeft E t
  have hs (y : B') : s (f y) = t y := f.toEquiv.piCongrLeft_apply_apply E t y
  have hc : Continuous fun b ↦ TotalSpace.mk' F b (s b) := by
    rw [← f.comp_continuous_iff']
    refine ((Pullback.continuous_lift F E f.toContinuousMap).comp t.continuous).congr fun y ↦ ?_
    exact congrArg (TotalSpace.mk' F (f y)) (hs y).symm
  exact ⟨.mk 𝕜 s hc, ext fun y ↦ by rw [pullback_apply, coe_mk]; exact hs y⟩

attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm

/-- **Pullback of continuous sections along a homeomorphism** `f : B' ≃ₜ B` is an isomorphism of
modules, semilinear along the isomorphism `C(B, 𝕜) ≃ C(B', 𝕜)` given by precomposition with `f`. -/
def pullbackEquiv (f : B' ≃ₜ B) : ContinuousSection 𝕜 F E ≃ₛₗ[
    ((f.compRightAlgEquiv 𝕜 𝕜).toRingEquiv : C(B, 𝕜) →+* C(B', 𝕜))]
      ContinuousSection 𝕜 F (f.toContinuousMap *ᵖ E) :=
  .ofBijective
    { toFun := pullback f.toContinuousMap
      map_add' := map_add _
      map_smul' := fun g s ↦ by
        rw [map_smulₛₗ]
        congr 1
        ext
        simp }
    (pullback_bijective f)

-- Not `@[simp]`: `simp` would first rewrite the coercions of `f` inside the type of
-- `pullbackEquiv f`.
/-- Pullback along a homeomorphism `f` sends `s` to the section with value `s (f y)` at `y`. -/
theorem pullbackEquiv_apply_apply (f : B' ≃ₜ B) (s : ContinuousSection 𝕜 F E) (y : B') :
    pullbackEquiv f s y = s (f y) := by
  rw [pullbackEquiv, LinearEquiv.ofBijective_apply, LinearMap.coe_mk, AddHom.coe_mk]
  -- `f.toContinuousMap y` is `f y` by definition. It cannot be rewritten, since the fibre over `y`
  -- depends on it.
  exact pullback_apply f.toContinuousMap s y

/-- The inverse of pullback along a homeomorphism `f` sends `t` to the section with value `t y` at
`f y`. -/
theorem pullbackEquiv_symm_apply_apply (f : B' ≃ₜ B)
    (t : ContinuousSection 𝕜 F (f.toContinuousMap *ᵖ E)) (y : B') :
    (pullbackEquiv f).symm t (f y) = t y := by
  rw [← pullbackEquiv_apply_apply, LinearEquiv.apply_symm_apply]

end TauCeti.ContinuousSection
