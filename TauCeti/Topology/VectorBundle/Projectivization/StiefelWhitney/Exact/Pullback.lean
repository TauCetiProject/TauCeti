/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.BaseChange
public import TauCeti.AlgebraicTopology.Cohomology.IntegralCup.ULift
public import TauCeti.Topology.VectorBundle.Orientation.Complex.FirstChernClass
public import TauCeti.Topology.VectorBundle.Projectivization.StiefelWhitney.Exact
public import TauCeti.Topology.VectorBundle.Pullback
import TauCeti.Topology.VectorBundle.Projectivization.Realification.FiberMetric
import TauCeti.Topology.VectorBundle.Riemannian.Existence

/-!
# The second Stiefel–Whitney class of an extension by a complex bundle, along a map

Let `f : Z → X` be a continuous map of compact spaces, `V₁` a real vector bundle and `L` a complex
vector bundle over `X`, and `0 → V₀ → f^* V₁ → f^* L → 0` an exact sequence of real vector bundles
over `Z`. Then `f^* w₂(V₁) = w₂(V₀) + f^* c₁(L) mod 2`
(`TauCeti.singularCohomologyMap_stiefelWhitneyClass_withFiberMetric_two_eq_add_of_exact`), where the
Stiefel–Whitney classes are computed with any continuous Riemannian metrics. For an immersion `f`
with normal bundle `f^* L`, this is the reduction modulo two of the adjunction formula.

## References

* J. W. Milnor and J. D. Stasheff, *Characteristic Classes*, Annals of Mathematics Studies 76,
  Princeton University Press, 1974, Section 4 and Problem 14-B.
-/

public section

noncomputable section

open Bundle Module Function
open scoped EuclideanSpace

namespace TauCeti

variable {X Z : Type} [TopologicalSpace X] [CompactSpace X] [TopologicalSpace Z] [CompactSpace Z]
  [T2Space Z]
  {F₀ F₁ F₂ : Type} [NormedAddCommGroup F₀] [NormedSpace ℝ F₀] [FiniteDimensional ℝ F₀]
  [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [FiniteDimensional ℝ F₁]
  [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [NormedSpace ℂ F₂] [FiniteDimensional ℂ F₂]
  [FiniteDimensional ℝ F₂]
  {V₀ : Z → Type} [TopologicalSpace (TotalSpace F₀ V₀)] [∀ x, TopologicalSpace (V₀ x)]
  [∀ x, AddCommGroup (V₀ x)] [∀ x, Module ℝ (V₀ x)] [FiberBundle F₀ V₀] [VectorBundle ℝ F₀ V₀]
  {V₁ : X → Type} [TopologicalSpace (TotalSpace F₁ V₁)] [∀ x, TopologicalSpace (V₁ x)]
  [∀ x, AddCommGroup (V₁ x)] [∀ x, Module ℝ (V₁ x)] [FiberBundle F₁ V₁] [VectorBundle ℝ F₁ V₁]
  {L : X → Type} [TopologicalSpace (TotalSpace F₂ L)] [∀ x, AddCommGroup (L x)]
  [∀ x, Module ℝ (L x)] [∀ x, Module ℂ (L x)] [∀ x, IsScalarTower ℝ ℂ (L x)]
  [∀ x, TopologicalSpace (L x)] [FiberBundle F₂ L] [VectorBundle ℂ F₂ L] [VectorBundle ℝ F₂ L]

/-- **The second Stiefel–Whitney class of an extension by a complex bundle, along a map.** If
`0 → V₀ → f^* V₁ → f^* L → 0` is an exact sequence of real vector bundles over `Z` and `L` is the
real bundle underlying a complex one, then `f^* w₂(V₁) = w₂(V₀) + f^* c₁(L) mod 2`, with `w₂(V₀)`
and `w₂(V₁)` computed with any continuous Riemannian metrics `h` and `g`. -/
theorem singularCohomologyMap_stiefelWhitneyClass_withFiberMetric_two_eq_add_of_exact
    (g : ContinuousRiemannianMetric F₁ V₁) (h : ContinuousRiemannianMetric F₀ V₀) {f : C(Z, X)}
    {φ : ∀ z, V₀ z →L[ℝ] V₁ (f z)} {ψ : ∀ z, V₁ (f z) →L[ℝ] L (f z)}
    (hφ : Continuous fun p : TotalSpace F₀ V₀ ↦ TotalSpace.mk' F₁ (f p.proj) (φ p.proj p.snd))
    (hψ : Continuous fun p : TotalSpace F₁ ((f : Z → X) *ᵖ V₁) ↦
      TotalSpace.mk' F₂ (f p.proj) (ψ p.proj p.snd))
    (hinj : ∀ z, Injective (φ z)) (hsurj : ∀ z, Surjective (ψ z))
    (hex : ∀ z, (φ z).range = (ψ z).ker) :
    TopCat.singularCohomologyMap (TopCat.ofHom f) 2
        (stiefelWhitneyClass F₁ (WithFiberMetric g) (EuclideanSpace ℝ (Fin (finrank ℝ F₁))) 2) =
      stiefelWhitneyClass F₀ (WithFiberMetric h) (EuclideanSpace ℝ (Fin (finrank ℝ F₀))) 2 +
        (TopCat.of Z).singularCohomologyRingCoefficientMap (Int.castRingHom (ZMod 2)) 2
          ((TopCat.of Z).uliftIntegralCohomologyEquiv 2
            (TopCat.singularCohomologyMap (TopCat.ofHom f) 2 (firstChernClass F₂ L))) := by
  have (x : X) : IsTopologicalAddGroup (L x) := VectorBundle.isTopologicalAddGroup ℝ F₂ L x
  have (x : X) : ContinuousSMul ℝ (L x) := VectorBundle.continuousSMul ℝ F₂ L x
  have (x : X) : IsTopologicalAddGroup (V₁ x) := VectorBundle.isTopologicalAddGroup ℝ F₁ V₁ x
  have (x : X) : ContinuousSMul ℝ (V₁ x) := VectorBundle.continuousSMul ℝ F₁ V₁ x
  -- The scalar multiplication on a pullback fibre is named explicitly: elaborating
  -- `ContinuousConstSMul ℝ ((f *ᵖ V₁) z)` directly selects `Bundle.Pullback.instSMul` instead of
  -- the scalar multiplication of the module structure.
  obtain ⟨gT⟩ := @nonempty_continuousRiemannianMetric Z _ F₁ _ _ ((f : Z → X) *ᵖ V₁) _ _ _ _ _ _
    (fun z ↦ (VectorBundle.continuousSMul ℝ F₁ ((f : Z → X) *ᵖ V₁) z).continuousConstSMul) _ _ _
  obtain ⟨gN⟩ := @nonempty_continuousRiemannianMetric Z _ F₂ _ _ ((f : Z → X) *ᵖ L) _ _ _ _ _ _
    (fun z ↦ (VectorBundle.continuousSMul ℝ F₂ ((f : Z → X) *ᵖ L) z).continuousConstSMul) _ _ _
  have hw :=
    stiefelWhitneyClass_withFiberMetric_two_eq_singularCohomologyRingCoefficientMap_firstChernClass
      (F := F₂) (W := EuclideanSpace ℝ (Fin (finrank ℝ F₂))) gN
  have hw₁ := stiefelWhitneyClass_withFiberMetric_two_mul_add_one_eq_zero (F := F₂)
    (W := EuclideanSpace ℝ (Fin (finrank ℝ F₂))) gN 0
  rw [← firstChernClass_pullback, ← hw,
    singularCohomologyMap_stiefelWhitneyClass_withFiberMetric_of_continuousLinearEquiv gT g
      (Φ := fun z ↦ ContinuousLinearEquiv.refl ℝ (V₁ (f z))) (Pullback.continuous_lift F₁ V₁ f) 2]
  refine stiefelWhitneyClass_withFiberMetric_two_eq_add_of_exact gT h gN (φ := φ) (ψ := ψ)
    ?_ ?_ hinj hsurj hex hw₁
  · exact (inducing_pullbackTotalSpaceEmbedding F₁ V₁ f).continuous_iff.2
      ((FiberBundle.continuous_proj F₀ V₀).prodMk hφ)
  · exact (inducing_pullbackTotalSpaceEmbedding F₂ L f).continuous_iff.2
      ((FiberBundle.continuous_proj F₁ ((f : Z → X) *ᵖ V₁)).prodMk hψ)

end TauCeti
