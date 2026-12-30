/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.VectorBundle.HomotopyInvariance
import TauCeti.Topology.FiberBundle.Pullback

/-!
# Frames of vector bundles along homotopic maps

A frame of a vector bundle `E` over `Y` with model fibre `F` along a map `f : X → Y` is a family of
linear isomorphisms `φ x : F ≃ E (f x)` which is continuous into the total space, that is, a
trivialization of the pullback of `E` along `f`. For `X` a paracompact R₁ space, by homotopy
invariance the pullbacks along homotopic maps are isomorphic, so a frame along one of them gives a
frame along the other (`ContinuousMap.Homotopic.exists_continuous_frame`).

## References

* A. Hatcher, *Vector Bundles and K-Theory*, Section 1.2, Theorem 1.6 (homotopy invariance).
-/

public section

open Bundle Topology

/-- **Frames along homotopic maps.** Let `E` be a vector bundle over `Y` with Banach model fibre
`F`, and `f₀ f₁ : X → Y` homotopic maps from a paracompact R₁ space. If `E` has a continuous frame
along `f₀`, it has one along `f₁`. -/
theorem ContinuousMap.Homotopic.exists_continuous_frame {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    [NormedAlgebra ℝ 𝕜] {X : Type*} [TopologicalSpace X] [R1Space X] [ParacompactSpace X]
    {Y : Type*} [TopologicalSpace Y] {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    [CompleteSpace F] {E : Y → Type*} [∀ y, AddCommGroup (E y)] [∀ y, Module 𝕜 (E y)]
    [∀ y, TopologicalSpace (E y)] [TopologicalSpace (TotalSpace F E)] [FiberBundle F E]
    [VectorBundle 𝕜 F E] [∀ y, IsTopologicalAddGroup (E y)] [∀ y, ContinuousSMul 𝕜 (E y)]
    {f₀ f₁ : C(X, Y)} (h : f₀.Homotopic f₁) {φ : ∀ x, F ≃L[𝕜] E (f₀ x)}
    (hφ : Continuous fun q : X × F ↦ TotalSpace.mk' F (f₀ q.1) (φ q.1 q.2)) :
    ∃ ψ : ∀ x, F ≃L[𝕜] E (f₁ x),
      Continuous fun q : X × F ↦ TotalSpace.mk' F (f₁ q.1) (ψ q.1 q.2) := by
  obtain ⟨Φ, hΦ, -⟩ := h.exists_continuousLinearEquiv_pullback (𝕜 := 𝕜) (F := F) (E := E)
  refine ⟨fun x ↦ (φ x).trans (Φ x), ?_⟩
  have hφ' : Continuous fun q : X × F ↦
      TotalSpace.mk' F (E := (f₀ : X → Y) *ᵖ E) q.1 (φ q.1 q.2) :=
    Pullback.continuous_iff.2 ⟨continuous_fst, hφ⟩
  exact ((Pullback.continuous_lift F E (f₁ : X → Y)).comp (hΦ.comp hφ')).congr fun q ↦ by
    simp only [Function.comp_apply, Pullback.lift_mk, ContinuousLinearEquiv.trans_apply]
