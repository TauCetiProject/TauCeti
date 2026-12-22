/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.VectorBundle.Pullback

/-!
# Continuity of hom sections between pullback bundles

A field `A x : V (f x) →L W (f x)` of linear maps along a continuous map `f` is at the same time a
section of the hom bundle between the pullbacks `f *ᵖ V` and `f *ᵖ W`, and a map into the hom
bundle between `V` and `W` lying over `f`. The two readings have the same continuity
(`Bundle.Pullback.continuousAt_hom_section_iff`, with the global form
`Bundle.Pullback.continuous_hom_section_iff`): the hom coordinates between the pullbacks are the
original hom coordinates at the image points
(`Bundle.Pullback.eventually_inCoordinates_pullback_eq`). For instance, a continuous section `J` of
the endomorphism bundle of `V` pulls back to the continuous section `x ↦ J (f x)` of the
endomorphism bundle of `f *ᵖ V`. This is the topological counterpart of
`Bundle.Pullback.contMDiffAt_hom_section_iff`.
-/

public section

open Bundle Filter
open scoped Topology

namespace Bundle.Pullback

variable {𝕜 B X F G K : Type*} [NontriviallyNormedField 𝕜]
  [TopologicalSpace B] [TopologicalSpace X]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedAddCommGroup G] [NormedSpace 𝕜 G]
  {V W : B → Type*}
  [∀ b, AddCommGroup (V b)] [∀ b, Module 𝕜 (V b)] [∀ b, TopologicalSpace (V b)]
  [∀ b, AddCommGroup (W b)] [∀ b, Module 𝕜 (W b)] [∀ b, TopologicalSpace (W b)]
  [∀ b, IsTopologicalAddGroup (W b)] [∀ b, ContinuousSMul 𝕜 (W b)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle 𝕜 F V]
  [TopologicalSpace (TotalSpace G W)] [FiberBundle G W] [VectorBundle 𝕜 G W]
  [FunLike K X B] [ContinuousMapClass K X B]

omit [∀ b, IsTopologicalAddGroup (W b)] [∀ b, ContinuousSMul 𝕜 (W b)] in
/-- Near each point `x₀`, the hom coordinates between the pullbacks along `f` are the original hom
coordinates at the image points. -/
theorem eventually_inCoordinates_pullback_eq (f : K) (x₀ : X) :
    ∀ᶠ y in 𝓝 x₀, ∀ ℓ : V (f y) →L[𝕜] W (f y),
      ContinuousLinearMap.inCoordinates F ((f : X → B) *ᵖ V) G ((f : X → B) *ᵖ W) x₀ y x₀ y ℓ =
        ContinuousLinearMap.inCoordinates F V G W (f x₀) (f y) (f x₀) (f y) ℓ := by
  have hf : ContinuousAt f x₀ := (map_continuous f).continuousAt
  filter_upwards [hf.preimage_mem_nhds
      ((trivializationAt F V (f x₀)).open_baseSet.mem_nhds
        (FiberBundle.mem_baseSet_trivializationAt F V (f x₀))),
    hf.preimage_mem_nhds
      ((trivializationAt G W (f x₀)).open_baseSet.mem_nhds
        (FiberBundle.mem_baseSet_trivializationAt G W (f x₀)))] with y hyV hyW ℓ
  exact ContinuousLinearMap.inCoordinates_pullback_of_mem f f x₀ y ℓ hyV hyW

/-- A section of the hom bundle between two pullbacks along `f` is continuous at a point exactly
when its field of maps along `f` is continuous there in the original hom bundle. -/
theorem continuousAt_hom_section_iff (f : K) {x : X} (A : ∀ x, V (f x) →L[𝕜] W (f x)) :
    ContinuousAt
        (fun x ↦ TotalSpace.mk' (F →L[𝕜] G)
          (E := fun x ↦ ((f : X → B) *ᵖ V) x →L[𝕜] ((f : X → B) *ᵖ W) x) x (A x)) x ↔
      ContinuousAt
        (fun x ↦ TotalSpace.mk' (F →L[𝕜] G) (E := fun b ↦ V b →L[𝕜] W b) (f x) (A x)) x := by
  have heq :
      (fun y ↦ ContinuousLinearMap.inCoordinates F ((f : X → B) *ᵖ V)
        G ((f : X → B) *ᵖ W) x y x y (A y)) =ᶠ[𝓝 x]
      (fun y ↦ ContinuousLinearMap.inCoordinates F V G W (f x) (f y) (f x) (f y) (A y)) :=
    (eventually_inCoordinates_pullback_eq f x).mono fun y h ↦ h (A y)
  rw [continuousAt_hom_bundle, continuousAt_hom_bundle]
  exact ⟨fun h ↦ ⟨(map_continuous f).continuousAt, h.2.congr heq⟩,
    fun h ↦ ⟨continuousAt_id, h.2.congr heq.symm⟩⟩

/-- A section of the hom bundle between two pullbacks along `f` is continuous exactly when its
field of maps along `f` is continuous in the original hom bundle. -/
theorem continuous_hom_section_iff (f : K) (A : ∀ x, V (f x) →L[𝕜] W (f x)) :
    Continuous
        (fun x ↦ TotalSpace.mk' (F →L[𝕜] G)
          (E := fun x ↦ ((f : X → B) *ᵖ V) x →L[𝕜] ((f : X → B) *ᵖ W) x) x (A x)) ↔
      Continuous
        (fun x ↦ TotalSpace.mk' (F →L[𝕜] G) (E := fun b ↦ V b →L[𝕜] W b) (f x) (A x)) := by
  simp only [continuous_iff_continuousAt]
  exact forall_congr' fun x ↦ continuousAt_hom_section_iff f A

end Bundle.Pullback
