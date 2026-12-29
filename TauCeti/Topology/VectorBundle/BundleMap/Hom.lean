/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.VectorBundle.Hom
public import TauCeti.Topology.VectorBundle.BundleMap
import TauCeti.Topology.VectorBundle.Hom

/-!
# Continuous sections of `Hom(E, E')` as bundle maps

A continuous section `A` of the bundle `Hom(E, E')` of continuous linear maps between two vector
bundles over the same base is a bundle map over the identity which is continuous in charts
(`TauCeti.isContinuousBundleMap_id_of_continuous_hom`). When the field is complete and `E` has
finite rank, the converse holds (`TauCeti.isContinuousBundleMap_id_iff_continuous_hom`), continuity
in charts is also continuity on total spaces (`TauCeti.isContinuousBundleMap_id_iff_continuous`),
and the inverse of a continuous family of isomorphisms of the fibres is again continuous
(`TauCeti.IsContinuousBundleMap.symm`).
-/

public section

open Bundle

namespace TauCeti

variable {𝕜 M F F' : Type*} [NontriviallyNormedField 𝕜] [TopologicalSpace M]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedAddCommGroup F'] [NormedSpace 𝕜 F']
  {E : M → Type*} [TopologicalSpace (TotalSpace F E)] [∀ x, NormedAddCommGroup (E x)]
  [∀ x, NormedSpace 𝕜 (E x)] [FiberBundle F E] [VectorBundle 𝕜 F E]
  {E' : M → Type*} [TopologicalSpace (TotalSpace F' E')] [∀ x, NormedAddCommGroup (E' x)]
  [∀ x, NormedSpace 𝕜 (E' x)] [FiberBundle F' E'] [VectorBundle 𝕜 F' E']

/-- A continuous section of `Hom(E, E')`, as a bundle map over the identity, is continuous in
charts. -/
theorem isContinuousBundleMap_id_of_continuous_hom {A : ∀ x, E x →L[𝕜] E' x}
    (hA : Continuous fun x ↦
      TotalSpace.mk' (F →L[𝕜] F') (E := fun x ↦ E x →L[𝕜] E' x) x (A x)) :
    IsContinuousBundleMap 𝕜 F F' id A :=
  isContinuousBundleMap_id_of_continuous
    ((hA.comp (FiberBundle.continuous_proj F E)).clm_bundle_apply
      (v := fun p : TotalSpace F E ↦ p.snd) continuous_id)

section FiniteRank

variable [CompleteSpace 𝕜] [FiniteDimensional 𝕜 F]

/-- Over a complete field and for a source bundle of finite rank, a bundle map over the identity is
continuous in charts if and only if it is a continuous section of the bundle `Hom(E, E')`. -/
theorem isContinuousBundleMap_id_iff_continuous_hom {A : ∀ x, E x →L[𝕜] E' x} :
    IsContinuousBundleMap 𝕜 F F' id A ↔ Continuous fun x ↦
      TotalSpace.mk' (F →L[𝕜] F') (E := fun x ↦ E x →L[𝕜] E' x) x (A x) := by
  refine ⟨fun hA ↦ continuous_iff_continuousAt.2 fun x₀ ↦
    (continuousAt_hom_bundle (RingHom.id 𝕜) _).2 ⟨continuousAt_id, ?_⟩,
    isContinuousBundleMap_id_of_continuous_hom⟩
  -- The coordinates of `A` near `x₀` are its chart expression, a family of linear maps on the
  -- finite-dimensional space `F` which is continuous because it is pointwise continuous.
  exact (continuousOn_clm_apply.2
    (isContinuousBundleMap_iff.1 hA (trivializationAt F E x₀)
      (trivializationAt F' E' x₀))).continuousAt (Filter.inter_mem
      ((trivializationAt F E x₀).open_baseSet.mem_nhds (mem_baseSet_trivializationAt F E x₀))
      ((trivializationAt F' E' x₀).open_baseSet.mem_nhds (mem_baseSet_trivializationAt F' E' x₀)))

/-- Over a complete field and for a source bundle of finite rank, a bundle map over the identity is
continuous in charts if and only if it is continuous on total spaces. -/
theorem isContinuousBundleMap_id_iff_continuous {A : ∀ x, E x →L[𝕜] E' x} :
    IsContinuousBundleMap 𝕜 F F' id A ↔
      Continuous fun z : TotalSpace F E ↦ TotalSpace.mk' F' z.proj (A z.proj z.snd) :=
  isContinuousBundleMap_id_iff_continuous_hom.trans (continuous_hom_bundle_iff A)

/-- Over a complete field and for a source bundle of finite rank, the fibrewise inverse of a bundle
map over the identity consisting of isomorphisms is continuous in charts when the bundle map is. -/
theorem IsContinuousBundleMap.symm {e : ∀ x, E x ≃L[𝕜] E' x}
    (he : IsContinuousBundleMap 𝕜 F F' id fun x ↦ (e x : E x →L[𝕜] E' x)) :
    IsContinuousBundleMap 𝕜 F' F id fun x ↦ ((e x).symm : E' x →L[𝕜] E x) :=
  isContinuousBundleMap_id_of_continuous
    (continuous_bundle_symm e (isContinuousBundleMap_id_iff_continuous.1 he))

end FiniteRank

end TauCeti
