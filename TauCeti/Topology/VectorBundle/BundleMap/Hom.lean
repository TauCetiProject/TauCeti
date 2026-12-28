/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.VectorBundle.Hom
public import TauCeti.Topology.VectorBundle.BundleMap

/-!
# Continuous sections of `Hom(E, E')` as bundle maps

A continuous section `A` of the bundle `Hom(E, E')` of continuous linear maps between two vector
bundles over the same base is a bundle map over the identity which is continuous in charts
(`TauCeti.isContinuousBundleMap_id_of_continuous_hom`).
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

end TauCeti
