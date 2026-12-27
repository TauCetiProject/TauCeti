/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Basic
import Mathlib.Topology.Algebra.IsUniformGroup.Constructions
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Extend

/-!
# Extension of linear maps by continuity

Mathlib's `ContinuousLinearMap.extend` extends a continuous linear map along a uniform inducing
linear map with dense range. This file gives the form in which the source needs no topology: a
semilinear map `f : V → F` into a complete Hausdorff module extends along a linear map `e : V → E`
with dense range to a unique continuous semilinear map, if `f v` tends to zero as `e v` does
(`LinearMap.existsUnique_continuousLinearMap_extension`).
-/

public section

open Filter Topology

namespace LinearMap

variable {R S V E F : Type*} [Semiring R] [Semiring S] {σ : R →+* S}
  [AddCommGroup V] [Module R V] [AddCommGroup E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [Module R E] [ContinuousConstSMul R E]
  [AddCommGroup F] [UniformSpace F] [IsUniformAddGroup F] [Module S F] [ContinuousConstSMul S F]
  [CompleteSpace F] [T2Space F]

/-- **Extension by continuity along a linear map with dense range.** Let `e : V → E` be a linear map
with dense range, and `f : V → F` a semilinear map into a complete Hausdorff module such that `f v`
tends to zero as `e v` does. Then there is a unique continuous semilinear map `g : E → F` with
`g (e v) = f v` for every `v`. -/
theorem existsUnique_continuousLinearMap_extension (f : V →ₛₗ[σ] F) (e : V →ₗ[R] E)
    (he : DenseRange e) (hf : Tendsto f (comap e (𝓝 0)) (𝓝 0)) :
    ∃! g : E →SL[σ] F, ∀ v, g (e v) = f v := by
  let : UniformSpace E := IsTopologicalAddGroup.rightUniformSpace E
  have : IsUniformAddGroup E := isUniformAddGroup_of_addCommGroup
  -- Give `V` the uniform structure induced from `E`, for which `f` is continuous.
  let : UniformSpace V := .comap e inferInstance
  have : IsUniformAddGroup V := .comap e
  have hfc : Continuous f :=
    continuous_of_tendsto_nhds_zero f <| by rwa [nhds_induced, map_zero]
  let e' : V →L[R] E := ⟨e, continuous_induced_dom⟩
  let f' : V →SL[σ] F := ⟨f, hfc⟩
  refine ⟨f'.extend e', f'.extend_eq (e := e') he ⟨rfl⟩, fun g hg ↦ ?_⟩
  exact (f'.extend_unique (e := e') he ⟨rfl⟩ g (ContinuousLinearMap.ext hg)).symm

end LinearMap
