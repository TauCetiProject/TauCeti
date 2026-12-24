/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.LinearTopology
public import Mathlib.Topology.Algebra.LinearMapCompletion
public import Mathlib.Topology.Algebra.Module.Basic

/-!
# Completions of linearly topologized modules

A topological module is linearly topologized if its open submodules form a basis of neighbourhoods
of zero (Mathlib's `IsLinearTopology`). This property passes from a dense submodule to the whole
module, hence to completions.

## Main results

* `LinearMap.range_sup_eq_top_of_denseRange`: the range of a linear map with dense range and an
  open submodule span the target.
* `IsLinearTopology.of_isDenseInducing`: a topological module with a dense linearly topologized
  submodule is linearly topologized.
* `UniformSpace.Completion.instIsLinearTopology`: the completion of a linearly topologized module
  is linearly topologized.
-/

public section

open Filter Topology UniformSpace

section Dense

variable {R M N : Type*} [Ring R] [AddCommGroup M] [Module R M] [TopologicalSpace M]
  [AddCommGroup N] [Module R N] [TopologicalSpace N] [IsTopologicalAddGroup N]

omit [TopologicalSpace M] in
/-- The range of a linear map with dense range and an open submodule span the target. -/
theorem LinearMap.range_sup_eq_top_of_denseRange (f : M →ₗ[R] N) (hf : DenseRange f)
    {P : Submodule R N} (hP : IsOpen (P : Set N)) : LinearMap.range f ⊔ P = ⊤ := by
  refine eq_top_iff.2 fun y _ ↦ ?_
  obtain ⟨x, hx⟩ := hf.exists_mem_open (hP.preimage (continuous_sub_left y))
    ⟨y, by simp⟩
  exact Submodule.mem_sup.2 ⟨f x, ⟨x, rfl⟩, y - f x, hx, by simp⟩

/-- A topological module is linearly topologized if it contains a linearly topologized module as a
dense subspace: the closures of the open submodules of the latter are neighbourhoods of zero. -/
theorem IsLinearTopology.of_isDenseInducing [ContinuousConstSMul R N] [IsLinearTopology R M]
    (f : M →ₗ[R] N) (hf : IsDenseInducing f) : IsLinearTopology R N := by
  refine isLinearTopology_iff_hasBasis_submodule.2 ⟨fun S ↦ ⟨fun hS ↦ ?_, fun ⟨P, hP, hPS⟩ ↦
    mem_of_superset hP hPS⟩⟩
  obtain ⟨C, ⟨hC, hCc⟩, hCS⟩ := (closed_nhds_basis (0 : N)).mem_iff.1 hS
  obtain ⟨P, hP, hPC⟩ := (IsLinearTopology.hasBasis_submodule R (M := M)).mem_iff.1
    (hf.continuous.continuousAt.preimage_mem_nhds (by simpa using hC))
  refine ⟨(P.map f).topologicalClosure, ?_, (closure_minimal ?_ hCc).trans hCS⟩
  · simpa [Submodule.topologicalClosure_coe] using hf.closure_image_mem_nhds hP
  · simpa using hPC

end Dense

section Completion

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M] [UniformSpace M]
  [IsUniformAddGroup M]

/-- The completion of a linearly topologized module is linearly topologized. -/
instance UniformSpace.Completion.instIsLinearTopology [UniformContinuousConstSMul R M]
    [IsLinearTopology R M] : IsLinearTopology R (Completion M) :=
  .of_isDenseInducing (Completion.toComplL (S := R) (α := M)).toLinearMap
    Completion.isDenseInducing_coe

end Completion
