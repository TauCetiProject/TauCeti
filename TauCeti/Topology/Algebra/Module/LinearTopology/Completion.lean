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
of zero (Mathlib's `IsLinearTopology`). If addition and the action of every scalar are continuous
on a module, this property passes from a dense submodule to the whole module, hence to completions.

## Main results

* `IsLinearTopology.of_isDenseInducing`: a module on which addition and the action of every scalar
  are continuous is linearly topologized if it has a dense linearly topologized submodule.
* `UniformSpace.Completion.instIsLinearTopology`: the completion of a linearly topologized module
  is linearly topologized.
-/

public section

open Filter Topology UniformSpace

section Dense

variable {R M N : Type*} [Ring R] [AddCommGroup M] [Module R M] [TopologicalSpace M]
  [AddCommGroup N] [Module R N] [TopologicalSpace N] [ContinuousAdd N]

/-- A module on which addition and the action of every scalar are continuous is linearly topologized
if it contains a linearly topologized module as a dense subspace: the closures of the open
submodules of the latter are neighbourhoods of zero. -/
theorem IsLinearTopology.of_isDenseInducing [ContinuousConstSMul R N] [IsLinearTopology R M]
    (f : M →ₗ[R] N) (hf : IsDenseInducing f) : IsLinearTopology R N := by
  have := ContinuousNeg.of_continuousConstSMul R N
  have : IsTopologicalAddGroup N := {}
  have h := (IsLinearTopology.hasBasis_submodule R (M := M)).hasBasis_of_isDenseInducing hf
  rw [map_zero] at h
  exact .mk_of_hasBasis R (s := fun P : Submodule R M ↦ (P.map f).topologicalClosure)
    (h.congr (fun _ ↦ .rfl) fun P _ ↦ by simp)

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
