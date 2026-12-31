/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.LinearTopology
public import Mathlib.Topology.Algebra.LinearMapCompletion
public import Mathlib.Topology.Algebra.Module.Basic
public import Mathlib.Topology.Algebra.UniformRing

/-!
# Completions of linearly topologized modules

A topological module is linearly topologized if its open submodules form a basis of neighbourhoods
of zero (Mathlib's `IsLinearTopology`). Let `M → N` be a linear map that is inducing with dense
range, but not necessarily injective, and let addition and the action of every scalar be continuous
on `N`. If `M` is linearly topologized, then so is `N`. In particular the completion of a linearly
topologized module is linearly topologized. The completion `Â` of a linearly topologized ring `A` is
moreover linearly topologized as a module over itself, not only over `A`.

## Main results

* `IsLinearTopology.of_isDenseInducing`: a module on which addition and the action of every scalar
  are continuous is linearly topologized if it receives a linear map from a linearly topologized
  module that is inducing with dense range.
* `UniformSpace.Completion.instIsLinearTopology`: the completion of a linearly topologized module
  is linearly topologized.
* `UniformSpace.Completion.instIsLinearTopologySelf`: the completion of a linearly topologized ring
  is a linearly topologized ring.
-/

public section

open Filter Topology UniformSpace

section Dense

variable {R M N : Type*} [Ring R] [AddCommGroup M] [Module R M] [TopologicalSpace M]
  [AddCommGroup N] [Module R N] [TopologicalSpace N] [ContinuousAdd N]

/-- A module `N` on which addition and the action of every scalar are continuous is linearly
topologized if there is a linear map `M → N` from a linearly topologized module that is inducing
with dense range. The map need not be injective. -/
theorem IsLinearTopology.of_isDenseInducing [ContinuousConstSMul R N] [IsLinearTopology R M]
    (f : M →ₗ[R] N) (hf : IsDenseInducing f) : IsLinearTopology R N := by
  have := ContinuousNeg.of_continuousConstSMul R N
  have : IsTopologicalAddGroup N := {}
  have h := (IsLinearTopology.hasBasis_submodule R (M := M)).hasBasis_of_isDenseInducing hf
  rw [map_zero] at h
  -- The closures of the images of the open submodules of `M` form a basis at zero.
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

/-- The completion of a ring with a (left) linear topology has a (left) linear topology. -/
instance UniformSpace.Completion.instIsLinearTopologySelf {A : Type*} [Ring A] [UniformSpace A]
    [IsUniformAddGroup A] [IsTopologicalRing A] [IsLinearTopology A A] :
    IsLinearTopology (Completion A) (Completion A) := by
  have h := (IsLinearTopology.hasBasis_ideal (R := A)).hasBasis_of_isDenseInducing
    (Completion.isDenseInducing_coe (X := A))
  rw [Completion.coe_zero] at h
  -- The closure of the image of a left ideal of `A` is a left ideal of the completion.
  let J (I : Ideal A) : Ideal (Completion A) :=
    { (I.toAddSubgroup.map
        (Completion.coeRingHom : A →+* Completion A).toAddMonoidHom).topologicalClosure with
      smul_mem' r x hx := by
        refine map_mem_closure₂ continuous_mul (Completion.denseRange_coe r) hx ?_
        rintro _ ⟨a, rfl⟩ _ ⟨b, hb, rfl⟩
        exact ⟨a * b, I.mul_mem_left a hb, Completion.coe_mul a b⟩ }
  exact .mk_of_hasBasis _ (s := J) h

end Completion
