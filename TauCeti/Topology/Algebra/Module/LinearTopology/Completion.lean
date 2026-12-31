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
import TauCeti.Topology.Algebra.UniformRing

/-!
# Completions of linearly topologized modules

A topological module is linearly topologized if its open submodules form a basis of neighbourhoods
of zero (Mathlib's `IsLinearTopology`). Let `M → N` be a linear map that is inducing with dense
range, but not necessarily injective, and let addition and the action of every scalar be continuous
on `N`. If `M` is linearly topologized, then so is `N`. In particular the completion of a linearly
topologized module is linearly topologized.

Open submodules are closed. So a linear topology over `R` is also linear over another ring `S` if
every multiple `s • x` by an element of `S` is a limit of multiples `r • x` by elements of `R`. In
particular the completion `Â` of a linearly topologized ring `A` is linearly topologized as a module
over itself, not only over `A`.

## Main results

* `IsLinearTopology.of_isDenseInducing`: a module on which addition and the action of every scalar
  are continuous is linearly topologized if it receives a linear map from a linearly topologized
  module that is inducing with dense range.
* `IsLinearTopology.of_smul_mem_closure`: a topology which is linear over `R` is linear over a ring
  `S` if every multiple `s • x` lies in the closure of the set of the multiples `r • x`.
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

/-- Let `N` be a module over `R` and over `S` with continuous addition, such that every multiple
`s • x` by an element of `S` lies in the closure of the set of the multiples `r • x` by elements of
`R`. If `N` is linearly topologized over `R`, then it is linearly topologized over `S`. -/
theorem IsLinearTopology.of_smul_mem_closure {S : Type*} [Ring S] [Module S N]
    [IsLinearTopology R N] (h : ∀ (s : S) (x : N), s • x ∈ closure (Set.range fun r : R ↦ r • x)) :
    IsLinearTopology S N := by
  refine isLinearTopology_iff_hasBasis_submodule.2 ⟨fun U ↦
    ⟨fun hU ↦ ?_, fun ⟨P, hP, hPU⟩ ↦ mem_of_superset hP hPU⟩⟩
  obtain ⟨P, hP, hPU⟩ := (IsLinearTopology.hasBasis_open_submodule R).mem_iff.1 hU
  -- The open `R`-submodule `P` is closed, so it is stable under `S`. The `S`-submodule below has
  -- the same underlying set.
  have hcl : IsClosed (P : Set N) := P.toAddSubgroup.isClosed_of_isOpen hP
  exact ⟨{ P.toAddSubmonoid with
    smul_mem' := fun s x hx ↦ closure_minimal
      (Set.range_subset_iff.2 fun r ↦ P.smul_mem r hx) hcl (h s x) }, hP.mem_nhds P.zero_mem, hPU⟩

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
  refine .of_smul_mem_closure (R := A) fun s x ↦ ?_
  have h (a : A) : a • x = (a : Completion A) • x := by
    rw [← smul_one_smul (Completion A) a x, ← Completion.coe_one, ← Completion.coe_smul,
      smul_eq_mul a, mul_one]
  exact map_mem_closure (f := (· • x)) (continuous_id.smul continuous_const)
    (Completion.denseRange_coe s) (Set.forall_mem_range.2 fun a ↦ ⟨a, h a⟩)

end Completion
