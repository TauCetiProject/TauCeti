/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.LinearMap.End
public import Mathlib.Algebra.Module.Submodule.Defs
public import Mathlib.Topology.Algebra.Module.Basic

/-!
# Contracting vectors of a linear endomorphism

The vectors whose forward iterates tend to zero form a submodule.
-/

public section

open Filter
open scoped Topology

namespace Module.End

variable {R V : Type*} [Semiring R] [AddCommMonoid V] [Module R V] [TopologicalSpace V]
  [ContinuousAdd V] [ContinuousConstSMul R V]

/-- The submodule of vectors whose iterates under `F` tend to zero. -/
def contractingSubmodule (F : Module.End R V) : Submodule R V where
  carrier := {x | Tendsto (fun n ↦ F^[n] x) atTop (𝓝 0)}
  zero_mem' := by
    simp only [Set.mem_ofPred_eq, ← pow_apply_eq_iterate, map_zero, tendsto_const_nhds]
  add_mem' := by
    intro x y hx hy
    simp only [Set.mem_ofPred_eq, ← pow_apply_eq_iterate, map_add] at hx hy ⊢
    simpa only [add_zero] using hx.add hy
  smul_mem' := by
    intro c x hx
    simp only [Set.mem_ofPred_eq, ← pow_apply_eq_iterate, map_smul] at hx ⊢
    simpa only [smul_zero] using hx.const_smul c

@[simp] theorem mem_contractingSubmodule {F : Module.End R V} {x : V} :
    x ∈ F.contractingSubmodule ↔ Tendsto (fun n ↦ F^[n] x) atTop (𝓝 0) :=
  Iff.rfl

end Module.End
