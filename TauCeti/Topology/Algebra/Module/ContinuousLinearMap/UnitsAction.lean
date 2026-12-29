/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Subgroup.Actions
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Basic

/-!
# The action of a group of invertible operators

A subgroup `G` of the group `(M →L[R] M)ˣ` of invertible operators acts on `M`, as a subgroup of the
units of the ring `M →L[R] M`, which acts on `M`. This action is application of operators.

## Main results

* `Subgroup.smul_eq_apply`: `g • x = g x` for `g ∈ G`.
-/

public section

/-- An element of a group `G` of invertible operators acts on a vector by application.

This is not a `simp` lemma: rewriting `g • x` to an application would keep the `simp` lemmas on
group actions, such as `MulAction.orbit_smul` and `inv_smul_smul`, from applying. -/
theorem Subgroup.smul_eq_apply {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    [TopologicalSpace M] [ContinuousAdd M] {G : Subgroup (M →L[R] M)ˣ} (g : G) (x : M) :
    g • x = ((g : (M →L[R] M)ˣ) : M →L[R] M) x := by
  rw [Subgroup.smul_def, Units.smul_def, ContinuousLinearMap.smul_def]
