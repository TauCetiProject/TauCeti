/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.Topology.Algebra.Module.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Convergence of linear tests

For vectors in a fixed finite-dimensional space, the linear tests that converge
form an annihilator. For example, take polynomials of bounded degree as vectors
and evaluation at a point as the test. The convergence locus is then the common
zero set of a subspace of polynomials of the same degree bound.
Margulis and Tomanov (1994), §10.5, Step 2, motivate this polynomial application.
-/

public section

open Module Filter Topology

/-- A subspace of the original vector space detects convergence of all linear tests
on a family of vectors. A test converges exactly when it vanishes on this subspace. -/
theorem Filter.exists_submodule_tendsto_iff_forall_eq_zero
    {K V ι : Type*} [Field K] [TopologicalSpace K] [ContinuousAdd K] [ContinuousConstSMul K K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V] (l : Filter ι) (f : ι → V) :
    ∃ W : Submodule K V, ∀ φ : Dual K V,
      (∃ a, Tendsto (fun i ↦ φ (f i)) l (𝓝 a)) ↔ ∀ v ∈ W, φ v = 0 := by
  let U : Submodule K (Dual K V) :=
    { carrier := {φ | ∃ a, Tendsto (fun i ↦ φ (f i)) l (𝓝 a)}
      zero_mem' := ⟨0, tendsto_const_nhds⟩
      add_mem' := by
        rintro φ ψ ⟨a, ha⟩ ⟨b, hb⟩
        exact ⟨a + b, ha.add hb⟩
      smul_mem' := by
        rintro c φ ⟨a, ha⟩
        exact ⟨c • a, ha.const_smul c⟩ }
  refine ⟨U.dualCoannihilator, fun φ ↦ ?_⟩
  rw [← Submodule.mem_dualAnnihilator, Subspace.dualCoannihilator_dualAnnihilator_eq]
  rfl
