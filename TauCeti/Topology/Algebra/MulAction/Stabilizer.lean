/-
Copyright (c) 2026 Bryan Ehrlich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bryan Ehrlich
-/
module

public import Mathlib.Algebra.Pointwise.Stabilizer
public import Mathlib.Topology.Algebra.Group.Basic

/-!
# Closed setwise stabilizers

A closed set has a closed stabilizer under mild continuity assumptions on the action.
-/

public section

noncomputable section

open scoped Pointwise
open MulAction

/-- A closed set has closed setwise stabilizer if the orbit maps are continuous. -/
theorem IsClosed.isClosed_stabilizer_set {H X : Type*} [Group H] [TopologicalSpace H]
    [ContinuousInv H] [TopologicalSpace X] [MulAction H X] {S : Set X} (hS : IsClosed S)
    (hc : ∀ x : X, Continuous fun g : H ↦ g • x) :
    IsClosed (stabilizer H S : Set H) := by
  let F := ⋂ x ∈ S, (fun g : H ↦ g • x) ⁻¹' S
  have hf : IsClosed F := isClosed_biInter fun x _ ↦ hS.preimage (hc x)
  have heq : (stabilizer H S : Set H) = F ∩ (fun g : H ↦ g⁻¹) ⁻¹' F := by
    ext g
    simp only [SetLike.mem_coe, mem_stabilizer_iff, Set.Subset.antisymm_iff,
      Set.subset_smul_set_iff, Set.smul_set_subset_iff, F, Set.mem_inter_iff,
      Set.mem_preimage, Set.mem_iInter]
  rw [heq]
  exact hf.inter (hf.preimage continuous_inv)
