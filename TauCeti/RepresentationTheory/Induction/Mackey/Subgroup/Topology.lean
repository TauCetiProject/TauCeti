/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Group.Basic
public import TauCeti.RepresentationTheory.Induction.Mackey.Subgroup

/-!
# Topology of Mackey subgroups

Let `G` be a group with a topology in which multiplication is continuous, `U` and `V` subgroups and
`s : G`. The Mackey subgroup `V ⊓ sUs⁻¹` (`TauCeti.mackeySubgroup s U V`), read inside `V`, is
the preimage of `U` under the continuous map `V → G`, `x ↦ s⁻¹ x s`. So it inherits openness from
`U`, and compactness from `U` when `V` is closed, because that map is then a closed embedding.

## Main statements

* `Subgroup.isOpen_mackeySubgroup_subgroupOf`: if `U` is open, the Mackey subgroup is open in `V`.
* `Subgroup.isCompact_mackeySubgroup_subgroupOf`: if `U` is compact and `V` is closed, the Mackey
  subgroup is compact in `V`.
-/

public section

namespace Subgroup

open TauCeti

variable {G : Type*} [Group G] (U V : Subgroup G)

/-- Read inside `V`, the Mackey subgroup `V ⊓ sUs⁻¹` is the preimage of `U` under
`x ↦ s⁻¹ x s`. -/
private theorem coe_mackeySubgroup_subgroupOf_eq_preimage (s : G) :
    (((mackeySubgroup s U V).subgroupOf V : Subgroup V) : Set V) =
      (fun x : V => s⁻¹ * (x : G) * s) ⁻¹' (U : Set G) := by
  ext x
  simp [Subgroup.mem_subgroupOf, mem_mackeySubgroup_iff]

variable [TopologicalSpace G]

/-- For an open subgroup `U` of a topological group, every Mackey subgroup `V ⊓ sUs⁻¹` is open in
`V`. -/
theorem isOpen_mackeySubgroup_subgroupOf [ContinuousMul G] (hU : IsOpen (U : Set G)) (s : G) :
    IsOpen (((mackeySubgroup s U V).subgroupOf V : Subgroup V) : Set V) := by
  rw [coe_mackeySubgroup_subgroupOf_eq_preimage]
  exact hU.preimage (by fun_prop)

/-- For a compact subgroup `U` and a closed subgroup `V` of a topological group, every Mackey
subgroup `V ⊓ sUs⁻¹` is compact in `V`. -/
theorem isCompact_mackeySubgroup_subgroupOf [ContinuousMul G] (hU : IsCompact (U : Set G))
    (hV : IsClosed (V : Set G)) (s : G) :
    IsCompact (((mackeySubgroup s U V).subgroupOf V : Subgroup V) : Set V) := by
  rw [coe_mackeySubgroup_subgroupOf_eq_preimage]
  exact (((Homeomorph.mulRight s).isClosedEmbedding.comp
    (Homeomorph.mulLeft s⁻¹).isClosedEmbedding).comp hV.isClosedEmbedding_subtypeVal)
    |>.isCompact_preimage hU

end Subgroup
