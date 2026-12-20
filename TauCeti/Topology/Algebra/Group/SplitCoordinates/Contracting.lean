/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Algebra.Group.ContinuousAut.ContractingSubgroup
public import TauCeti.Topology.Algebra.Group.SplitCoordinates.Growth

/-!
# Closed contraction groups in split coordinates

The contraction group is the common zero set of the neutral and expanding coordinates.
-/

public section

open ContinuousMulEquiv (contractingSubgroup mem_contractingSubgroup)

open Set

namespace TauCeti.SplitCoordinates

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable {E ι : Type*} [NormedRing E] [NormedAlgebra ℝ E] [Fintype ι] {D : G ≃ₜ* G}
  (C : SplitCoordinates D E ι)

/-- Every coordinate with scale of absolute value at least one must vanish
for an element to contract, and these equations suffice. -/
theorem mem_contractingSubgroup_iff (g : G) :
    g ∈ contractingSubgroup D ↔ ∀ i, 1 ≤ |C.scale i| → C.coord g i = 0 :=
  mem_contractingSubgroup.trans (C.tendsto_iterate_nhds_one_iff_coord_eq_zero g)

include C in
/-- Split contraction groups are closed. -/
theorem isClosed_contractingSubgroup : IsClosed (contractingSubgroup D : Set G) := by
  have he : (contractingSubgroup D : Set G) =
      ⋂ i : ι, ⋂ (_ : 1 ≤ |C.scale i|), {g | C.coord g i = 0} := by
    ext g
    simp only [SetLike.mem_coe, C.mem_contractingSubgroup_iff, mem_iInter, mem_ofPred_eq]
  rw [he]
  exact isClosed_iInter fun i ↦ isClosed_iInter fun _ ↦
    isClosed_eq ((continuous_apply i).comp C.continuous_coord) continuous_const

end TauCeti.SplitCoordinates
