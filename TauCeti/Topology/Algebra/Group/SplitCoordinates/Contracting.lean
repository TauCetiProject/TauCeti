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
If the initial points tend to one, each limit of forward iterates has zero coordinates
at all scales of absolute value at most one. The inverse automorphism contracts this limit.
-/

public section

open ContinuousMulEquiv (contractingSubgroup mem_contractingSubgroup)

open Filter Set
open scoped Topology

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
/-- When the initial points tend to one, the inverse automorphism contracts
every limit of forward iterates. The iteration counts can vary arbitrarily. -/
theorem mem_contractingSubgroup_symm_of_tendsto_iterate
    {α : Type*} {l : Filter α} [l.NeBot] {g : α → G} {j : α → ℕ} {w : G}
    (hg : Tendsto g l (𝓝 1)) (hw : Tendsto (fun n ↦ D^[j n] (g n)) l (𝓝 w)) :
    w ∈ contractingSubgroup D.symm := by
  rw [C.symm.mem_contractingSubgroup_iff, symm_coord]
  intro i hi
  rw [symm_scale, abs_inv, one_le_inv₀ (abs_pos.mpr (C.scale_ne_zero i))] at hi
  have ht : Tendsto (fun n ↦ ‖C.coord (g n)‖) l (𝓝 0) := by
    simpa using (C.continuous_coord.continuousAt.tendsto.comp hg).norm
  have he := (((continuous_apply i).comp C.continuous_coord).continuousAt.tendsto.comp hw).norm
  apply norm_le_zero_iff.mp
  refine le_of_tendsto_of_tendsto' he ht fun n ↦ ?_
  simpa only [Function.comp_apply, one_pow, one_mul] using
    C.norm_coord_iterate_le_of_abs_scale_le hi (j n) (g n)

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
