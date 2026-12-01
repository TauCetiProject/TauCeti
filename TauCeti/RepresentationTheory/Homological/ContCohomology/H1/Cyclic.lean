/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.ContCohomology.LowDegree
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup

/-!
# First continuous cohomology with cyclic coefficients

Evaluation at a generator identifies the cocycles of a cyclic group with a subgroup of the
coefficient group. Thus cyclic coefficients give cyclic first cohomology, even without a
discreteness assumption. For a finite cyclic group, the usual annihilation by the group order
then bounds the cardinality of first cohomology by divisibility.

See Serre, *Local Fields*, Chapter VIII, §4, for the cyclic-group cohomology calculation.
-/

public section

namespace TauCeti.ContCohomology

variable {G : Type*} [Group G] [TopologicalSpace G]
  {M : Type*} [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M]
  [DistribMulAction G M] [ContinuousSMul G M]

/-- First continuous cohomology of a cyclic group with cyclic additive coefficients is cyclic. -/
theorem isAddCyclic_H1 [IsCyclic G] [IsAddCyclic M] : IsAddCyclic (H1 G M) := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := G)
  let ev : Z1 G M →+ M :=
    { toFun := fun f ↦ f.val g
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }
  let : IsAddCyclic (Z1 G M) := isAddCyclic_of_injective ev fun f f' h ↦
    Subtype.ext (isCocycle₁_ext_of_forall_mem_zpowers g hg
      (mem_Z1_iff.mp f.property).2 (mem_Z1_iff.mp f'.property).2 h)
  exact isAddCyclic_of_surjective (H1pi G M) (QuotientAddGroup.mk'_surjective _)

/-- For cyclic coefficients and a cyclic acting group, the cardinality of first continuous
cohomology divides the group order. For finite `G` this also implies that cohomology is finite;
for infinite `G` the order is interpreted as `Nat.card G = 0`. -/
theorem natCard_H1_dvd_of_isAddCyclic [IsCyclic G] [IsAddCyclic M] :
    Nat.card (H1 G M) ∣ Nat.card G := by
  let := isAddCyclic_H1 (G := G) (M := M)
  obtain ⟨x, hx⟩ := IsAddCyclic.exists_generator (α := H1 G M)
  rw [← addOrderOf_eq_card_of_forall_mem_zmultiples hx]
  exact addOrderOf_dvd_iff_nsmul_eq_zero.mpr (natCard_nsmul_H1_eq_zero x)

end TauCeti.ContCohomology
