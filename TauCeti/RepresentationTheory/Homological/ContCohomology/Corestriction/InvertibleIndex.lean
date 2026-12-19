/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.ContCohomology.Corestriction.CoprimeDescent
public import TauCeti.RepresentationTheory.Homological.ContCohomology.LowDegree.Module

/-!
# Continuous first cohomology and an invertible subgroup index

For an open normal subgroup of finite index, restriction is bijective onto the conjugation
invariants if multiplication by the index is invertible on first cohomology. This includes
continuous vector-space coefficients over a characteristic-zero field, with no discreteness
or bounded exponent assumption.
-/

public section

namespace TauCeti.ContCohomology

variable {G M : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M]
  [DistribMulAction G M] [ContinuousSMul G M]

/-- Restriction to an open normal subgroup has conjugation-invariant image and is bijective
onto those invariants when multiplication by the index is bijective on ambient first cohomology
and injective on subgroup first cohomology. -/
theorem explicitResConj1_bijective_of_index_nsmul (N : Subgroup G) [N.Normal] [N.FiniteIndex]
    (hN : IsOpen (N : Set G))
    (hGmul : Function.Bijective (fun x : H1 G M ↦ N.index • x))
    (hNmul : Function.Injective (fun x : H1 N M ↦ N.index • x)) :
    Function.Bijective (explicitResConj1 G M N) := by
  constructor
  · intro x y heq
    apply hGmul.injective
    have he : explicitRes1 G M N x = explicitRes1 G M N y := by
      simpa only [coe_explicitResConj1] using congrArg Subtype.val heq
    change N.index • x = N.index • y
    rw [← explicitCor1_comp_res1 G M N hN x, ← explicitCor1_comp_res1 G M N hN y, he]
  · intro y
    obtain ⟨x, hx⟩ := hGmul.surjective (explicitCor1 G M N hN y)
    refine ⟨x, Subtype.ext (hNmul ?_)⟩
    simp only [coe_explicitResConj1, ← map_nsmul, hx,
      explicitRes1_explicitCor1_of_mem_H1ConjInvariants G M N hN y.property]

/-- Restriction onto the conjugation invariants for continuous vector-space coefficients over
a characteristic-zero field. -/
theorem explicitResConj1_bijective_of_charZero (R : Type*) [Field R] [CharZero R] [Module R M]
    [SMulCommClass G R M] [ContinuousConstSMul R M]
    (N : Subgroup G) [N.Normal] [N.FiniteIndex] (hN : IsOpen (N : Set G)) :
    Function.Bijective (explicitResConj1 G M N) := by
  have hn : (N.index : R) ≠ 0 := Nat.cast_ne_zero.mpr Subgroup.FiniteIndex.index_ne_zero
  refine explicitResConj1_bijective_of_index_nsmul N hN ?_ ?_
  · simpa only [Nat.cast_smul_eq_nsmul] using
      (IsUnit.smul_bijective (β := H1 G M) (isUnit_iff_ne_zero.mpr hn))
  · exact (show Function.Bijective (fun x : H1 N M ↦ N.index • x) from by
      simpa only [Nat.cast_smul_eq_nsmul] using
        (IsUnit.smul_bijective (β := H1 N M) (isUnit_iff_ne_zero.mpr hn))).injective

end TauCeti.ContCohomology
