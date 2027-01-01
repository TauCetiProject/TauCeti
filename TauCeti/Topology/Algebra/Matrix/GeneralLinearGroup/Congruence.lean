/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Block.Congruence
public import TauCeti.Topology.Algebra.Group.CompactOpenSubgroup
public import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.ValuationSubring

import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.ValuationSubring
import TauCeti.Topology.Algebra.ValuationSubring

/-!
# Compact open block congruence levels

Given a ranking of the matrix indices into blocks, the block congruence level `P(J, K)`
imposes upper block triangularity modulo `K ⊓ J` and identity diagonal blocks modulo `J`.
For open ideals these entrywise conditions define an open subgroup of the integral general
linear group. Over a valued field with compact valuation ring its image is a compact open
subgroup of the field's general linear group.

For two equal blocks over a nonarchimedean local field, taking `J = (ϖ^b)` and
`K = (ϖ^c)` with `c ≥ b ≥ 0` and `c ≥ 1` gives the Siegel levels `P(b,c)` of
Caraiani–Newton. The construction `TauCeti.blockCongruenceCompactOpenSubgroup` supplies
these levels as compact open subgroups for taking smooth invariants and forming towers
of arithmetic quotients.

## References

* A. Caraiani and J. Newton, *On the modularity of elliptic curves over imaginary quadratic
  fields*, §2.1.13.
-/

public section

open Matrix

namespace TauCeti

/-- Two open ideals define an open block congruence subgroup of the general linear group over a
ring with continuous additive translations. -/
theorem isOpen_blockCongruenceSubgroup {R m α : Type*} [CommRing R] [TopologicalSpace R]
    [SeparatelyContinuousAdd R] [Fintype m] [DecidableEq m] [LinearOrder α]
    (lev : m → α) {J K : Ideal R} (hJ : IsOpen (J : Set R)) (hK : IsOpen (K : Set R)) :
    IsOpen (blockCongruenceSubgroup lev J K : Set (GL m R)) := by
  rw [← Set.ofPred_mem_eq (s := (blockCongruenceSubgroup lev J K : Set (GL m R)))]
  simp only [SetLike.mem_coe, mem_blockCongruenceSubgroup_iff, Set.ofPred_and, Set.ofPred_forall]
  apply IsOpen.inter <;>
    refine isOpen_iInter_of_finite fun i ↦ isOpen_iInter_of_finite fun j ↦
      isOpen_iInter_of_finite fun _ ↦ ?_
  · exact (hK.inter hJ).preimage (Units.continuous_val.matrix_elem i j)
  · exact hJ.preimage (by
      simp only [sub_eq_add_neg]
      exact (Units.continuous_val.matrix_elem i j).add_const _)

section ValuedField

variable {L Γ₀ m α : Type*} [Field L] [LinearOrderedCommGroupWithZero Γ₀] [Valued L Γ₀]
  [Fintype m] [DecidableEq m] [LinearOrder α]

variable (lev : m → α) {J K : Ideal (Valued.v (R := L)).valuationSubring}

/-- Over a valued field, the integral block congruence subgroup for two open ideals is open in the
general linear group of the field. -/
theorem isOpen_map_blockCongruenceSubgroup
    (hJ : IsOpen (J : Set (Valued.v (R := L)).valuationSubring))
    (hK : IsOpen (K : Set (Valued.v (R := L)).valuationSubring)) :
    IsOpen ((blockCongruenceSubgroup lev J K).map
      (GeneralLinearGroup.map (algebraMap _ L)) : Set (GL m L)) := by
  rw [ValuationSubring.map_algebraMap_eq_map_subtype, Subgroup.coe_map]
  exact (Valued.isOpenEmbedding_generalLinearGroup_map_valuationSubring m).isOpenMap _
    (isOpen_blockCongruenceSubgroup lev hJ hK)

variable [CompactSpace (Valued.v (R := L)).valuationSubring]

/-- The compact open subgroup of the general linear group over a valued field obtained from two
open block congruence conditions over its compact valuation ring. -/
def blockCongruenceCompactOpenSubgroup
    (hJ : IsOpen (J : Set (Valued.v (R := L)).valuationSubring))
    (hK : IsOpen (K : Set (Valued.v (R := L)).valuationSubring)) :
    CompactOpenSubgroup (GL m L) where
  toSubgroup := (blockCongruenceSubgroup lev J K).map (GeneralLinearGroup.map (algebraMap _ L))
  isOpen' := isOpen_map_blockCongruenceSubgroup lev hJ hK
  isCompact' := by
    refine Valued.isCompact_of_isOpen_of_le_range_generalLinearGroup_map_valuationSubring
      (isOpen_map_blockCongruenceSubgroup lev hJ hK) ?_
    rw [ValuationSubring.map_algebraMap_eq_map_subtype]
    exact Subgroup.map_le_range _ _

/-- The underlying subgroup of the compact open level is the image of the integral level. -/
@[simp]
theorem toSubgroup_blockCongruenceCompactOpenSubgroup
    (hJ : IsOpen (J : Set (Valued.v (R := L)).valuationSubring))
    (hK : IsOpen (K : Set (Valued.v (R := L)).valuationSubring)) :
    (blockCongruenceCompactOpenSubgroup lev hJ hK).toSubgroup =
      (blockCongruenceSubgroup lev J K).map (GeneralLinearGroup.map (algebraMap _ L)) :=
  (rfl)

/-- The compact open block congruence subgroup grows with both ideals. -/
theorem blockCongruenceCompactOpenSubgroup_mono
    {J' K' : Ideal (Valued.v (R := L)).valuationSubring}
    (hJ : IsOpen (J : Set (Valued.v (R := L)).valuationSubring))
    (hK : IsOpen (K : Set (Valued.v (R := L)).valuationSubring))
    (hJ' : IsOpen (J' : Set (Valued.v (R := L)).valuationSubring))
    (hK' : IsOpen (K' : Set (Valued.v (R := L)).valuationSubring))
    (hJJ' : J ≤ J') (hKK' : K ≤ K') :
    blockCongruenceCompactOpenSubgroup lev hJ hK ≤
      blockCongruenceCompactOpenSubgroup lev hJ' hK' := by
  rw [← CompactOpenSubgroup.toSubgroup_le, toSubgroup_blockCongruenceCompactOpenSubgroup,
    toSubgroup_blockCongruenceCompactOpenSubgroup]
  exact Subgroup.map_mono (blockCongruenceSubgroup_mono hJJ' hKK')

/-- Membership in the compact open level is membership in the image of the integral level. -/
@[simp]
theorem mem_blockCongruenceCompactOpenSubgroup
    (hJ : IsOpen (J : Set (Valued.v (R := L)).valuationSubring))
    (hK : IsOpen (K : Set (Valued.v (R := L)).valuationSubring)) {g : GL m L} :
    g ∈ blockCongruenceCompactOpenSubgroup lev hJ hK ↔
      g ∈ (blockCongruenceSubgroup lev J K).map (GeneralLinearGroup.map (algebraMap _ L)) :=
  Iff.rfl

/-- The compact open level and the image of the integral level have the same carrier. -/
@[simp]
theorem coe_blockCongruenceCompactOpenSubgroup
    (hJ : IsOpen (J : Set (Valued.v (R := L)).valuationSubring))
    (hK : IsOpen (K : Set (Valued.v (R := L)).valuationSubring)) :
    (blockCongruenceCompactOpenSubgroup lev hJ hK : Set (GL m L)) =
      (blockCongruenceSubgroup lev J K).map (GeneralLinearGroup.map (algebraMap _ L)) :=
  (rfl)

/-- An integral matrix maps into the compact open level exactly when it belongs to the integral
block congruence subgroup. -/
@[simp high]
theorem map_mem_blockCongruenceCompactOpenSubgroup_iff
    (hJ : IsOpen (J : Set (Valued.v (R := L)).valuationSubring))
    (hK : IsOpen (K : Set (Valued.v (R := L)).valuationSubring))
    {g : GL m (Valued.v (R := L)).valuationSubring} :
    GeneralLinearGroup.map (algebraMap _ L) g ∈ blockCongruenceCompactOpenSubgroup lev hJ hK ↔
      g ∈ blockCongruenceSubgroup lev J K := by
  rw [mem_blockCongruenceCompactOpenSubgroup, ValuationSubring.map_algebraMap_eq_map_subtype]
  exact Subgroup.mem_map_iff_mem
    (Valued.isOpenEmbedding_generalLinearGroup_map_valuationSubring m).injective

end ValuedField

end TauCeti
