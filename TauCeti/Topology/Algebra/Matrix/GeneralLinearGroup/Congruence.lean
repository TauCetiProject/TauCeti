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

/-!
# Compact open block congruence levels

Given a ranking of the matrix indices into blocks, the block congruence level `P(J, K)`
imposes upper block triangularity modulo `K` and identity diagonal blocks modulo `J`.
For open ideals it is open in the integral general linear group, since it contains the
principal congruence subgroup modulo `K ⊓ J`. Over a valued field with compact valuation
ring its image is a compact open subgroup of the field's general linear group.

For two equal blocks over a nonarchimedean local field, taking `J = (ϖ^b)` and
`K = (ϖ^c)` gives the Siegel levels `P(b,c)` of Caraiani–Newton. The construction
`TauCeti.blockCongruenceCompactOpenSubgroup` supplies these levels as compact open
subgroups for taking smooth invariants and forming towers of arithmetic quotients.

## References

* A. Caraiani and J. Newton, *On the modularity of elliptic curves over imaginary quadratic
  fields*, §2.1.13.
-/

public section

open Matrix

namespace TauCeti

/-- Two open ideals define an open block congruence subgroup of the general linear group over a
topological ring. -/
theorem isOpen_blockCongruenceSubgroup {R m α : Type*} [CommRing R] [TopologicalSpace R]
    [IsTopologicalRing R] [Fintype m] [DecidableEq m] [LinearOrder α]
    (lev : m → α) {J K : Ideal R} (hJ : IsOpen (J : Set R)) (hK : IsOpen (K : Set R)) :
    IsOpen (blockCongruenceSubgroup lev J K : Set (GL m R)) :=
  Subgroup.isOpen_mono ker_map_quotientMk_le_blockCongruenceSubgroup
    (hK.inter hJ).generalLinearGroup_ker_map_quotientMk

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
  rw [ValuationSubring.map_algebraMap_eq_map_subtype]
  exact Subgroup.isOpen_mono (Subgroup.map_mono ker_map_quotientMk_le_blockCongruenceSubgroup)
    (hK.inter hJ).generalLinearGroup_map_ker_quotientMk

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

end ValuedField

end TauCeti
