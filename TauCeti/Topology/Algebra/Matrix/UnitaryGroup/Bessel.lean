/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Bessel.Basic
public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Bessel.Floor.Basic
public import TauCeti.Topology.Algebra.Group.Units
public import TauCeti.Topology.Algebra.Matrix.UnitaryGroup.Basic
public import TauCeti.Topology.Instances.Matrix
public import TauCeti.Topology.MetricSpace.Polish.Matrix

/-!
# The Bessel subgroups of the unitary group of the split form are closed and locally compact

Over a commutative ring with involution `R` equipped with a T₁ topology, the matrices with
prescribed entries at a given set of positions form a closed set
(`Matrix.isClosed_setOfPred_forall_apply_eq` in `TauCeti.Topology.Instances.Matrix`). The unipotent
Bessel group `U = TauCeti.besselU ϱ T`, the truncated unipotent subgroups
`𝒩_{<l} = TauCeti.unipotentBelow ϱ T l`, the frame fixer `TauCeti.frameFixingSubgroup ϱ T` and
the intersection `U⁰ = TauCeti.besselU0 ϱ T` are cut out of the unitary group of the split form of
`T` in this way, by prescribing the entries of the identity matrix: at the positions `(i, j)` with
`level j ≤ level i` for `U`, where the truncated level at stage `l` does not drop for `𝒩_{<l}`,
and in the columns of the frame for the frame fixer. So all four are closed. Over a Polish
topological ring with continuous star, `U` is therefore a Polish space, being closed in the unitary
group, which is closed in the Polish group `GL`.

Over a locally compact Hausdorff field, the unitary group `G_N` of the split form of
`diag(1_κ, -N)`, for `N ≠ 0`, is closed in the matrices, so `G_N` and its closed subgroup `U` are
locally compact, and `G_N` is σ-compact when the field is.

## Main results

* `Matrix.isClosed_besselU`, `Matrix.isClosed_unipotentBelow`,
  `Matrix.isClosed_frameFixingSubgroup`, `Matrix.isClosed_besselU0`: `U`, `𝒩_{<l}`, the frame fixer
  and `U⁰` are closed in the unitary group of the split form.
* `Matrix.polishSpace_besselU`: `U` is a Polish space over a Polish topological ring.
* `Matrix.locallyCompactSpace_unitaryGroupOf_splitGram`, `Matrix.locallyCompactSpace_besselU`,
  `Matrix.sigmaCompactSpace_unitaryGroupOf_splitGram`: `G_N` and `U` are locally compact, and
  `G_N` is σ-compact.

## References

* The closedness of `U⁰` enters the orbit cutoff of the action of `U⁰` by left multiplication,
  which follows the Lean project grh-lean (https://github.com/lsernau/grh-lean, Apache 2.0,
  Copyright 2026 Anthropic, PBC), file `src/Lib/DiscreteSeries/Bessel/UnipotentHaarMeasure.lean`.
-/

public section

open TauCeti

namespace Matrix

variable {R : Type*} [TopologicalSpace R] [T1Space R] [CommRing R] [StarRing R] {ϱ : ℕ}
  {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- **The unipotent Bessel group `U` is closed** in the unitary group of the split form of `T`: it
is cut out by prescribing the entries at the positions `(i, j)` with `level j ≤ level i`. -/
instance isClosed_besselU (T : Matrix (κ ⊕ Unit) (κ ⊕ Unit) R) :
    IsClosed (besselU ϱ T : Set (unitaryGroupOf (splitGram ϱ T))) := by
  have heq : (besselU ϱ T : Set (unitaryGroupOf (splitGram ϱ T))) =
      (fun g : unitaryGroupOf (splitGram ϱ T) ↦
          ((g : GL (BesselIndex ϱ κ) R) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R)) ⁻¹'
        {M | ∀ i j, splitLevel j ≤ splitLevel i → M i j = (1 : Matrix _ _ R) i j} := by
    ext g
    exact mem_besselU_iff_forall_le ϱ T
  exact heq ▸ (isClosed_setOfPred_forall_apply_eq _ 1).preimage unitaryGroupOf.continuous_val

/-- **The unipotent subgroup `𝒩_{<l}` is closed** in the unitary group of the split form of `T`:
it is cut out by prescribing the entries at positions where the truncated level does not drop. -/
instance isClosed_unipotentBelow (T : Matrix (κ ⊕ Unit) (κ ⊕ Unit) R) (l : ℕ) :
    IsClosed (unipotentBelow ϱ T l : Set (unitaryGroupOf (splitGram ϱ T))) := by
  have heq : (unipotentBelow ϱ T l : Set (unitaryGroupOf (splitGram ϱ T))) =
      (fun g : unitaryGroupOf (splitGram ϱ T) ↦
          ((g : GL (BesselIndex ϱ κ) R) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R)) ⁻¹'
        {M | ∀ i j, (if besselFloor j < l then splitLevel j else ϱ) ≤
          (if besselFloor i < l then splitLevel i else ϱ) →
          M i j = (1 : Matrix _ _ R) i j} := by
    ext g
    exact mem_unipotentBelow
  exact heq ▸ (isClosed_setOfPred_forall_apply_eq _ 1).preimage unitaryGroupOf.continuous_val

/-- **The frame fixer is closed** in the unitary group of the split form of `T`: it is cut out by
prescribing the entries in the columns of the frame. -/
instance isClosed_frameFixingSubgroup (T : Matrix (κ ⊕ Unit) (κ ⊕ Unit) R) :
    IsClosed (frameFixingSubgroup ϱ T : Set (unitaryGroupOf (splitGram ϱ T))) := by
  have heq : (frameFixingSubgroup ϱ T : Set (unitaryGroupOf (splitGram ϱ T))) =
      (fun g : unitaryGroupOf (splitGram ϱ T) ↦
          ((g : GL (BesselIndex ϱ κ) R) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R)) ⁻¹'
        {M | ∀ i j, j ∈ Set.range besselFrame → M i j = (1 : Matrix _ _ R) i j} := by
    ext g
    exact mem_frameFixingSubgroup ϱ T
  exact heq ▸ (isClosed_setOfPred_forall_apply_eq _ 1).preimage unitaryGroupOf.continuous_val

/-- **`U⁰` is closed** in the unitary group of the split form of `T`, as the intersection of `U`
and the frame fixer. -/
instance isClosed_besselU0 (T : Matrix (κ ⊕ Unit) (κ ⊕ Unit) R) :
    IsClosed (besselU0 ϱ T : Set (unitaryGroupOf (splitGram ϱ T))) := by
  have heq : (besselU0 ϱ T : Set (unitaryGroupOf (splitGram ϱ T))) =
      (besselU ϱ T : Set _) ∩ frameFixingSubgroup ϱ T := by
    ext g
    exact mem_besselU0 ϱ T
  exact heq ▸ (isClosed_besselU T).inter (isClosed_frameFixingSubgroup T)

/-- **The unipotent Bessel group `U` is a Polish space** over a Polish topological ring with
continuous star: it is closed in the unitary group of the split form of `T`, which is closed in the
Polish group `GL`. -/
instance polishSpace_besselU [IsTopologicalRing R] [ContinuousStar R] [PolishSpace R]
    (T : Matrix (κ ⊕ Unit) (κ ⊕ Unit) R) : PolishSpace (besselU ϱ T) :=
  ((isClosed_unitaryGroupOf _).isClosedEmbedding_subtypeVal.comp
    (isClosed_besselU T).isClosedEmbedding_subtypeVal).polishSpace

section Field

variable {K : Type*} [Field K] [StarRing K] [TopologicalSpace K] [IsTopologicalRing K]
  [ContinuousStar K] [T2Space K] {N : K} [NeZero N]

/-- The unitary group `G_N` of the split form of `diag(1_κ, -N)`, for `N ≠ 0`, over a locally
compact field is locally compact, being closed in the matrices. -/
instance locallyCompactSpace_unitaryGroupOf_splitGram [LocallyCompactSpace K] :
    LocallyCompactSpace (unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) N))) :=
  (unitaryGroupOf.isClosedEmbedding_val
    (isUnit_splitGram ϱ (isUnit_middleGram (NeZero.ne N).isUnit))).locallyCompactSpace

/-- The unitary group `G_N` of the split form of `diag(1_κ, -N)`, for `N ≠ 0`, over a σ-compact
field is σ-compact, being closed in the matrices. -/
instance sigmaCompactSpace_unitaryGroupOf_splitGram [SigmaCompactSpace K] :
    SigmaCompactSpace (unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) N))) :=
  (unitaryGroupOf.isClosedEmbedding_val
    (isUnit_splitGram ϱ (isUnit_middleGram (NeZero.ne N).isUnit))).sigmaCompactSpace

/-- The unipotent Bessel group `U` of the split form of `diag(1_κ, -N)`, for `N ≠ 0`, over a
locally compact field is locally compact, being closed in `G_N`. -/
instance locallyCompactSpace_besselU [LocallyCompactSpace K] :
    LocallyCompactSpace (besselU ϱ (middleGram (κ := κ) N)) :=
  (isClosed_besselU (middleGram (κ := κ) N)).isClosedEmbedding_subtypeVal.locallyCompactSpace

end Field

end Matrix
