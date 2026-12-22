/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Bessel.Basic
public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Bessel.Floor.Section
public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Bessel.Floor.Weyl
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
and in the columns of the frame for the frame fixer. So all four are closed, and so is the fixer
`H_l = TauCeti.floorFixingSubgroup ϱ T l` of the basis vectors of floor below `l`. Over a Polish
topological ring with continuous star, `U` is therefore a Polish space, being closed in the unitary
group, which is closed in the Polish group `GL`.

The Weyl element `w_a(c) = TauCeti.floorWeylElement T a c` of a floor `a` is continuous in the unit
`c`.

Over a locally compact Hausdorff field, the unitary group `G_N` of the split form of
`diag(1_κ, -N)`, for `N ≠ 0`, is closed in the matrices, so `G_N` and its closed subgroup `U` are
locally compact, and `G_N` is σ-compact when the field is.

## Main results

* `Matrix.isClosed_besselU`, `Matrix.isClosed_unipotentBelow`,
  `Matrix.isClosed_frameFixingSubgroup`, `Matrix.isClosed_besselU0`: `U`, `𝒩_{<l}`, the frame fixer
  and `U⁰` are closed in the unitary group of the split form.
* `Matrix.isClosed_floorFixingSubgroup`: `H_l` is closed in the unitary group of the split form.
* `Matrix.continuous_floorWeylElement`: `w_a(c)` is continuous in `c`.
* `Matrix.continuous_frameOrbitPoint`: `σ ↦ σ⁻¹ f_b` is continuous.
* `Matrix.continuous_besselSimpleRootSum`: `σ` is continuous.
* `Matrix.continuous_floorSectionPoint`, `Matrix.isClosed_floorSection`: the points of a section of
  the isotropic cone of a floor depend continuously on the group element, and the section is closed.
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

/-- **The fixer `H_l` of the floors below `l` is closed** in the unitary group of the split form of
`T`: it is cut out by prescribing the entries in the columns of floor below `l`. -/
instance isClosed_floorFixingSubgroup (T : Matrix (κ ⊕ Unit) (κ ⊕ Unit) R) (l : ℕ) :
    IsClosed (floorFixingSubgroup ϱ T l : Set (unitaryGroupOf (splitGram ϱ T))) := by
  have heq : (floorFixingSubgroup ϱ T l : Set (unitaryGroupOf (splitGram ϱ T))) =
      (fun g : unitaryGroupOf (splitGram ϱ T) ↦
          ((g : GL (BesselIndex ϱ κ) R) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R)) ⁻¹'
        {M | ∀ i j, besselFloor j < l → M i j = (1 : Matrix _ _ R) i j} := by
    ext g
    exact mem_floorFixingSubgroup ϱ T
  exact heq ▸ (isClosed_setOfPred_forall_apply_eq _ 1).preimage unitaryGroupOf.continuous_val

/-- **The unipotent Bessel group `U` is a Polish space** over a Polish topological ring with
continuous star: it is closed in the unitary group of the split form of `T`, which is closed in the
Polish group `GL`. -/
instance polishSpace_besselU [IsTopologicalRing R] [ContinuousStar R] [PolishSpace R]
    (T : Matrix (κ ⊕ Unit) (κ ⊕ Unit) R) : PolishSpace (besselU ϱ T) :=
  ((isClosed_unitaryGroupOf _).isClosedEmbedding_subtypeVal.comp
    (isClosed_besselU T).isClosedEmbedding_subtypeVal).polishSpace

/-! ### The Weyl elements of the floors -/

omit [T1Space R] in
/-- The Weyl element `w_a(c)` of the floor `a` is continuous in the unit `c`. -/
@[fun_prop]
theorem continuous_floorWeylElement [ContinuousStar R]
    (T : Matrix (κ ⊕ Unit) (κ ⊕ Unit) R) (a : Fin ϱ) : Continuous (floorWeylElement T a) := by
  have h_val : Continuous fun c : Rˣ ↦
      ((floorWeylElement T a c : GL (BesselIndex ϱ κ) R) :
        Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R) := by
    refine continuous_matrix fun i j ↦ ?_
    have h_col (c : Rˣ) : ((floorWeylElement T a c : GL (BesselIndex ϱ κ) R) :
        Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R) i j =
          (((floorWeylElement T a c : GL (BesselIndex ϱ κ) R) :
            Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R) *ᵥ Pi.single j 1) i := by
      rw [mulVec_single_one, col_apply]
    simp only [h_col]
    by_cases hj : j = .inl a
    · simp only [hj, floorWeylElement_mulVec_single_inl, Pi.smul_apply, Pi.single_apply,
        smul_eq_mul, mul_ite, mul_one, mul_zero]
      split_ifs <;> fun_prop
    by_cases hj' : j = .inr (.inr a)
    · simp only [hj', floorWeylElement_mulVec_single_eStar, Pi.smul_apply, Pi.single_apply,
        smul_eq_mul, mul_ite, mul_one, mul_zero]
      split_ifs <;> fun_prop
    · simp only [floorWeylElement_mulVec_single_of_ne a _ hj hj']
      fun_prop
  refine Topology.IsInducing.subtypeVal.continuous_iff.2 (Units.continuous_iff.2 ⟨h_val, ?_⟩)
  refine (h_val.comp continuous_star).congr fun c ↦ ?_
  simp [← floorWeylElement_inv]

omit [T1Space R] in
/-- The vector `σ⁻¹ f_b` of a frame vector `f_b` (`TauCeti.frameOrbitPoint`) is continuous in
`σ`. -/
@[fun_prop]
theorem continuous_frameOrbitPoint [IsTopologicalRing R] {T : Matrix (κ ⊕ Unit) (κ ⊕ Unit) R}
    (b : Fin (ϱ + 1)) : Continuous (frameOrbitPoint (T := T) b) := by
  simp_rw [funext (frameOrbitPoint_def (T := T) b)]
  exact (unitaryGroupOf.continuous_val.comp continuous_inv).matrix_mulVec continuous_const

omit [T1Space R] in
/-- The sum `σ(γ)` of the entries just above the diagonal of the frame block is continuous. -/
@[fun_prop]
theorem continuous_besselSimpleRootSum [ContinuousAdd R]
    (T : Matrix (κ ⊕ Unit) (κ ⊕ Unit) R) :
    Continuous (besselSimpleRootSum : unitaryGroupOf (splitGram ϱ T) → R) := by
  simp_rw [funext besselSimpleRootSum_def]
  exact continuous_finsetSum _ fun a _ ↦ unitaryGroupOf.continuous_val.matrix_elem _ _

/-! ### The sections of the isotropic cone of a floor -/

section FloorSection

variable {μ : Type*} [Fintype μ] [DecidableEq μ] {T : Matrix μ μ R}

omit [T1Space R] in
/-- The point `c n⁻¹ e*_a` of a section (`TauCeti.floorSectionPoint`) is continuous in `n`. -/
@[fun_prop]
theorem continuous_floorSectionPoint [IsTopologicalRing R] (a : Fin ϱ) (c : R) :
    Continuous (floorSectionPoint (T := T) a c) := by
  simp_rw [funext (floorSectionPoint_def (T := T) a c)]
  exact ((unitaryGroupOf.continuous_val.comp continuous_inv).matrix_mulVec
    continuous_const).const_smul c

omit [DecidableEq μ] in
/-- **The section at `c` of the isotropic cone of a floor is closed.** -/
theorem isClosed_floorSection [IsTopologicalRing R] [ContinuousStar R] (T : Matrix μ μ R)
    (a : Fin ϱ) (c : R) : IsClosed (floorSection T a c) := by
  have h : floorSection T a c = {y | star y ⬝ᵥ splitGram ϱ T *ᵥ y = 0} ∩
      ({y | y (.inr (.inr a)) = c} ∩ ⋂ i, ⋂ (_ : splitFloor i < (a : ℕ)), {y | y i = 0}) := by
    ext y
    simp [mem_floorSection]
  rw [h]
  refine .inter ?_ (.inter ?_ (isClosed_iInter fun i ↦ isClosed_iInter fun _ ↦ ?_))
  · exact isClosed_singleton.preimage (continuous_star.dotProduct
      (continuous_const.matrix_mulVec continuous_id))
  · exact isClosed_singleton.preimage (continuous_apply _)
  · exact isClosed_singleton.preimage (continuous_apply i)

end FloorSection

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
