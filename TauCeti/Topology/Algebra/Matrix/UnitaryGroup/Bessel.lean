/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Bessel.Basic
public import TauCeti.Topology.Algebra.Matrix.UnitaryGroup.Basic

/-!
# The Bessel subgroups of the unitary group of the split form are closed

Over a commutative ring with involution `R` equipped with a T₁ topology, the matrices with
prescribed entries at a given set of positions form a closed set
(`Matrix.isClosed_setOf_forall_apply_eq`). The unipotent Bessel group `U = TauCeti.besselU ϱ T`, the
frame fixer `TauCeti.frameFixingSubgroup ϱ T` and their intersection `U⁰ = TauCeti.besselU0 ϱ T`
are cut out of the unitary group of the split form of `T` in this way, by prescribing the entries
of the identity matrix: at the positions `(i, j)` with `level j ≤ level i` for `U`, and in the
columns of the frame for the frame fixer. So all three are closed.

## Main results

* `Matrix.isClosed_setOf_forall_apply_eq`: the matrices with prescribed entries at the positions
  satisfying a predicate form a closed set.
* `Matrix.isClosed_besselU`, `Matrix.isClosed_frameFixingSubgroup`, `Matrix.isClosed_besselU0`:
  `U`, the frame fixer and `U⁰` are closed in the unitary group of the split form.

## References

* The closedness of `U⁰` enters the orbit cutoff of the action of `U⁰` by left multiplication,
  which follows the Lean project grh-lean (https://github.com/lsernau/grh-lean, Apache 2.0,
  Copyright 2026 Anthropic, PBC), file `src/Lib/DiscreteSeries/Bessel/UnipotentHaarMeasure.lean`.
-/

public section

open TauCeti

namespace Matrix

variable {m n R : Type*} [TopologicalSpace R] [T1Space R]

/-- **The matrices with prescribed entries at the positions satisfying `p` form a closed set**: the
matrices `M` with `M i j = A i j` whenever `p i j`, over a T₁ space. -/
theorem isClosed_setOf_forall_apply_eq (p : m → n → Prop) (A : Matrix m n R) :
    IsClosed {M : Matrix m n R | ∀ i j, p i j → M i j = A i j} := by
  simp only [Set.ofPred_forall]
  exact isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ isClosed_iInter fun _ ↦
    isClosed_singleton.preimage (continuous_id.matrix_elem i j)

variable [CommRing R] [StarRing R] {ϱ : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]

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
  exact heq ▸ (isClosed_setOf_forall_apply_eq _ 1).preimage unitaryGroupOf.continuous_val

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
  exact heq ▸ (isClosed_setOf_forall_apply_eq _ 1).preimage unitaryGroupOf.continuous_val

/-- **`U⁰` is closed** in the unitary group of the split form of `T`, as the intersection of `U`
and the frame fixer. -/
instance isClosed_besselU0 (T : Matrix (κ ⊕ Unit) (κ ⊕ Unit) R) :
    IsClosed (besselU0 ϱ T : Set (unitaryGroupOf (splitGram ϱ T))) := by
  have heq : (besselU0 ϱ T : Set (unitaryGroupOf (splitGram ϱ T))) =
      (besselU ϱ T : Set _) ∩ frameFixingSubgroup ϱ T := by
    ext g
    exact mem_besselU0 ϱ T
  exact heq ▸ (isClosed_besselU T).inter (isClosed_frameFixingSubgroup T)

end Matrix
