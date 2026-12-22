/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Positive
public import Mathlib.Topology.Algebra.Constructions
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Topology.Order.OrderClosed

/-!
# Topology of diagonal matrices in the general linear group

The invertible diagonal matrix `GeneralLinearGroup.diagonal t` depends continuously on the family of
units `t`, and in fact embeds the torus of such families as a topological group, with closed image
when points are closed.

The positive diagonal matrices form a closed subgroup of the general linear group over an
ordered field with closed order and closed points. Invertibility prevents a diagonal entry
from vanishing, so nonnegative diagonal entries are positive. This includes the positive
real diagonal factor in the matrix Iwasawa decomposition.

## Main results

* `TauCeti.continuous_diagGL`: the diagonal embedding of families of units is continuous.
* `TauCeti.isEmbedding_diagGL`: the diagonal embedding is a topological embedding.
* `TauCeti.isClosedEmbedding_diagGL`: over a commutative ring with closed points, it is a closed
  embedding.
* `TauCeti.isClosed_posDiagonalSubgroup`: positive diagonal matrices are closed among units.

## References

* A. W. Knapp, *Lie Groups Beyond an Introduction*, first edition, Birkhäuser (1996), §VI.4,
  Example, pp.311–312, for the positive real diagonal factor of the Iwasawa decomposition.
-/

public section

open Matrix Set Topology

namespace TauCeti

/-- The invertible diagonal matrix `GeneralLinearGroup.diagonal t` depends continuously on the
family of units `t`. -/
@[continuity, fun_prop]
theorem continuous_diagGL {ι k : Type*} [Fintype ι] [DecidableEq ι] [Semiring k]
    [TopologicalSpace k] : Continuous (GeneralLinearGroup.diagonal : (ι → kˣ) → GL ι k) := by
  refine Units.continuous_iff.2 ⟨?_, ?_⟩ <;>
    simp only [Function.comp_def, ← map_inv, GeneralLinearGroup.coe_diagonal_apply, Pi.inv_apply]
  · exact (continuous_pi fun i ↦ Units.continuous_val.comp (continuous_apply i)).matrix_diagonal
  · exact (continuous_pi fun i ↦
      Units.continuous_coe_inv.comp (continuous_apply i)).matrix_diagonal

/-- The diagonal embedding of families of units into the general linear group is a topological
embedding. -/
theorem isEmbedding_diagGL {ι k : Type*} [Fintype ι] [DecidableEq ι] [Semiring k]
    [TopologicalSpace k] :
    IsEmbedding (GeneralLinearGroup.diagonal : (ι → kˣ) → GL ι k) := by
  -- Reading off the diagonal entries of `g` and of `g⁻¹` recovers the embedding `kˣ → k × kᵐᵒᵖ`
  -- in every coordinate.
  let L : GL ι k → ι → k × kᵐᵒᵖ := fun g i ↦
    ((g : Matrix ι ι k) i i, MulOpposite.op (((g⁻¹ : GL ι k) : Matrix ι ι k) i i))
  have hL : Continuous L := continuous_pi fun i ↦
    (Units.continuous_val.matrix_elem i i).prodMk
      (MulOpposite.continuous_op.comp (Units.continuous_coe_inv.matrix_elem i i))
  refine .of_comp continuous_diagGL hL ?_
  have hcomp : L ∘ (GeneralLinearGroup.diagonal : (ι → kˣ) → GL ι k) =
      Pi.map fun _ ↦ Units.embedProduct k := by
    ext t i <;> simp [L, ← map_inv]
  rw [hcomp]
  exact .piMap fun _ ↦ Units.isEmbedding_embedProduct

/-- Over a commutative ring with closed points, the diagonal embedding of families of units into the
general linear group is a closed embedding. -/
theorem isClosedEmbedding_diagGL {ι k : Type*} [Fintype ι] [DecidableEq ι] [CommRing k]
    [TopologicalSpace k] [T1Space k] :
    IsClosedEmbedding (GeneralLinearGroup.diagonal : (ι → kˣ) → GL ι k) := by
  refine ⟨isEmbedding_diagGL, ?_⟩
  have hrange : range (GeneralLinearGroup.diagonal : (ι → kˣ) → GL ι k) =
      {g : GL ι k | ∀ i j, i ≠ j → (g : Matrix ι ι k) i j = 0} := by
    ext g
    constructor
    · rintro ⟨t, rfl⟩ i j hij
      simp [hij]
    · intro hg
      have hd : (g : Matrix ι ι k).IsDiag := hg
      refine ⟨fun i ↦ (isUnit_apply_of_isDiag hd i).unit, Units.ext ?_⟩
      exact (GeneralLinearGroup.coe_diagonal_apply _).trans hd.diagonal_diag
  rw [hrange]
  simp only [Set.ofPred_forall]
  exact isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ isClosed_iInter fun _ ↦
    isClosed_singleton.preimage (Units.continuous_val.matrix_elem i j)

variable (ι 𝕜 : Type*) [Fintype ι] [DecidableEq ι] [Field 𝕜] [LinearOrder 𝕜]
  [IsStrictOrderedRing 𝕜] [TopologicalSpace 𝕜] [T1Space 𝕜] [OrderClosedTopology 𝕜]

/-- Positive diagonal matrices are closed in the general linear group. -/
instance isClosed_posDiagonalSubgroup :
    IsClosed (posDiagonalSubgroup ι 𝕜 : Set (GL ι 𝕜)) := by
  have heq : (posDiagonalSubgroup ι 𝕜 : Set (GL ι 𝕜)) =
      {g : GL ι 𝕜 | ∀ i j, i ≠ j → (g : Matrix ι ι 𝕜) i j = 0} ∩
      {g : GL ι 𝕜 | ∀ i, 0 ≤ (g : Matrix ι ι 𝕜) i i} := by
    ext g
    constructor
    · intro hg
      have hd := coe_eq_diagonal_of_mem_posDiagonalSubgroup hg
      exact ⟨fun i j hij ↦ by rw [hd, diagonal_apply_ne _ hij],
        fun i ↦ (apply_diag_pos_of_mem_posDiagonalSubgroup hg i).le⟩
    · rintro ⟨hd, hpos⟩
      have hdiag : (g : Matrix ι ι 𝕜).IsDiag := hd
      exact mem_posDiagonalSubgroup_iff.mpr ⟨_, fun i ↦
        (hpos i).lt_of_ne (isUnit_apply_of_isDiag hdiag i).ne_zero.symm,
        hdiag.diagonal_diag.symm⟩
  rw [heq]
  refine IsClosed.inter ?_ ?_
  · simp only [Set.ofPred_forall]
    exact isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ isClosed_iInter fun _ ↦
      isClosed_singleton.preimage (Units.continuous_val.matrix_elem i j)
  · simp only [Set.ofPred_forall]
    exact isClosed_iInter fun i ↦ isClosed_le continuous_const
      (Units.continuous_val.matrix_elem i i)

end TauCeti
