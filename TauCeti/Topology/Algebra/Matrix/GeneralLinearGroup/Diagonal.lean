/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Positive
public import Mathlib.Topology.Algebra.Constructions
public import Mathlib.Topology.Algebra.ContinuousMonoidHom
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Topology.Order.OrderClosed

import Mathlib.Topology.Algebra.Group.Units
import TauCeti.Topology.Instances.Matrix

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
* `ContinuousMonoidHom.exists_forall_eq_diagonal_of_forall_isDiag`: a continuous homomorphism with
  diagonal values is given by continuous characters.
* `TauCeti.isClosedEmbedding_diagGL`: over a semiring with closed points, it is a closed
  embedding.
* `TauCeti.isClosed_diagonalTorus`: over a semiring with closed points, the diagonal torus is
  closed.
* `TauCeti.compactSpace_comap_diagGL`: the families of units whose diagonal matrix lies in a
  compact subgroup form a compact group.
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
    IsEmbedding (GeneralLinearGroup.diagonal : (ι → kˣ) → GL ι k) :=
  -- `GeneralLinearGroup.diagonal` is `Units.map (diagonalRingHom ι k)` after the inverse of
  -- `ContinuousMulEquiv.piUnits`, and `Matrix.diagonal` is an embedding with the continuous left
  -- inverse `Matrix.diag`.
  (Function.LeftInverse.isEmbedding (f := Matrix.diag) (g := (diagonalRingHom ι k).toMonoidHom)
    diag_diagonal continuous_id.matrix_diag continuous_id.matrix_diagonal).units_map.comp
      ContinuousMulEquiv.piUnits.symm.toHomeomorph.isEmbedding

/-- **A continuous homomorphism to `GL ι k` with diagonal values is a family of continuous
characters**: it is `x ↦ diag(η i x)` for continuous homomorphisms `η i : G → kˣ`. -/
theorem _root_.ContinuousMonoidHom.exists_forall_eq_diagonal_of_forall_isDiag {ι k G : Type*}
    [Fintype ι] [DecidableEq ι] [Semiring k] [TopologicalSpace k] [Monoid G] [TopologicalSpace G]
    (D : G →ₜ* GL ι k) (hD : ∀ x, (D x).val.IsDiag) :
    ∃ η : ι → (G →ₜ* kˣ), ∀ x, D x = GeneralLinearGroup.diagonal fun i ↦ η i x := by
  let f : G →* (ι → kˣ) :=
    (MonoidHom.ofInjective GeneralLinearGroup.diagonal_injective).symm.toMonoidHom.comp
      (D.toMonoidHom.codRestrict (GeneralLinearGroup.diagonal (R := k) (n := ι)).range
        fun x ↦ mem_range_diagGL_iff.2 (hD x))
  have hf (x) : GeneralLinearGroup.diagonal (f x) = D x :=
    MonoidHom.apply_ofInjective_symm GeneralLinearGroup.diagonal_injective _
  have hc : Continuous f :=
    isEmbedding_diagGL.continuous_iff.2 <| (map_continuous D).congr fun x ↦ (hf x).symm
  -- The value at `x` of the `i`-th character is `f x i` by definition of the composition.
  exact ⟨fun i ↦ ⟨(Pi.evalMonoidHom _ i).comp f, (continuous_apply i).comp hc⟩,
    fun x ↦ (hf x).symm⟩

/-- Over a semiring with closed points, the diagonal embedding of families of units into the
general linear group is a closed embedding. -/
theorem isClosedEmbedding_diagGL {ι k : Type*} [Fintype ι] [DecidableEq ι] [Semiring k]
    [TopologicalSpace k] [T1Space k] :
    IsClosedEmbedding (GeneralLinearGroup.diagonal : (ι → kˣ) → GL ι k) := by
  refine ⟨isEmbedding_diagGL, ?_⟩
  -- The range is cut out by the vanishing of the off-diagonal entries.
  have hrange : range (GeneralLinearGroup.diagonal : (ι → kˣ) → GL ι k) =
      Units.val ⁻¹' {M : Matrix ι ι k | ∀ i j, i ≠ j → M i j = (0 : Matrix ι ι k) i j} :=
    Set.ext fun _ ↦ mem_range_diagGL_iff.trans <| by
      simp only [Matrix.IsDiag, Pairwise, Set.mem_preimage, Set.mem_ofPred_eq, Matrix.zero_apply]
  rw [hrange]
  exact (Matrix.isClosed_setOfPred_forall_apply_eq (fun i j ↦ i ≠ j) 0).preimage
    Units.continuous_val

/-- Over a semiring with closed points, the diagonal torus is closed in the general linear group. -/
instance isClosed_diagonalTorus {k : Type*} [Semiring k] [TopologicalSpace k] [T1Space k] {n : ℕ} :
    IsClosed (diagonalTorus k n : Set (GL (Fin n) k)) := by
  convert (isClosedEmbedding_diagGL (ι := Fin n) (k := k)).isClosed_range
  ext g
  exact mem_diagonalTorus_iff_exists_diagGL

/-- If a subgroup `H` of `GL ι k` is compact, then so is the group of families of units whose
diagonal matrix lies in `H`. -/
instance compactSpace_comap_diagGL {ι k : Type*} [Fintype ι] [DecidableEq ι] [Semiring k]
    [TopologicalSpace k] [T1Space k] (H : Subgroup (GL ι k)) [CompactSpace H] :
    CompactSpace (H.comap (GeneralLinearGroup.diagonal (R := k) (n := ι))) :=
  isCompact_iff_compactSpace.1 <|
    isClosedEmbedding_diagGL.isCompact_preimage (isCompact_iff_compactSpace.2 ‹_›)

variable (ι 𝕜 : Type*) [Fintype ι] [DecidableEq ι] [Field 𝕜] [LinearOrder 𝕜]
  [IsStrictOrderedRing 𝕜] [TopologicalSpace 𝕜] [T1Space 𝕜] [OrderClosedTopology 𝕜]

/-- Positive diagonal matrices are closed in the general linear group. -/
instance isClosed_posDiagonalSubgroup :
    IsClosed (posDiagonalSubgroup ι 𝕜 : Set (GL ι 𝕜)) := by
  have heq : (posDiagonalSubgroup ι 𝕜 : Set (GL ι 𝕜)) =
      range (GeneralLinearGroup.diagonal : (ι → 𝕜ˣ) → GL ι 𝕜) ∩
      {g : GL ι 𝕜 | ∀ i, 0 ≤ (g : Matrix ι ι 𝕜) i i} := by
    ext g
    rw [Set.mem_inter_iff, mem_range_diagGL_iff]
    constructor
    · intro hg
      have hd := coe_eq_diagonal_of_mem_posDiagonalSubgroup hg
      exact ⟨by rw [hd]; exact isDiag_diagonal _,
        fun i ↦ (apply_diag_pos_of_mem_posDiagonalSubgroup hg i).le⟩
    · rintro ⟨hdiag, hpos⟩
      exact mem_posDiagonalSubgroup_iff.mpr ⟨_, fun i ↦
        (hpos i).lt_of_ne (isUnit_apply_of_isDiag hdiag i).ne_zero.symm,
        hdiag.diagonal_diag.symm⟩
  rw [heq]
  refine isClosedEmbedding_diagGL.isClosed_range.inter ?_
  simp only [Set.ofPred_forall]
  exact isClosed_iInter fun i ↦ isClosed_le continuous_const (Units.continuous_val.matrix_elem i i)

end TauCeti
