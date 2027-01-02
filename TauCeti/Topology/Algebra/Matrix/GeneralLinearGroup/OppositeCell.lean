/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Block.Triangular
public import Mathlib.Topology.Algebra.IsOpenUnits
public import Mathlib.Topology.Algebra.Ring.Basic
import TauCeti.Topology.Algebra.Group.OpenCell
import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.Basic
import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.UnipotentRadical
import TauCeti.Topology.Instances.Matrix

/-!
# The open cell of opposite parabolic subgroups of `GL_n`

Let `P` be the group of invertible block upper triangular matrices over a commutative topological
ring `R` whose units are open with continuous inversion, for a ranking `b` of the indices, and let
`N'` be the group of block lower unitriangular matrices, which is the unipotent radical of the
opposite parabolic subgroup. Then `(p, n) ↦ p * n` is a homeomorphism of `P × N'` onto an open
subset `P N'` of `GL_n(R)`.

Near `1` the factorization `g = p n` is a block LU factorization of `g⁻¹`: row `i` of the block
lower unitriangular factor is obtained from `g⁻¹` by inverting the diagonal minor on the blocks
before that of `i`, so it depends continuously on `g`.

## Main results

* `TauCeti.leviSubgroup_le_blockTriangularGroup_toDual`: the two opposite parabolic subgroups share
  the Levi subgroup.
* `TauCeti.disjoint_blockTriangularGroup_unitriangularSubgroup_toDual`: `P ∩ N' = 1`, over every
  commutative ring.
* `TauCeti.isOpenEmbedding_blockTriangularGroup_mul_unitriangularSubgroup_toDual`: the cell is
  open.

## References

* W. Casselman, *Introduction to the theory of admissible representations of `p`-adic reductive
  groups* (unpublished notes, 1995), §1.4.
-/

public section

open Filter Matrix OrderDual Topology
open scoped Pointwise

namespace TauCeti

variable {m α : Type*} [Fintype m] [DecidableEq m] [LinearOrder α] (b : m → α)

/-- The block diagonal matrices are block lower triangular: the Levi subgroup of `b` lies in the
opposite parabolic subgroup. -/
theorem leviSubgroup_le_blockTriangularGroup_toDual (R : Type*) [CommRing R] :
    leviSubgroup b R ≤ blockTriangularGroup R (toDual ∘ b) :=
  (leviSubgroup_toDual b R).ge.trans leviSubgroup_le_blockTriangularGroup

/-- A block upper triangular matrix that is block lower unitriangular is the identity. -/
theorem disjoint_blockTriangularGroup_unitriangularSubgroup_toDual (R : Type*) [CommRing R] :
    Disjoint (blockTriangularGroup R b) (unitriangularSubgroup (toDual ∘ b) R) :=
  Subgroup.disjoint_def.2 fun {g} hP hN ↦ Units.ext <| Matrix.ext fun i j ↦ by
    rcases lt_or_ge (b j) (b i) with h | h
    · rw [mem_blockTriangularGroup_iff.1 hP h, Units.val_one,
        Matrix.one_apply_ne (ne_of_apply_ne b h.ne')]
    · exact blockUnitriangular_iff_forall_le.1 ((mem_unitriangularSubgroup _).1 hN) i j h

section Topology

variable {R : Type*} [CommRing R] [TopologicalSpace R]

/-- The entries below the diagonal blocks of the block lower unitriangular matrix `n` such that
`n * M` is block upper triangular. -/
private noncomputable def blockLowerFactor (M : Matrix m m R) : Matrix m m R :=
  of fun i k ↦ if h : b k < b i then
    -((fun j : {j // b j < b i} ↦ M i j) ᵥ*
      (M.toBlock (fun j ↦ b j < b i) (fun j ↦ b j < b i))⁻¹) ⟨k, h⟩ else 0

omit [TopologicalSpace R] in
private theorem blockLowerFactor_one : blockLowerFactor b (1 : Matrix m m R) = 0 := by
  ext i k
  rw [Matrix.zero_apply, blockLowerFactor, of_apply]
  split_ifs with h
  · have : (fun j : {j // b j < b i} ↦ (1 : Matrix m m R) i j) = 0 := funext fun j ↦
      one_apply_ne fun hj ↦ j.property.ne (congrArg b hj).symm
    rw [this, zero_vecMul, Pi.zero_apply, neg_zero]
  · rfl

omit [TopologicalSpace R] in
/-- The block lower unitriangular factor is determined by `M`. -/
private theorem sub_one_eq_blockLowerFactor {M n : Matrix m m R}
    (hM : ∀ i, IsUnit (M.toBlock (fun j ↦ b j < b i) (fun j ↦ b j < b i)).det)
    (hn : n.BlockUnitriangular (toDual ∘ b)) (hnM : (n * M).BlockTriangular b) :
    n - 1 = blockLowerFactor b M := by
  ext i k
  rw [Matrix.sub_apply, blockLowerFactor, of_apply]
  split_ifs with h
  · -- On the columns of rank below `b i`, row `i` of `n * M` vanishes.
    have hrow : (fun j : {j // b j < b i} ↦ n i j) ᵥ*
        M.toBlock (fun j ↦ b j < b i) (fun j ↦ b j < b i) =
          -fun j : {j // b j < b i} ↦ M i j := by
      ext ⟨j, hj⟩
      have h₀ : ∑ l, n i l * M l j = 0 := hnM hj
      rw [← Fintype.sum_subtype_add_sum_subtype fun l ↦ b l < b i] at h₀
      rw [Pi.neg_apply, eq_neg_iff_add_eq_zero, ← h₀]
      refine congrArg₂ (· + ·) rfl ?_
      rw [Finset.sum_eq_single_of_mem ⟨i, lt_irrefl _⟩ (Finset.mem_univ _)]
      · rw [blockUnitriangular_iff_forall_le.1 hn i i le_rfl, one_apply_eq, one_mul]
      · rintro ⟨l, hl⟩ - hli
        rw [blockUnitriangular_iff_forall_le.1 hn i l (toDual_le_toDual.2 (not_lt.1 hl)),
          one_apply_ne fun h ↦ hli (Subtype.ext h.symm), zero_mul]
    have hrow' := congrArg (· ᵥ* (M.toBlock (fun j ↦ b j < b i) (fun j ↦ b j < b i))⁻¹) hrow
    simp only [vecMul_vecMul, mul_nonsing_inv _ (hM i), vecMul_one, neg_vecMul] at hrow'
    rw [one_apply_ne (ne_of_apply_ne b h.ne'), sub_zero]
    exact congrFun hrow' ⟨k, h⟩
  · rw [blockUnitriangular_iff_forall_le.1 hn i k (toDual_le_toDual.2 (not_lt.1 h)), sub_self]

variable [IsTopologicalRing R] [IsOpenUnits R]

private theorem continuousAt_blockLowerFactor :
    ContinuousAt (blockLowerFactor b) (1 : Matrix m m R) := by
  refine continuousAt_pi.2 fun i ↦ continuousAt_pi.2 fun k ↦ ?_
  simp only [blockLowerFactor, of_apply]
  split_ifs with h
  · have hdet : ((1 : Matrix m m R).toBlock (fun j ↦ b j < b i) (fun j ↦ b j < b i)).det =
        ((1 : Rˣ) : R) := by rw [toBlock_one_self, det_one, Units.val_one]
    have hinv : ContinuousAt (fun M : Matrix m m R ↦
        (M.toBlock (fun j ↦ b j < b i) (fun j ↦ b j < b i))⁻¹) 1 :=
      ContinuousAt.comp (g := Inv.inv)
        (continuousAt_matrix_inv _ (hdet ▸ IsOpenUnits.continuousAt_ringInverse 1))
        (continuous_id.matrix_submatrix _ _).continuousAt
    exact (tendsto_finsetSum _ fun (j : {j // b j < b i}) _ ↦
      (continuous_apply_apply i (j : m)).continuousAt.mul
        (continuousAt_pi.1 (continuousAt_pi.1 hinv j) ⟨k, h⟩)).neg
  · exact continuousAt_const

variable (R) in
/-- **The open cell of opposite parabolic subgroups.** Multiplication is a homeomorphism of the
product of the block upper triangular and the block lower unitriangular matrices onto an open subset
of `GL m R`, for every commutative topological ring `R` whose units are open with continuous
inversion, for instance a Hausdorff topological field. -/
theorem isOpenEmbedding_blockTriangularGroup_mul_unitriangularSubgroup_toDual :
    IsOpenEmbedding fun x : blockTriangularGroup R b × unitriangularSubgroup (toDual ∘ b) R ↦
      (x.1 : GL m R) * x.2 := by
  refine Subgroup.isOpenEmbedding_mul_of_forall_nhds
    (disjoint_blockTriangularGroup_unitriangularSubgroup_toDual b R) fun V hV ↦ ?_
  obtain ⟨V', hV', hVV⟩ : ∃ V' ∈ 𝓝 (1 : GL m R), ∀ g ∈ V', ∀ n ∈ V', g * n⁻¹ ∈ V := by
    have h : Tendsto (fun x : GL m R × GL m R ↦ x.1 * x.2⁻¹) (𝓝 (1, 1)) (𝓝 1) :=
      (continuous_fst.mul continuous_snd.inv).tendsto' _ _ (by simp)
    obtain ⟨V₁, h₁, V₂, h₂, h⟩ := mem_nhds_prod_iff.1 (h hV)
    exact ⟨V₁ ∩ V₂, inter_mem h₁ h₂, fun g hg n hn ↦ h (Set.mk_mem_prod hg.1 hn.2)⟩
  -- The block lower unitriangular matrices close to `1` are in `V ∩ V'`.
  have hN : (fun X ↦ (((unitriangularHomeomorph R (toDual ∘ b)).symm X :
      unitriangularSubgroup (toDual ∘ b) R) : GL m R)) ⁻¹' (V ∩ V') ∈ 𝓝 0 :=
    (continuous_subtypeVal.comp (unitriangularHomeomorph R (toDual ∘ b)).symm.continuous).tendsto'
      _ _ (Units.ext (by simp)) (inter_mem hV hV')
  obtain ⟨U, hU, hUV⟩ := (mem_nhds_subtype _ _ _).1 hN
  have hinv : Tendsto (fun g : GL m R ↦ (g⁻¹ : GL m R).val) (𝓝 1) (𝓝 1) :=
    (Units.continuous_val.comp continuous_inv).tendsto' _ _ (by simp)
  have hdet : ∀ᶠ M in 𝓝 (1 : Matrix m m R),
      ∀ i, IsUnit (M.toBlock (fun j ↦ b j < b i) (fun j ↦ b j < b i)).det :=
    eventually_all.2 fun i ↦ ((continuous_id.matrix_submatrix _ _).matrix_det.tendsto' _ 1
      ((congrArg det (toBlock_one_self fun j ↦ b j < b i)).trans det_one)).eventually
        (IsOpenUnits.isOpenEmbedding_unitsVal.isOpen_range.mem_nhds isUnit_one)
  have hU' := (continuousAt_blockLowerFactor (R := R) b).eventually_mem
    (by rwa [blockLowerFactor_one])
  filter_upwards [hV', hinv.eventually hdet, hinv.eventually hU'] with g hg hgd hgU
  obtain ⟨n, hn, hnM⟩ := exists_blockUnitriangular_mul_blockTriangular (g⁻¹ : GL m R).val hgd
  rw [← sub_one_eq_blockLowerFactor b hgd hn hnM] at hgU
  let n' : unitriangularSubgroup (toDual ∘ b) R :=
    ⟨SpecialLinearGroup.toGL ⟨n, hn.det_eq_one⟩, (mem_unitriangularSubgroup _).2 hn⟩
  have hn' : (n' : GL m R) ∈ V ∩ V' := by
    have := hUV (a := unitriangularHomeomorph R (toDual ∘ b) n') (by
      rwa [Set.mem_preimage, coe_unitriangularHomeomorph_apply])
    rwa [Set.mem_preimage, Homeomorph.symm_apply_apply] at this
  have hP : g * (n' : GL m R)⁻¹ ∈ blockTriangularGroup R b := by
    rw [← inv_mem_iff, _root_.mul_inv_rev, inv_inv]
    exact mem_blockTriangularGroup_iff.2 hnM
  exact ⟨_, ⟨hP, hVV g hg _ hn'.2⟩, _, ⟨n'.property, hn'.1⟩, inv_mul_cancel_right _ _⟩

end Topology

end TauCeti
