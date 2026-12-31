/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Module.ModuleTopology
public import Mathlib.Topology.Instances.Matrix
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Block.StrictlyTriangular
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Block.Unipotent
public import TauCeti.Topology.Algebra.Group.Conjugacy
import Mathlib.Topology.Algebra.Group.Matrix
import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.Basic
import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.Block
import TauCeti.Topology.Algebra.Module.ModuleTopology
import TauCeti.Topology.Instances.Matrix

/-!
# The topology of the block upper unitriangular subgroup

Over a commutative topological ring `R`, let `N` be the group of block upper unitriangular matrices
for a ranking `b` of the indices, the unipotent radical of a standard parabolic subgroup `P` of
`GL m R`, and `𝔫` the module of strictly block upper triangular matrices. The map `u ↦ u - 1` is a
homeomorphism from `N` to `𝔫`. It turns conjugation by `p ∈ P` into the linear map
`Ad(p) X = p X p⁻¹`, and left translation by `u ∈ N` into the affine map `X ↦ u X + (u - 1)`.

For two blocks, `N` consists of the matrices `[[1, X], [0, 1]]`, and `X ↦ [[1, X], [0, 1]]` is an
isomorphism of topological groups from the additive group of the rectangular matrices `X` to `N`.

## Main definitions

* `TauCeti.unitriangularHomeomorph R b`: the homeomorphism `u ↦ u - 1`.
* `TauCeti.blockUnipotentHomeomorph R p`: the homeomorphism `X ↦ [[1, X], [0, 1]]` for two blocks;
  `TauCeti.blockUnipotentHomeomorph_add` says that it is a homomorphism.

## Main results

* `TauCeti.isModuleTopology_strictBlockTriangularSubmodule`: the subspace topology of `𝔫` is its
  module topology.
* `TauCeti.unitriangularHomeomorph_normalizerConj`, `TauCeti.unitriangularHomeomorph_mul`:
  conjugation and translation in the coordinate `u - 1`.
* `TauCeti.isClosed_unitriangularSubgroup`: `N` is closed in `GL m R` if the points of `R` are
  closed.
* `TauCeti.locallyCompactSpace_strictBlockTriangularSubmodule`,
  `TauCeti.locallyCompactSpace_unitriangularSubgroup`: `𝔫` and `N` are locally compact if `R` is.
-/

public section

open Matrix

namespace TauCeti

section ModuleTopology

variable {m α : Type*} [Finite m] [LinearOrder α] {R : Type*} [Semiring R] [TopologicalSpace R]
  [IsTopologicalSemiring R] {b : m → α}

/-- The subspace topology on the strictly block upper triangular matrices is the module
topology. -/
instance isModuleTopology_strictBlockTriangularSubmodule :
    IsModuleTopology R (strictBlockTriangularSubmodule R b) :=
  .submodule_of_retraction _ ((strictBlockTriangularEquiv R b).symm.toLinearMap ∘ₗ
    LinearMap.pi fun p ↦ entryLinearMap R R p.val.1 p.val.2)
    fun X ↦ (strictBlockTriangularEquiv R b).symm_apply_eq.2 <| funext fun p ↦ by simp

/-- The module of strictly block upper triangular matrices over a locally compact ring is locally
compact. -/
instance locallyCompactSpace_strictBlockTriangularSubmodule [LocallyCompactSpace R] :
    LocallyCompactSpace (strictBlockTriangularSubmodule R b) :=
  ModuleTopology.locallyCompactSpace (.ofEquivFun (strictBlockTriangularEquiv R b))

end ModuleTopology

variable {m α : Type*} [Fintype m] [DecidableEq m] [LinearOrder α] {R : Type*} [CommRing R]
  [TopologicalSpace R] [IsTopologicalRing R] {b : m → α}

variable (R b) in
/-- **The block upper unitriangular group is homeomorphic to its Lie algebra**, the module of
strictly block upper triangular matrices, by `u ↦ u - 1`. -/
def unitriangularHomeomorph :
    unitriangularSubgroup b R ≃ₜ strictBlockTriangularSubmodule R b where
  toFun u := ⟨(u : GL m R).val - 1, mem_strictBlockTriangularSubmodule.2 fun i j h ↦
    (Matrix.sub_apply _ _ i j).trans <| sub_eq_zero.2 <|
      blockUnitriangular_iff_forall_le.1 ((mem_unitriangularSubgroup b).1 u.property) i j h⟩
  invFun X :=
    have hX : (1 + (X : Matrix m m R)).BlockUnitriangular b :=
      blockUnitriangular_iff_forall_le.2 fun i j h ↦
        (Matrix.add_apply _ _ i j).trans <| by
          rw [mem_strictBlockTriangularSubmodule.1 X.property h, add_zero]
    ⟨SpecialLinearGroup.toGL ⟨1 + (X : Matrix m m R), hX.det_eq_one⟩,
      (mem_unitriangularSubgroup b).2 hX⟩
  left_inv u := Subtype.ext <| Units.ext <| add_sub_cancel _ _
  right_inv X := Subtype.ext <| add_sub_cancel_left _ _
  continuous_toFun := by fun_prop
  continuous_invFun := (SpecialLinearGroup.continuous_toGL.comp
    ((continuous_const.add continuous_subtypeVal).subtype_mk _)).subtype_mk _

@[simp]
theorem coe_unitriangularHomeomorph_apply (u : unitriangularSubgroup b R) :
    (unitriangularHomeomorph R b u : Matrix m m R) = (u : GL m R).val - 1 :=
  (rfl)

@[simp]
theorem coe_unitriangularHomeomorph_symm_apply (X : strictBlockTriangularSubmodule R b) :
    (((unitriangularHomeomorph R b).symm X : unitriangularSubgroup b R) : GL m R).val = 1 + X :=
  (rfl)

/-- In the coordinate `u - 1`, conjugation by a block upper triangular `p` is the adjoint action. -/
theorem unitriangularHomeomorph_normalizerConj (p : blockTriangularGroup R b)
    (u : unitriangularSubgroup b R) :
    unitriangularHomeomorph R b ((unitriangularSubgroup b R).normalizerConj
        (Subgroup.inclusion (blockTriangularGroup_le_normalizer_unitriangularSubgroup R b) p) u) =
      blockRadicalAd R b p (unitriangularHomeomorph R b u) :=
  Subtype.ext <| by simp [Matrix.mul_sub, Matrix.sub_mul, -coe_units_inv]

/-- In the coordinate `u - 1`, left translation by `u` is the affine map `X ↦ u X + (u - 1)`. -/
theorem unitriangularHomeomorph_mul (u v : unitriangularSubgroup b R) :
    unitriangularHomeomorph R b (u * v) =
      ((mem_unitriangularSubgroup b).1 u.property).blockTriangular.strictMulLeftRight
        blockTriangular_one (unitriangularHomeomorph R b v) + unitriangularHomeomorph R b u :=
  Subtype.ext <| by simp [Matrix.mul_sub]

omit [IsTopologicalRing R] in
/-- The block upper unitriangular matrices are closed in the general linear group over a commutative
ring with a topology in which points are closed. -/
theorem isClosed_unitriangularSubgroup [T1Space R] :
    IsClosed (unitriangularSubgroup b R : Set (GL m R)) := by
  have h : (unitriangularSubgroup b R : Set (GL m R)) =
      Units.val ⁻¹' {M : Matrix m m R | ∀ i j, b j ≤ b i → M i j = (1 : Matrix m m R) i j} :=
    Set.ext fun _ ↦ (mem_unitriangularSubgroup b).trans blockUnitriangular_iff_forall_le
  rw [h]
  exact (isClosed_setOfPred_forall_apply_eq (fun i j ↦ b j ≤ b i) 1).preimage Units.continuous_val

/-- The block upper unitriangular group over a locally compact ring is locally compact. -/
instance locallyCompactSpace_unitriangularSubgroup [LocallyCompactSpace R] :
    LocallyCompactSpace (unitriangularSubgroup b R) :=
  (unitriangularHomeomorph R b).isClosedEmbedding.locallyCompactSpace

section TwoBlocks

variable (R) (p : m → Prop) [DecidablePred p]

/-- For the blocks `p` and `¬ p` of indices, the block upper unitriangular group is homeomorphic to
the rectangular matrices `X`, by `X ↦ [[1, X], [0, 1]]`. -/
def blockUnipotentHomeomorph :
    Matrix {i // p i} {i // ¬ p i} R ≃ₜ unitriangularSubgroup (fun i ↦ decide (¬ p i)) R where
  toFun X := ⟨(Equiv.sumCompl p).reindexGL R (upperBlockGL X),
    (mem_unitriangularSubgroup_iff_exists_reindexGL_upperBlockGL p).2 ⟨X, rfl⟩⟩
  invFun u := .of fun i j ↦ (u : GL m R) i j
  left_inv X := by
    ext i j
    simp [coe_reindexGL_sumCompl_upperBlockGL_apply, i.property, j.property]
  right_inv u := by
    obtain ⟨_, hu⟩ := u
    obtain ⟨X, rfl⟩ := (mem_unitriangularSubgroup_iff_exists_reindexGL_upperBlockGL p).1 hu
    congr
    ext i j
    simp [coe_reindexGL_sumCompl_upperBlockGL_apply, i.property, j.property]
  continuous_toFun := (((Equiv.sumCompl p).continuous_reindexGL (R := R)).comp
    continuous_upperBlockGL).subtype_mk _
  continuous_invFun := continuous_matrix fun i j ↦
    (Units.continuous_val.comp continuous_subtypeVal).matrix_elem i.val j.val

variable {R}

/-- The matrix of `blockUnipotentHomeomorph R p X` is `[[1, X], [0, 1]]`. -/
@[simp]
theorem coe_blockUnipotentHomeomorph (X : Matrix {i // p i} {i // ¬ p i} R) :
    (blockUnipotentHomeomorph R p X : GL m R) = (Equiv.sumCompl p).reindexGL R (upperBlockGL X) :=
  (rfl)

/-- The inverse of `blockUnipotentHomeomorph` takes the block with rows in `p` and columns
in `¬ p`. -/
@[simp]
theorem blockUnipotentHomeomorph_symm_apply
    (u : unitriangularSubgroup (fun i ↦ decide (¬ p i)) R) (i : {i // p i}) (j : {i // ¬ p i}) :
    (blockUnipotentHomeomorph R p).symm u i j = (u : GL m R) i j :=
  (rfl)

/-- The map `X ↦ [[1, X], [0, 1]]` is a homomorphism from the additive group of matrices. -/
@[simp]
theorem blockUnipotentHomeomorph_add (X Y : Matrix {i // p i} {i // ¬ p i} R) :
    blockUnipotentHomeomorph R p (X + Y) =
      blockUnipotentHomeomorph R p X * blockUnipotentHomeomorph R p Y :=
  Subtype.ext (by simp)

/-- The matrix `[[1, 0], [0, 1]]` is the identity. -/
@[simp]
theorem blockUnipotentHomeomorph_zero : blockUnipotentHomeomorph R p 0 = 1 :=
  Subtype.ext (by simp)

/-- The inverse of `[[1, X], [0, 1]]` is `[[1, -X], [0, 1]]`. -/
@[simp]
theorem blockUnipotentHomeomorph_neg (X : Matrix {i // p i} {i // ¬ p i} R) :
    blockUnipotentHomeomorph R p (-X) = (blockUnipotentHomeomorph R p X)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by simp [← blockUnipotentHomeomorph_add])

end TwoBlocks

end TauCeti
