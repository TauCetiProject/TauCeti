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
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
import Mathlib.Topology.Algebra.Group.Matrix
import Mathlib.Topology.Maps.Proper.Basic
import TauCeti.Topology.Algebra.Group.Subgroup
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
* `TauCeti.unitriangularInfHomeomorph R b c`: the same map on the matrices that are block upper
  unitriangular for two rankings `b` and `c`.
* `TauCeti.blockUnipotentHomeomorph R p`: the homeomorphism `X ↦ [[1, X], [0, 1]]` for two blocks;
  `TauCeti.blockUnipotentHomeomorph_add` says that it is a homomorphism.

## Main results

* `TauCeti.isModuleTopology_strictBlockTriangularSubmodule`: the subspace topology of `𝔫` is its
  module topology.
* `TauCeti.unitriangularHomeomorph_normalizerConj`, `TauCeti.unitriangularHomeomorph_mul`:
  conjugation and translation in the coordinate `u - 1`.
* `TauCeti.locallyCompactSpace_strictBlockTriangularSubmodule`,
  `TauCeti.locallyCompactSpace_unitriangularSubgroup`: `𝔫` and `N` are locally compact if `R` is.
* `TauCeti.isClosed_unitriangularSubgroup`: `N` is closed in `GL m R` if `R` is a T₁ space.
* `TauCeti.isClosedEmbedding_mk_unitriangularSubgroup`: `N` embeds as a closed subgroup in the
  quotient of `GL m` by its centre; `TauCeti.isClosedEmbedding_mk_upperUnitriangularGroup` is the
  case of the upper unitriangular matrices.
* `TauCeti.isClosed_strictBlockTriangularSubmodule`: the instance that `𝔫` is closed in the space of
  matrices.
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

/-- The module of strictly block upper triangular matrices is closed in the space of matrices. -/
instance isClosed_strictBlockTriangularSubmodule {m α : Type*} [LE α] {R : Type*} [Semiring R]
    [TopologicalSpace R] [T1Space R] {b : m → α} :
    IsClosed (strictBlockTriangularSubmodule R b : Set (Matrix m m R)) := by
  convert isClosed_setOfPred_forall_apply_eq (fun i j ↦ b j ≤ b i) (0 : Matrix m m R) using 1
  ext M
  simp [StrictBlockTriangular]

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

section Inf

variable {β : Type*} [LinearOrder β] {c : m → β}

variable (R b c) in
/-- The matrices that are block upper unitriangular for two rankings `b` and `c` are homeomorphic to
the matrices that are strictly block upper triangular for both, by `u ↦ u - 1`. -/
def unitriangularInfHomeomorph :
    ↥(unitriangularSubgroup b R ⊓ unitriangularSubgroup c R) ≃ₜ
      ↥(strictBlockTriangularSubmodule R b ⊓ strictBlockTriangularSubmodule R c) where
  toFun u := ⟨(u : GL m R).val - 1, (unitriangularHomeomorph R b ⟨u, u.property.1⟩).property,
    (unitriangularHomeomorph R c ⟨u, u.property.2⟩).property⟩
  invFun X := ⟨(unitriangularHomeomorph R b).symm ⟨X, X.property.1⟩, Subtype.property _, by
    rw [show ((unitriangularHomeomorph R b).symm ⟨X, X.property.1⟩ : GL m R) =
      (unitriangularHomeomorph R c).symm ⟨X, X.property.2⟩ from Units.ext (by simp)]
    exact Subtype.property _⟩
  left_inv u := Subtype.ext <| Units.ext <| by simp
  right_inv X := Subtype.ext <| by simp
  continuous_toFun := by fun_prop
  continuous_invFun := (continuous_subtypeVal.comp
    ((unitriangularHomeomorph R b).symm.continuous.comp
      (continuous_subtypeVal.subtype_mk _))).subtype_mk _

@[simp]
theorem coe_unitriangularInfHomeomorph_apply
    (u : ↥(unitriangularSubgroup b R ⊓ unitriangularSubgroup c R)) :
    (unitriangularInfHomeomorph R b c u : Matrix m m R) = (u : GL m R).val - 1 :=
  (rfl)

@[simp]
theorem coe_unitriangularInfHomeomorph_symm_apply
    (X : ↥(strictBlockTriangularSubmodule R b ⊓ strictBlockTriangularSubmodule R c)) :
    ((unitriangularInfHomeomorph R b c).symm X : GL m R).val = 1 + X :=
  (rfl)

/-- In the coordinate `u - 1`, left translation by `u` is the affine map `X ↦ u X + (u - 1)`. -/
theorem coe_unitriangularInfHomeomorph_mul
    (u v : ↥(unitriangularSubgroup b R ⊓ unitriangularSubgroup c R)) :
    (unitriangularInfHomeomorph R b c (u * v) : Matrix m m R) =
      (u : GL m R).val * unitriangularInfHomeomorph R b c v +
        unitriangularInfHomeomorph R b c u := by
  simp [Matrix.mul_sub]

end Inf

variable (R b) in
omit [IsTopologicalRing R] in
/-- The block upper unitriangular group is closed in the general linear group. -/
theorem isClosed_unitriangularSubgroup [T1Space R] :
    IsClosed (unitriangularSubgroup b R : Set (GL m R)) := by
  have h : (unitriangularSubgroup b R : Set (GL m R)) =
      {g : GL m R | ∀ i j, b j ≤ b i → (g : Matrix m m R) i j = (1 : Matrix m m R) i j} :=
    Set.ext fun g ↦ (mem_unitriangularSubgroup b).trans blockUnitriangular_iff_forall_le
  rw [h]
  exact (isClosed_setOfPred_forall_apply_eq (fun i j ↦ b j ≤ b i) 1).preimage Units.continuous_val

/-- The block upper unitriangular group over a locally compact ring is locally compact. -/
instance locallyCompactSpace_unitriangularSubgroup [LocallyCompactSpace R] :
    LocallyCompactSpace (unitriangularSubgroup b R) :=
  (unitriangularHomeomorph R b).isClosedEmbedding.locallyCompactSpace

/-- **The block upper unitriangular matrices embed as a closed subgroup in the quotient of `GL m` by
its centre**, over a Hausdorff commutative topological ring. In particular, the map from this
subgroup to the quotient is proper. -/
theorem isClosedEmbedding_mk_unitriangularSubgroup [T2Space R] (b : m → α) :
    Topology.IsClosedEmbedding fun u : unitriangularSubgroup b R ↦
      ((u : GL m R) : GL m R ⧸ Subgroup.center (GL m R)) := by
  have : IsClosed (Subgroup.center (GL m R) : Set (GL m R)) := Subgroup.isClosed_center
  have hcont : Continuous fun u : unitriangularSubgroup b R ↦
      ((u : GL m R) : GL m R ⧸ Subgroup.center (GL m R)) :=
    QuotientGroup.continuous_mk.comp continuous_subtypeVal
  cases isEmpty_or_nonempty m
  · exact .of_continuous_injective_isClosedMap hcont (Function.injective_of_subsingleton _)
      fun _ _ ↦ (Set.toFinite _).isClosed
  inhabit m
  -- For an index `i`, the map `g ↦ (g⁻¹)ᵢᵢ g` from `GL m` to the matrices is invariant under the
  -- centre and is the identity on the block upper unitriangular matrices.
  let s : GL m R → Matrix m m R := fun g ↦ (g⁻¹).val default default • g.val
  have hs : Continuous s :=
    (Units.continuous_coe_inv.matrix_elem _ _).smul Units.continuous_val
  have hsZ (g z : GL m R) (hz : z ∈ Subgroup.center (GL m R)) : s (g * z) = s g := by
    rw [GeneralLinearGroup.center_eq_range_scalar] at hz
    obtain ⟨c, rfl⟩ := hz
    have h : ((g * GeneralLinearGroup.scalar m c)⁻¹).val default default =
        (c⁻¹ : Rˣ) * (g⁻¹).val default default := by
      rw [_root_.mul_inv_rev, ← map_inv, Units.val_mul]
      simp [GeneralLinearGroup.scalar]
    ext i j
    simp only [s, h]
    simp [GeneralLinearGroup.scalar, mul_comm _ (c : R), mul_left_comm _ (c : R), mul_assoc]
  let t : GL m R ⧸ Subgroup.center (GL m R) → Matrix m m R := Quotient.lift s fun g h hgh ↦ by
    rw [← hsZ g _ (QuotientGroup.leftRel_apply.1 hgh), mul_inv_cancel_left]
  have ht : Continuous t := hs.quotient_lift _
  have ht_mk (g : GL m R) : t g = s g := Quotient.lift_mk _ _ _
  have hN : Topology.IsClosedEmbedding
      (t ∘ fun u : unitriangularSubgroup b R ↦ ((u : GL m R) : GL m R ⧸ Subgroup.center _)) := by
    convert (Homeomorph.addRight (1 : Matrix m m R)).isClosedEmbedding.comp
      (isClosed_strictBlockTriangularSubmodule.isClosedEmbedding_subtypeVal.comp
        (unitriangularHomeomorph R b).isClosedEmbedding) using 1
    ext u : 1
    have hu := blockUnitriangular_iff_forall_le.1
      ((mem_unitriangularSubgroup b).1 (u⁻¹).property) default default le_rfl
    rw [Matrix.one_apply_eq, Subgroup.coe_inv] at hu
    simp [ht_mk, s, hu, -coe_units_inv]
  exact ⟨.of_comp hcont ht hN.isEmbedding,
    (isProperMap_of_comp_of_t2 hcont ht hN.isProperMap).isClosedMap.isClosed_range⟩

/-- **The upper unitriangular matrices embed as a closed subgroup in the quotient of `GL ι` by its
centre**, over a Hausdorff commutative topological ring. This is the case of blocks of size one of
`TauCeti.isClosedEmbedding_mk_unitriangularSubgroup`. -/
theorem isClosedEmbedding_mk_upperUnitriangularGroup [T2Space R] (ι : Type*) [Fintype ι]
    [LinearOrder ι] : Topology.IsClosedEmbedding fun u : upperUnitriangularGroup ι R ↦
      ((u : GL ι R) : GL ι R ⧸ Subgroup.center (GL ι R)) := by
  have h : unitriangularSubgroup id R = upperUnitriangularGroup ι R := by
    ext g
    simp [blockUnitriangular_iff, UpperUnitriangularGroup.mem_iff, isUpperUnitriangular_iff,
      BlockTriangular]
  exact h ▸ isClosedEmbedding_mk_unitriangularSubgroup (R := R) (id : ι → ι)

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
