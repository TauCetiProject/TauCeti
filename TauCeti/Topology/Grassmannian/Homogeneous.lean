/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.IsOpenUnits
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.SubspaceOrbit
public import TauCeti.Topology.Grassmannian.FrameQuotient
public import TauCeti.Topology.Grassmannian.Map
public import TauCeti.Topology.Grassmannian.Plucker
import TauCeti.LinearAlgebra.FiniteDimensional.Stabilizer
import TauCeti.LinearAlgebra.GeneralLinearGroup.SubmoduleOrbit
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Block.Triangular
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.MulVec
import TauCeti.Topology.Algebra.GroupAction.Transitive
import TauCeti.Topology.Instances.Matrix
import TauCeti.Topology.Instances.Matrix.Transpose

/-!
# Finite Grassmannians as homogeneous spaces

The action of an invertible matrix on a plane is its pointwise action on the underlying submodule.
Over an `RCLike` field, the unitary orbit map of the standard coordinate plane is surjective
because it factors through the orthonormal frames.
The stabilizers in the general linear and unitary groups are the block upper triangular
and block diagonal subgroups, respectively.

The general linear orbit map is open when the scalar ring has open units.
Taking the first columns of an invertible matrix is open, as is passing from the resulting
frame to its span.
The quotient homeomorphisms use the orbit-stabilizer API of
`TauCeti.Topology.Algebra.GroupAction.Transitive`. Surjectivity on orthonormal frames is supplied by
`TauCeti.finiteOrthonormalFrame.unitaryMap_standard_surjective`. The equivariance statements
follow the API of `TauCeti.ComplexProjectiveSpace.unitaryQuotientHomeomorph_smul`.
For the complex homogeneous models, see A. S. Buch, *Notes on Grassmannians*, §1.
-/

public section

open Function Matrix Topology
open scoped Pointwise

namespace TauCeti.finiteGrassmannian

section Field

variable {𝕜 : Type*} [Field 𝕜] {r N : ℕ}

/-- An invertible matrix acts on a plane by taking its image. -/
instance : MulAction (GL (Fin N) 𝕜) (finiteGrassmannian 𝕜 r N) where
  smul g V := ⟨g • V.val, (GeneralLinearGroup.finrank_smul_submodule g V.val).trans V.property⟩
  one_smul V := Subtype.ext (one_smul _ V.val)
  mul_smul g h V := Subtype.ext (mul_smul g h V.val)

/-- The Grassmannian action lifts the pointwise action on submodules. -/
@[simp]
theorem coe_generalLinear_smul (g : GL (Fin N) 𝕜) (V : finiteGrassmannian 𝕜 r N) :
    (g • V).val = g • V.val :=
  (rfl)

/-- The general linear group acts pretransitively on planes of any fixed rank. -/
instance instIsPretransitiveGeneralLinear :
    MulAction.IsPretransitive (GL (Fin N) 𝕜) (finiteGrassmannian 𝕜 r N) where
  exists_smul_eq V W :=
    (GeneralLinearGroup.exists_smul_eq_of_finrank_eq (V.property.trans W.property.symm)).imp
      fun g hg ↦ Subtype.ext ((coe_generalLinear_smul g V).trans hg)

/-- The image of a frame span under an invertible matrix is the span of the mapped frame. -/
theorem generalLinear_smul_frameSpan (g : GL (Fin N) 𝕜)
    (f : finiteFullRankFrame 𝕜 r N) :
    g • frameSpan f =
      frameSpan (f.map (GeneralLinearGroup.toLin g).toLinearEquiv.toLinearMap
        (GeneralLinearGroup.toLin g).toLinearEquiv.injective) := by
  rw [frameSpan_map]
  apply Subtype.ext
  rw [coe_generalLinear_smul, coe_map, ← GeneralLinearGroup.toLin_smul_submodule,
    Submodule.units_smul_eq_map_toLinearEquiv]

instance [TopologicalSpace 𝕜] [IsTopologicalRing 𝕜] :
    ContinuousSMul (GL (Fin N) 𝕜) (finiteGrassmannian 𝕜 r N) where
  continuous_smul := by
    apply ((IsOpenQuotientMap.id (X := GL (Fin N) 𝕜)).prodMap
      isOpenQuotientMap_frameSpan).continuous_comp_iff.1
    have h : Continuous fun p : GL (Fin N) 𝕜 × finiteFullRankFrame 𝕜 r N ↦
        p.2.map (GeneralLinearGroup.toLin p.1).toLinearEquiv.toLinearMap
          (GeneralLinearGroup.toLin p.1).toLinearEquiv.injective := by
      refine (continuous_pi fun i ↦ ?_).subtype_mk _
      simpa only [finiteFullRankFrame.coe_map, Function.comp_apply,
        LinearEquiv.coe_toLinearMap, GeneralLinearGroup.toLinearEquiv_toLin_apply] using
        (Units.continuous_val.comp continuous_fst).matrix_mulVec
          (show Continuous fun p : GL (Fin N) 𝕜 × finiteFullRankFrame 𝕜 r N ↦ p.2.val i from
            (continuous_apply i).comp (continuous_subtypeVal.comp continuous_snd))
    exact (continuous_frameSpan.comp h).congr fun p ↦
      (generalLinear_smul_frameSpan p.1 p.2).symm

/-- The general linear stabilizer of the standard plane is the block upper triangular subgroup. -/
theorem mem_stabilizer_standardPlane_generalLinear_iff (h : r ≤ N) (g : GL (Fin N) 𝕜) :
    g ∈ MulAction.stabilizer (GL (Fin N) 𝕜) (standardPlane 𝕜 h) ↔
      ∀ i j : Fin N, j.val < r → r ≤ i.val → (g : Matrix (Fin N) (Fin N) 𝕜) i j = 0 := by
  rw [MulAction.mem_stabilizer_iff, Subtype.ext_iff, coe_generalLinear_smul, coe_standardPlane,
    ← GeneralLinearGroup.toLin_smul_submodule, ← MulAction.mem_stabilizer_iff]
  refine ((Submodule.mem_stabilizer_iff_pointwise_smul_le
    (g := GeneralLinearGroup.toLin g)).trans
      (GeneralLinearGroup.smul_spanSubset_le_spanSubset_iff g)).trans ?_
  simp only [Set.mem_ofPred_eq, not_lt]

/-- The orbit map takes a matrix to the span of its first `r` columns. -/
theorem generalLinear_smul_standardPlane (h : r ≤ N) (g : GL (Fin N) 𝕜) :
    g • standardPlane 𝕜 h = frameSpan
      ⟨g.val.col ∘ Fin.castLE h, (linearIndependent_cols_of_isUnit g.isUnit).comp _
        (Fin.castLE_injective h)⟩ := by
  -- The image of each standard basis vector is the corresponding column of the matrix.
  apply Subtype.ext
  rw [coe_generalLinear_smul, coe_standardPlane, ← GeneralLinearGroup.toLin_smul_submodule,
    Submodule.units_smul_eq_map_toLinearEquiv, coe_frameSpan]
  rw [Pi.spanSubset, Submodule.map_span, ← Fin.range_castLE h, Set.image_image, ← Set.range_comp]
  congr 1
  apply congrArg Set.range
  funext i
  simp only [Function.comp_apply, Pi.basisFun_apply,
    LinearEquiv.coe_toLinearMap, GeneralLinearGroup.toLinearEquiv_toLin_apply,
    Matrix.mulVec_single_one]

section GeneralLinearQuotient

variable [TopologicalSpace 𝕜] [IsTopologicalRing 𝕜] [IsOpenUnits 𝕜]

/-- The orbit map of the standard plane under the general linear group is open. -/
theorem isOpenMap_generalLinear_smul_standardPlane (h : r ≤ N) :
    IsOpenMap fun g : GL (Fin N) 𝕜 ↦ g • standardPlane 𝕜 h := by
  let f (g : GL (Fin N) 𝕜) : finiteFullRankFrame 𝕜 r N :=
    ⟨g.val.col ∘ Fin.castLE h, (linearIndependent_cols_of_isUnit g.isUnit).comp _
      (Fin.castLE_injective h)⟩
  have hcols : IsOpenMap fun A : Matrix (Fin N) (Fin N) 𝕜 ↦ A.col ∘ Fin.castLE h := by
    obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le h
    -- Transpose to put the columns in the outer index, then project to the first block.
    have hopen := isOpenMap_fst.comp
      ((Homeomorph.sumPiEquivProdPi (Fin r) (Fin q) fun _ ↦ Fin (r + q) → 𝕜).isOpenMap.comp
        ((Homeomorph.piCongrLeft finSumFinEquiv).symm.isOpenMap.comp
          (Matrix.transposeHomeomorph (Fin (r + q)) (Fin (r + q)) 𝕜).isOpenMap))
    convert hopen using 1
    funext A i
    -- Evaluating the first component of the sum-product homeomorphism selects the left index.
    change A.col (Fin.castLE h i) =
      (Homeomorph.piCongrLeft finSumFinEquiv).symm (Matrix.transposeHomeomorph _ _ 𝕜 A)
        (.inl i)
    simp only [Homeomorph.piCongrLeft_symm_apply, finSumFinEquiv_apply_left,
      transposeHomeomorph_apply]
    rfl
  have hf : IsOpenMap f :=
    (hcols.comp IsOpenUnits.isOpenEmbedding_unitsVal.isOpenMap).subtype_mk _
  convert isOpenQuotientMap_frameSpan.isOpenMap.comp hf using 1
  funext g
  exact generalLinear_smul_standardPlane h g

/-- The orbit map identifies the quotient by the stabilizer of the standard plane with the
Grassmannian. The stabilizer is the standard parabolic, including the full group in extreme
ranks. -/
noncomputable def generalLinearQuotientHomeomorph (h : r ≤ N) :
    GL (Fin N) 𝕜 ⧸ MulAction.stabilizer (GL (Fin N) 𝕜) (standardPlane 𝕜 h) ≃ₜ
      finiteGrassmannian 𝕜 r N :=
  (quotientStabilizerEquiv _ _).toHomeomorphOfContinuousOpen
    (continuous_quotientStabilizerEquiv _ _ (continuous_id.smul continuous_const))
    (QuotientGroup.isOpenQuotientMap_mk.isOpenMap_iff.2 <| by
      simpa only [Function.comp_def, quotientStabilizerEquiv_mk] using
        isOpenMap_generalLinear_smul_standardPlane (𝕜 := 𝕜) h)

/-- The general linear quotient homeomorphism sends the coset of `g` to the image of the
standard plane under `g`. -/
@[simp]
theorem generalLinearQuotientHomeomorph_mk (h : r ≤ N) (g : GL (Fin N) 𝕜) :
    generalLinearQuotientHomeomorph h (QuotientGroup.mk g) = g • standardPlane 𝕜 h :=
  quotientStabilizerEquiv_mk _ _ g

/-- The general linear quotient model intertwines left multiplication and the action on planes. -/
theorem generalLinearQuotientHomeomorph_smul (h : r ≤ N) (g : GL (Fin N) 𝕜)
    (x : GL (Fin N) 𝕜 ⧸ MulAction.stabilizer (GL (Fin N) 𝕜) (standardPlane 𝕜 h)) :
    generalLinearQuotientHomeomorph h (g • x) = g • generalLinearQuotientHomeomorph h x :=
  quotientStabilizerEquiv_smul _ _ g x

end GeneralLinearQuotient

end Field

section StarField

variable {𝕜 : Type*} [Field 𝕜] [StarRing 𝕜] {r N : ℕ}

/-- The unitary group acts through its inclusion in the general linear group. -/
instance : MulAction (unitaryGroup (Fin N) 𝕜) (finiteGrassmannian 𝕜 r N) :=
  MulAction.compHom _ Unitary.toUnits

instance [TopologicalSpace 𝕜] [IsTopologicalRing 𝕜] [ContinuousStar 𝕜] :
    ContinuousSMul (unitaryGroup (Fin N) 𝕜) (finiteGrassmannian 𝕜 r N) :=
  MulAction.continuousSMul_compHom Unitary.continuous_toUnits

/-- On underlying subspaces the unitary action is the pointwise action of the associated
invertible matrix. -/
@[simp]
theorem coe_unitary_smul (g : unitaryGroup (Fin N) 𝕜) (V : finiteGrassmannian 𝕜 r N) :
    (g • V).val = Unitary.toUnits g • V.val :=
  coe_generalLinear_smul (Unitary.toUnits g) V

/-- The unitary stabilizer is the unitary part of the parabolic stabilizer. -/
theorem unitary_stabilizer_standardPlane_eq_comap (h : r ≤ N) :
    MulAction.stabilizer (unitaryGroup (Fin N) 𝕜) (standardPlane 𝕜 h) =
      (MulAction.stabilizer (GL (Fin N) 𝕜) (standardPlane 𝕜 h)).comap Unitary.toUnits := by
  ext g
  simp only [Subgroup.mem_comap, MulAction.mem_stabilizer_iff,
    Subtype.ext_iff, coe_unitary_smul, coe_generalLinear_smul]

/-- A unitary matrix fixes the standard plane exactly when its lower-left block vanishes. -/
theorem mem_stabilizer_standardPlane_unitary_iff {q : ℕ}
    (g : unitaryGroup (Fin (r + q)) 𝕜) :
    g ∈ MulAction.stabilizer _ (standardPlane 𝕜 (Nat.le_add_right r q)) ↔
      ∀ i : Fin q, ∀ j : Fin r, g.val (Fin.natAdd r i) (Fin.castAdd q j) = 0 := by
  rw [unitary_stabilizer_standardPlane_eq_comap, Subgroup.mem_comap,
    mem_stabilizer_standardPlane_generalLinear_iff]
  simp [Fin.forall_fin_add]

/-- The unitary stabilizer is the block-diagonal copy of `U(r) × U(q)` in `U(r + q)`. -/
theorem mem_stabilizer_standardPlane_unitary_iff_exists_blocks {q : ℕ}
    (g : unitaryGroup (Fin (r + q)) 𝕜) :
    g ∈ MulAction.stabilizer _ (standardPlane 𝕜 (Nat.le_add_right r q)) ↔
      ∃ a : unitaryGroup (Fin r) 𝕜, ∃ b : unitaryGroup (Fin q) 𝕜,
        g.val = Matrix.reindex finSumFinEquiv finSumFinEquiv
          (Matrix.fromBlocks a.val 0 0 b.val) := by
  constructor
  · intro hg
    have h₂₁ := (mem_stabilizer_standardPlane_unitary_iff g).1 hg
    have h₁₂ (i : Fin r) (j : Fin q) : g.val (Fin.castAdd q i) (Fin.natAdd r j) = 0 := by
      have hz := (mem_stabilizer_standardPlane_unitary_iff g⁻¹).1 (inv_mem hg) j i
      rw [← Unitary.star_eq_inv, Unitary.coe_star, Matrix.star_eq_conjTranspose,
        Matrix.conjTranspose_apply, star_eq_zero] at hz
      exact hz
    let U : unitaryGroup (Fin r ⊕ Fin q) 𝕜 :=
      ⟨Matrix.reindex finSumFinEquiv.symm finSumFinEquiv.symm g.val,
        Matrix.submatrix_equiv_mem_unitary.2 g.property⟩
    obtain ⟨⟨a, b⟩, hab⟩ := (Matrix.UnitaryGroup.mem_range_sum_iff (U := U)).2
      ⟨Matrix.ext h₁₂, Matrix.ext h₂₁⟩
    have hblocks := congrArg Subtype.val hab
    rw [Matrix.UnitaryGroup.coe_sum] at hblocks
    refine ⟨a, b, ?_⟩
    rw [hblocks]
    exact ((Matrix.reindex finSumFinEquiv finSumFinEquiv).apply_symm_apply g.val).symm
  · rintro ⟨a, b, hab⟩
    apply (mem_stabilizer_standardPlane_unitary_iff g).2
    intro i j
    rw [hab]
    simp [Matrix.reindex_apply]

end StarField

section RCLike

variable {𝕜 : Type*} [RCLike 𝕜] {r N : ℕ}

/-- Taking the span of an orthonormal frame intertwines the two unitary actions. -/
@[simp]
theorem unitary_smul_frameSpan (g : unitaryGroup (Fin N) 𝕜) (f : finiteOrthonormalFrame 𝕜 r N) :
    g • frameSpan f.toFullRankFrame =
      frameSpan (f.unitaryMap g).toFullRankFrame := by
  rw [MulAction.compHom_smul_def Unitary.toUnits, generalLinear_smul_frameSpan]
  congr 1
  apply Subtype.ext
  funext i
  simp [finiteOrthonormalFrame.coe_unitaryMap]

/-- Over an `RCLike` field, the unitary group acts pretransitively on planes of any fixed rank. -/
instance instIsPretransitiveUnitary :
    MulAction.IsPretransitive (unitaryGroup (Fin N) 𝕜) (finiteGrassmannian 𝕜 r N) where
  exists_smul_eq V W := by
    have h := nonempty_iff_le.1 ⟨V⟩
    have hs : Surjective fun g : unitaryGroup (Fin N) 𝕜 ↦ g • standardPlane 𝕜 h := by
      simpa only [Function.comp_def, standardPlane_eq_frameSpan, unitary_smul_frameSpan] using
        frameSpan_toFullRankFrame_surjective.comp
          (finiteOrthonormalFrame.unitaryMap_standard_surjective (𝕜 := 𝕜) h)
    exact (MulAction.IsPretransitive.of_orbit hs).exists_smul_eq V W

/-- The orbit map from the unitary quotient sends the coset of a matrix to the image of the
standard plane. -/
noncomputable def unitaryQuotientHomeomorph (h : r ≤ N) :
    unitaryGroup (Fin N) 𝕜 ⧸ MulAction.stabilizer (unitaryGroup (Fin N) 𝕜) (standardPlane 𝕜 h) ≃ₜ
      finiteGrassmannian 𝕜 r N :=
  quotientStabilizerHomeomorph _ _ (continuous_id.smul continuous_const)

/-- The unitary quotient homeomorphism sends the coset of `g` to the image of the standard
plane under `g`. -/
@[simp]
theorem unitaryQuotientHomeomorph_mk (h : r ≤ N) (g : unitaryGroup (Fin N) 𝕜) :
    unitaryQuotientHomeomorph h (QuotientGroup.mk g) = g • standardPlane 𝕜 h :=
  quotientStabilizerHomeomorph_mk _ _ _ g

/-- The unitary quotient model intertwines left multiplication and the action on planes. -/
theorem unitaryQuotientHomeomorph_smul (h : r ≤ N) (g : unitaryGroup (Fin N) 𝕜)
    (x : unitaryGroup (Fin N) 𝕜 ⧸
      MulAction.stabilizer (unitaryGroup (Fin N) 𝕜) (standardPlane 𝕜 h)) :
    unitaryQuotientHomeomorph h (g • x) = g • unitaryQuotientHomeomorph h x :=
  quotientStabilizerHomeomorph_smul _ _ _ g x

end RCLike

end TauCeti.finiteGrassmannian
