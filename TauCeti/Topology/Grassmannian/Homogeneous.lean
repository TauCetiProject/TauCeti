/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.SubspaceOrbit
public import TauCeti.Topology.Grassmannian.FrameQuotient
public import TauCeti.Topology.Grassmannian.Map
import TauCeti.GroupTheory.GroupAction.Stabilizer.Basic
import TauCeti.LinearAlgebra.FiniteDimensional.Stabilizer
import TauCeti.LinearAlgebra.GeneralLinearGroup.SubmoduleOrbit
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Block.Triangular
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.MulVec
import TauCeti.Topology.Algebra.GroupAction.Quotient
import TauCeti.Topology.Grassmannian.StiefelFibration.ForgetLast

/-!
# Finite Grassmannians as homogeneous spaces

The action of an invertible matrix on a plane is its pointwise action on the underlying submodule.
Over an `RCLike` field the orbit map of the standard coordinate plane is a topological quotient
map, because its restriction to the unitary group factors through the orthonormal frames.
The stabilizers in the general linear and unitary groups are the block upper triangular
and block diagonal subgroups, respectively.

The frame orbit map is supplied by
`TauCeti.finiteOrthonormalFrame.isQuotientMap_unitaryMap_standard`. The equivariance statements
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
  rw [MulAction.mem_stabilizer_iff, Subtype.ext_iff, coe_generalLinear_smul, coe_standardPlane]
  have heq : g • Pi.spanSubset 𝕜 {i : Fin N | i.val < r} =
        Pi.spanSubset 𝕜 {i : Fin N | i.val < r} ↔
      g • Pi.spanSubset 𝕜 {i : Fin N | i.val < r} ≤
        Pi.spanSubset 𝕜 {i : Fin N | i.val < r} :=
    ⟨le_of_eq, fun hle ↦ Submodule.pointwise_smul_eq_of_le
      (g := GeneralLinearGroup.toLin g) hle⟩
  rw [heq, GeneralLinearGroup.smul_spanSubset_le_spanSubset_iff]
  simp only [Set.mem_ofPred_eq, not_lt]

end Field

section StarField

variable {𝕜 : Type*} [Field 𝕜] [StarRing 𝕜] {r N : ℕ}

/-- The unitary group acts through its inclusion in the general linear group. -/
instance : MulAction (unitaryGroup (Fin N) 𝕜) (finiteGrassmannian 𝕜 r N) :=
  MulAction.compHom _ Unitary.toUnits

/-- The unitary action on planes is the restriction of the general linear action. -/
theorem unitary_smul_def (g : unitaryGroup (Fin N) 𝕜) (V : finiteGrassmannian 𝕜 r N) :
    g • V = Unitary.toUnits g • V :=
  (rfl)

instance [TopologicalSpace 𝕜] [IsTopologicalRing 𝕜] [ContinuousStar 𝕜] :
    ContinuousSMul (unitaryGroup (Fin N) 𝕜) (finiteGrassmannian 𝕜 r N) :=
  MulAction.continuousSMul_compHom Unitary.continuous_toUnits

/-- The unitary stabilizer is the unitary part of the parabolic stabilizer. -/
theorem unitary_stabilizer_standardPlane_eq_comap (h : r ≤ N) :
    MulAction.stabilizer (unitaryGroup (Fin N) 𝕜) (standardPlane 𝕜 h) =
      (MulAction.stabilizer (GL (Fin N) 𝕜) (standardPlane 𝕜 h)).comap Unitary.toUnits := by
  ext g
  simp only [Subgroup.mem_comap, MulAction.mem_stabilizer_iff, unitary_smul_def]

/-- A unitary matrix fixes the standard plane exactly when its lower-left block vanishes. -/
theorem mem_stabilizer_standardPlane_unitary_iff {q : ℕ}
    (g : unitaryGroup (Fin (r + q)) 𝕜) :
    g ∈ MulAction.stabilizer _ (standardPlane 𝕜 (Nat.le_add_right r q)) ↔
      ∀ i : Fin q, ∀ j : Fin r, g.val (Fin.natAdd r i) (Fin.castAdd q j) = 0 := by
  rw [unitary_stabilizer_standardPlane_eq_comap, Subgroup.mem_comap,
    mem_stabilizer_standardPlane_generalLinear_iff]
  constructor
  · intro h i j
    exact h _ _ j.isLt (by simp)
  · intro h i j hj hi
    refine Fin.addCases (fun a ha ↦ (Nat.not_le.mpr a.isLt ha).elim)
      (fun b _ ↦ ?_) i hi
    exact h b ⟨j.val, hj⟩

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
    let e : unitaryGroup (Fin r ⊕ Fin q) 𝕜 ≃* unitaryGroup (Fin (r + q)) 𝕜 :=
      (Unitary.mapEquiv (.ofClass (reindexStarAlgEquiv ℕ 𝕜 finSumFinEquiv))).toMulEquiv
    let B := e.symm g
    have hB : B ∈ (Matrix.UnitaryGroup.sum :
        unitaryGroup (Fin r) 𝕜 × unitaryGroup (Fin q) 𝕜 →* _).range := by
      apply Matrix.UnitaryGroup.mem_range_sum_iff.2
      exact ⟨Matrix.ext h₁₂, Matrix.ext h₂₁⟩
    obtain ⟨⟨a, b⟩, hab⟩ := hB
    refine ⟨a, b, ?_⟩
    have he : e (Matrix.UnitaryGroup.sum (a, b)) = g :=
      (congrArg e hab).trans (e.apply_symm_apply g)
    have he' := congrArg Subtype.val he.symm
    change g.val = Matrix.reindex finSumFinEquiv finSumFinEquiv
      (Matrix.UnitaryGroup.sum (a, b)).val at he'
    simpa only [Matrix.UnitaryGroup.coe_sum] using he'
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
  rw [unitary_smul_def, generalLinear_smul_frameSpan]
  congr 1
  apply Subtype.ext
  funext i
  simp [finiteOrthonormalFrame.coe_unitaryMap]

/-- The unitary orbit map of the standard plane is a quotient map. -/
theorem isQuotientMap_unitary_smul_standardPlane (h : r ≤ N) :
    IsQuotientMap fun g : unitaryGroup (Fin N) 𝕜 ↦ g • standardPlane 𝕜 h := by
  simpa only [Function.comp_def, standardPlane_eq_frameSpan, unitary_smul_frameSpan] using
    isQuotientMap_frameSpan_toFullRankFrame.comp
      (finiteOrthonormalFrame.isQuotientMap_unitaryMap_standard (𝕜 := 𝕜) h)

/-- The general linear orbit map of the standard plane is a quotient map. -/
theorem isQuotientMap_generalLinear_smul_standardPlane (h : r ≤ N) :
    IsQuotientMap fun g : GL (Fin N) 𝕜 ↦ g • standardPlane 𝕜 h :=
  IsQuotientMap.of_comp Unitary.continuous_toUnits (continuous_id.smul continuous_const)
    (isQuotientMap_unitary_smul_standardPlane h)

/-- A nonempty finite Grassmannian over an `RCLike` field is path connected. -/
theorem pathConnectedSpace (h : r ≤ N) : PathConnectedSpace (finiteGrassmannian 𝕜 r N) := by
  rcases h.lt_or_eq with hlt | rfl
  · let := finiteOrthonormalFrame.pathConnectedSpace (𝕜 := 𝕜) hlt
    exact frameSpan_toFullRankFrame_surjective.pathConnectedSpace
      isQuotientMap_frameSpan_toFullRankFrame.continuous
  · refine ⟨⟨standardPlane 𝕜 le_rfl⟩, fun V W ↦ ?_⟩
    rw [Subsingleton.elim W V]

private theorem orbitQuotientHomeomorph_smul {G X : Type*}
    [Group G] [MulAction G X] [TopologicalSpace G] [TopologicalSpace X] {x : X}
    (hq : IsQuotientMap fun g : G ↦ g • x) (g : G) (a : G ⧸ MulAction.stabilizer G x) :
    let e := hq.quotientGroupHomeomorph
      fun b c ↦ eq_comm.trans (TauCeti.smul_eq_smul_iff_inv_mul_mem_stabilizer x b c)
    e (g • a) = g • e a := by
  induction a using QuotientGroup.induction_on with
  | H b => simp [MulAction.Quotient.smul_mk, smul_eq_mul, mul_smul]

/-- The orbit map identifies the quotient by the stabilizer of the standard plane with the
Grassmannian. The stabilizer is the standard parabolic, including the full group in extreme
ranks. -/
noncomputable def generalLinearQuotientHomeomorph (h : r ≤ N) :
    GL (Fin N) 𝕜 ⧸ MulAction.stabilizer (GL (Fin N) 𝕜) (standardPlane 𝕜 h) ≃ₜ
      finiteGrassmannian 𝕜 r N :=
  (isQuotientMap_generalLinear_smul_standardPlane h).quotientGroupHomeomorph
    fun a b ↦ eq_comm.trans (TauCeti.smul_eq_smul_iff_inv_mul_mem_stabilizer _ a b)

/-- The general linear quotient homeomorphism sends the coset of `g` to the image of the
standard plane under `g`. -/
@[simp]
theorem generalLinearQuotientHomeomorph_mk (h : r ≤ N) (g : GL (Fin N) 𝕜) :
    generalLinearQuotientHomeomorph h (QuotientGroup.mk g) = g • standardPlane 𝕜 h :=
  Topology.IsQuotientMap.quotientGroupHomeomorph_mk _ _ _

/-- The general linear quotient model intertwines left multiplication and the action on planes. -/
theorem generalLinearQuotientHomeomorph_smul (h : r ≤ N) (g : GL (Fin N) 𝕜)
    (x : GL (Fin N) 𝕜 ⧸ MulAction.stabilizer (GL (Fin N) 𝕜) (standardPlane 𝕜 h)) :
    generalLinearQuotientHomeomorph h (g • x) = g • generalLinearQuotientHomeomorph h x :=
  orbitQuotientHomeomorph_smul (isQuotientMap_generalLinear_smul_standardPlane h) g x

/-- The orbit map from the unitary quotient sends the coset of a matrix to the image of the
standard plane. -/
noncomputable def unitaryQuotientHomeomorph (h : r ≤ N) :
    unitaryGroup (Fin N) 𝕜 ⧸ MulAction.stabilizer (unitaryGroup (Fin N) 𝕜) (standardPlane 𝕜 h) ≃ₜ
      finiteGrassmannian 𝕜 r N :=
  (isQuotientMap_unitary_smul_standardPlane h).quotientGroupHomeomorph
    fun a b ↦ eq_comm.trans (TauCeti.smul_eq_smul_iff_inv_mul_mem_stabilizer _ a b)

/-- The unitary quotient homeomorphism sends the coset of `g` to the image of the standard
plane under `g`. -/
@[simp]
theorem unitaryQuotientHomeomorph_mk (h : r ≤ N) (g : unitaryGroup (Fin N) 𝕜) :
    unitaryQuotientHomeomorph h (QuotientGroup.mk g) = g • standardPlane 𝕜 h :=
  Topology.IsQuotientMap.quotientGroupHomeomorph_mk _ _ _

/-- The unitary quotient model intertwines left multiplication and the action on planes. -/
theorem unitaryQuotientHomeomorph_smul (h : r ≤ N) (g : unitaryGroup (Fin N) 𝕜)
    (x : unitaryGroup (Fin N) 𝕜 ⧸
      MulAction.stabilizer (unitaryGroup (Fin N) 𝕜) (standardPlane 𝕜 h)) :
    unitaryQuotientHomeomorph h (g • x) = g • unitaryQuotientHomeomorph h x :=
  orbitQuotientHomeomorph_smul (isQuotientMap_unitary_smul_standardPlane h) g x

end RCLike

end TauCeti.finiteGrassmannian
