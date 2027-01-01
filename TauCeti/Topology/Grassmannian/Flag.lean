/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Grassmannian.Homogeneous
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.CompleteFlag
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperUnitriangular.BruhatCell
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.RelativePosition

/-!
# Forgetting a complete flag down to a plane

The projection from the flag manifold to the Grassmannian selects the unique member of
a prescribed dimension. We use the quotient model of the flag manifold so that the
projection acts directly on Bruhat cells. Over the real or complex numbers each map is
open and quotient and together they embed the flag manifold as the closed locus of chains.
For the compactness instance in these cases, import
`TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.FlagManifold`.

The image of a Bruhat cell is determined by the unordered set of values of its permutation
on the initial segment. These are precisely the jumps in intersection dimension with the
standard flag. The coordinate calculation follows the permutation-matrix argument in
`TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.RelativePosition`.
For the geometric conventions see A. S. Buch, *Notes on Grassmannians*, §2.
-/

public noncomputable section

open Matrix Module Topology

namespace TauCeti.finiteGrassmannian

variable {𝕜 : Type*} {N : ℕ}

section Field

variable [Field 𝕜] (i : Fin (N + 1))

/-- Forget all members of a complete flag except its `i`-plane, including the two endpoints. -/
def flagProjection (x : GL (Fin N) 𝕜 ⧸ upperTriangularGroup (Fin N) 𝕜) :
    finiteGrassmannian 𝕜 i.val N :=
  let F := Submodule.flagEquiv (finrank_fin_fun 𝕜) (flagQuotientEquiv 𝕜 N x)
  ⟨F.val i, F.property.2 i⟩

/-- The underlying subspace is the corresponding term of the increasing chain. -/
theorem coe_flagProjection (x : GL (Fin N) 𝕜 ⧸ upperTriangularGroup (Fin N) 𝕜) :
    (flagProjection i x).val =
      (Submodule.flagEquiv (finrank_fin_fun 𝕜) (flagQuotientEquiv 𝕜 N x)).val i :=
  (rfl)

/-- The fibre over a plane consists of exactly the flags containing it. -/
theorem flagProjection_eq_iff {x : GL (Fin N) 𝕜 ⧸ upperTriangularGroup (Fin N) 𝕜}
    {V : finiteGrassmannian 𝕜 i.val N} :
    flagProjection i x = V ↔ V.val ∈ flagQuotientEquiv 𝕜 N x := by
  have hm : (flagProjection i x).val ∈ flagQuotientEquiv 𝕜 N x := by
    rw [coe_flagProjection]
    apply Submodule.flagEquiv_apply_mem
  refine ⟨fun h ↦ h ▸ hm, fun h ↦ Subtype.ext ?_⟩
  have hi : i.val ≤ finrank 𝕜 (Fin N → 𝕜) := by
    rw [finrank_fin_fun]
    exact Nat.le_of_lt_succ i.isLt
  exact ((flagQuotientEquiv 𝕜 N x).existsUnique_mem_finrank_eq hi).unique
    ⟨hm, (flagProjection i x).property⟩ ⟨h, V.property⟩

/-- On representatives the projection is the orbit map of the standard plane. -/
@[simp] theorem flagProjection_mk (g : GL (Fin N) 𝕜) :
    flagProjection i (QuotientGroup.mk g) = g • standardPlane 𝕜 (Nat.le_of_lt_succ i.isLt) := by
  rw [flagProjection_eq_iff, GeneralLinearGroup.flagQuotientEquiv_mk,
    GeneralLinearGroup.mem_flagOf_iff_span_col, generalLinear_smul_standardPlane, coe_frameSpan]
  refine ⟨i, ?_⟩
  rw [Set.range_comp, Fin.range_castLE]
  rfl

/-- Forgetting commutes with the general linear action. -/
@[simp] theorem flagProjection_smul (g : GL (Fin N) 𝕜)
    (x : GL (Fin N) 𝕜 ⧸ upperTriangularGroup (Fin N) 𝕜) :
    flagProjection i (g • x) = g • flagProjection i x := by
  induction x using QuotientGroup.induction_on with
  | H a => rw [MulAction.Quotient.smul_mk, smul_eq_mul, flagProjection_mk,
      flagProjection_mk, mul_smul]

/-- Every plane extends to a complete flag. -/
theorem flagProjection_surjective : Function.Surjective (flagProjection (𝕜 := 𝕜) i) := by
  intro V
  obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq (GL (Fin N) 𝕜)
    (standardPlane 𝕜 (Nat.le_of_lt_succ i.isLt)) V
  exact ⟨QuotientGroup.mk g, flagProjection_mk i g⟩

/-- On a matrix representative the selected subspace is the image of the standard flag term. -/
theorem coe_flagProjection_mk (g : GL (Fin N) 𝕜) :
    (flagProjection i (QuotientGroup.mk g)).val =
      ((Pi.basisFun 𝕜 (Fin N)).flag i).map g.val.mulVecLin := by
  rw [coe_flagProjection, GeneralLinearGroup.flagQuotientEquiv_mk,
    GeneralLinearGroup.flagOf_def, Submodule.flagEquiv_toFlag]
  exact GeneralLinearGroup.flag_eq_map_of_flagOf_eq_toFlag (GeneralLinearGroup.flagOf_def g) i

/-- Forgetting a permutation flag selects the coordinate plane indexed by the first
`i` values of the permutation. -/
theorem coe_flagProjection_permutationGL (w : Equiv.Perm (Fin N)) :
    (flagProjection i (QuotientGroup.mk (permutationGL (k := 𝕜) w))).val =
      Pi.spanSubset 𝕜 (({l | l.castSucc < i} : Finset (Fin N)).map w.toEmbedding) := by
  rw [coe_flagProjection_mk, Basis.flag, Submodule.map_span, Pi.spanSubset,
    Finset.coe_map, Set.image_image, Set.image_image]
  simp only [mulVecLin_apply, permutationGL_coe, permMatrix_mulVec,
    Pi.basisFun_apply, Pi.single_comp_equiv, Equiv.Perm.inv_def, Equiv.symm_symm,
    Equiv.coe_toEmbedding, Finset.coe_filter, Finset.mem_univ, true_and]

/-- Projecting a Bruhat cell gives the upper triangular orbit of its coordinate plane. -/
theorem image_flagProjection_bruhatCell (w : Equiv.Perm (Fin N)) :
    flagProjection i '' bruhatCell 𝕜 w = MulAction.orbit (upperTriangularGroup (Fin N) 𝕜)
      (flagProjection i (QuotientGroup.mk (permutationGL (k := 𝕜) w))) := by
  rw [bruhatCell_def, Set.image_image]
  ext V
  rw [MulAction.mem_orbit_iff]
  constructor
  · rintro ⟨g, hg, rfl⟩
    obtain ⟨a, ha, b, hb, rfl⟩ := DoubleCoset.mem_doubleCoset.mp hg
    dsimp only
    rw [QuotientGroup.mk_mul_of_mem _ hb, flagProjection_mk, flagProjection_mk, mul_smul]
    exact ⟨⟨a, ha⟩, rfl⟩
  · rintro ⟨a, rfl⟩
    refine ⟨a.val * permutationGL w, DoubleCoset.mem_doubleCoset.mpr
      ⟨a.val, a.property, 1, (upperTriangularGroup _ _).one_mem, (mul_one _).symm⟩, ?_⟩
    dsimp only
    rw [flagProjection_mk, flagProjection_mk, mul_smul]
    rfl

/-- The pivot set of a projected flag remembers the values, but not the order,
of the first `i` entries in its Bruhat permutation. -/
theorem flagPivots_flagProjection {w : Equiv.Perm (Fin N)}
    {x : GL (Fin N) 𝕜 ⧸ upperTriangularGroup (Fin N) 𝕜} (hx : x ∈ bruhatCell 𝕜 w) :
    (Pi.basisFun 𝕜 (Fin N)).flagPivots (flagProjection i x).val =
      ({l | l.castSucc < i} : Finset (Fin N)).map w.toEmbedding := by
  rw [bruhatCell_def] at hx
  obtain ⟨g, hg, rfl⟩ := hx
  rw [coe_flagProjection_mk]
  exact mem_doubleCoset_permutationGL_iff_flagPivots.mp hg i

/-- A plane lifts to a specified Bruhat cell exactly when it has the prescribed pivots. -/
theorem mem_image_flagProjection_bruhatCell_iff {w : Equiv.Perm (Fin N)}
    {V : finiteGrassmannian 𝕜 i.val N} :
    V ∈ flagProjection i '' bruhatCell 𝕜 w ↔
      (Pi.basisFun 𝕜 (Fin N)).flagPivots V.val =
        ({l | l.castSucc < i} : Finset (Fin N)).map w.toEmbedding := by
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact flagPivots_flagProjection i hx
  · obtain ⟨x, rfl⟩ := flagProjection_surjective i V
    obtain ⟨v, hv, _⟩ := existsUnique_mem_bruhatCell x
    intro h
    -- A lift in the cell of v gives a lift in the cell of w because the two
    -- coordinate planes, and hence their upper triangular orbits, agree.
    have he : flagProjection i (QuotientGroup.mk (permutationGL (k := 𝕜) w)) =
        flagProjection i (QuotientGroup.mk (permutationGL (k := 𝕜) v)) := by
      apply Subtype.ext
      rw [coe_flagProjection_permutationGL, coe_flagProjection_permutationGL,
        ← h, flagPivots_flagProjection i hv]
    rw [image_flagProjection_bruhatCell, he, ← image_flagProjection_bruhatCell]
    exact Set.mem_image_of_mem _ hv

/-- The image of a Bruhat cell is the Grassmannian stratum with the indicated
intersection dimensions against the standard flag. -/
theorem mem_image_flagProjection_bruhatCell_iff_finrank {w : Equiv.Perm (Fin N)}
    {V : finiteGrassmannian 𝕜 i.val N} :
    V ∈ flagProjection i '' bruhatCell 𝕜 w ↔
      ∀ j : Fin (N + 1), finrank 𝕜 ↥(V.val ⊓ (Pi.basisFun 𝕜 (Fin N)).flag j) =
        Finset.card {l : Fin N | l.castSucc < i ∧ (w l).castSucc < j} := by
  rw [mem_image_flagProjection_bruhatCell_iff, Basis.flagPivots_eq_iff]
  simp only [Finset.filter_map, Finset.card_map, Finset.filter_filter, Function.comp_apply,
    Equiv.coe_toEmbedding]

/-- A tuple of planes arises from a complete flag exactly when it forms a strict chain. -/
theorem mem_range_pi_flagProjection_iff (V : (j : Fin (N + 1)) → finiteGrassmannian 𝕜 j.val N) :
    V ∈ Set.range (fun x ↦ fun j : Fin (N + 1) ↦ flagProjection j x) ↔
      StrictMono fun j ↦ (V j).val := by
  constructor
  · rintro ⟨x, rfl⟩
    simp only [coe_flagProjection]
    exact (Submodule.flagEquiv (finrank_fin_fun 𝕜) (flagQuotientEquiv 𝕜 N x)).property.1
  · intro h
    obtain ⟨F, hF⟩ := (Submodule.flagEquiv (finrank_fin_fun 𝕜 (n := N))).surjective
      ⟨fun j ↦ (V j).val, h, fun j ↦ (V j).property⟩
    obtain ⟨x, rfl⟩ := (flagQuotientEquiv 𝕜 N).surjective F
    refine ⟨x, funext fun j ↦ Subtype.ext ?_⟩
    dsimp only
    rw [coe_flagProjection, hF]

variable [TopologicalSpace 𝕜] [IsTopologicalRing 𝕜]

@[fun_prop]
theorem continuous_flagProjection : Continuous (flagProjection (𝕜 := 𝕜) i) := by
  apply QuotientGroup.isOpenQuotientMap_mk.continuous_comp_iff.mp
  simp only [Function.comp_def, flagProjection_mk]
  exact continuous_id.smul continuous_const

/-- Each Grassmannian has the quotient topology for its forgetful map from complete flags. -/
theorem isOpenQuotientMap_flagProjection [IsOpenUnits 𝕜] :
    IsOpenQuotientMap (flagProjection (𝕜 := 𝕜) i) := by
  refine ⟨flagProjection_surjective i, continuous_flagProjection i, ?_⟩
  apply IsOpenMap.of_comp QuotientGroup.isOpenQuotientMap_mk.continuous
    QuotientGroup.isOpenQuotientMap_mk.surjective
  simp only [Function.comp_def, flagProjection_mk]
  apply isOpenMap_generalLinear_smul_standardPlane

end Field

/-- The projections together distinguish complete flags. -/
theorem injective_pi_flagProjection [Field 𝕜] :
    Function.Injective (fun x : GL (Fin N) 𝕜 ⧸ upperTriangularGroup (Fin N) 𝕜 ↦
      fun i : Fin (N + 1) ↦ flagProjection i x) := by
  intro x y h
  apply (flagQuotientEquiv 𝕜 N).injective
  apply (Submodule.flagEquiv (finrank_fin_fun 𝕜)).injective
  apply Subtype.ext
  funext i
  rw [← coe_flagProjection, ← coe_flagProjection]
  exact congrArg Subtype.val (congrFun h i)

/-- The flag manifold embeds as a closed subspace of the product of Grassmannians. -/
theorem isClosedEmbedding_pi_flagProjection [Field 𝕜] [TopologicalSpace 𝕜]
    [IsTopologicalRing 𝕜] [T2Space 𝕜]
    [CompactSpace (GL (Fin N) 𝕜 ⧸ upperTriangularGroup (Fin N) 𝕜)] :
    IsClosedEmbedding (fun x : GL (Fin N) 𝕜 ⧸ upperTriangularGroup (Fin N) 𝕜 ↦
      fun i : Fin (N + 1) ↦ flagProjection i x) :=
  (continuous_pi fun i ↦ continuous_flagProjection i).isClosedEmbedding injective_pi_flagProjection

end TauCeti.finiteGrassmannian
