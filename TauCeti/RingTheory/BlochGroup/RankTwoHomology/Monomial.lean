/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Monomial
public import TauCeti.RingTheory.BlochGroup.RankTwoHomology.Basic
import TauCeti.LinearAlgebra.Projectivization.CoordinatePoints
import TauCeti.RepresentationTheory.Homological.GroupHomology.BlockTriangular
import TauCeti.RepresentationTheory.Homological.GroupHomology.Hyperhomology.MapRange
import TauCeti.RepresentationTheory.Homological.GroupHomology.Hyperhomology.ProjectiveLine.Basic

/-!
# The kernel of the rank-two Bloch map

Let `F` be an infinite field. The rank-two Bloch map `ψ : H₃(GL₂(F), ℤ) → B(F)` of
`TauCeti.rankTwoGroupHomologyToBlochGroup` is onto. This file proves that every class in its kernel
comes from the subgroup of monomial matrices, `TauCeti.monomialGL F 2`: those with exactly one
nonzero entry in every row and every column.

A class of the kernel vanishes in the homology of the coinvariants of the complex of ordered
configurations of points of `ℙ¹(F)`. The monomial matrices permute the two points `∞` and `0`, and
the terms of the complex of `{∞, 0}` have the homology of the terms of that of `ℙ¹(F)` in the
degrees `0` and `1`. Indeed, by Shapiro's lemma both are the homology of stabilizers. That of the
pair `(∞, 0)` is the diagonal torus `Fˣ × Fˣ` for both groups. That of the point `0` is the torus in
the monomial matrices and the group of upper triangular matrices in `GL₂(F)`, which has the homology
of the torus as `F` is infinite. This gives the conditions on the degrees `0` and `1` in the
criterion `TauCeti.configurationComplex.mem_range_map_of_groupHomologyToCoinvariants_eq_zero`. The
remaining condition, that `H₁(GL₂(F), C₃) → H₁(GL₂(F), C₂) → H₁(GL₂(F), C₁)` is exact, is
`TauCeti.exact_homologyDifferential_three_two_projectiveLine`.

## Main results

* `TauCeti.ker_rankTwoGroupHomologyToBlochGroup_le_range`: the kernel of the rank-two Bloch map is
  contained in the image of the third homology of the monomial matrices.

## References

* A. A. Suslin, *K₃ of a field and the Bloch group*, Proc. Steklov Inst. Math. 183 (1991),
  217–239, Section 2.
* C. A. Weibel, *The K-book: an introduction to algebraic K-theory*, Graduate Studies in
  Mathematics 145, AMS, 2013, Section VI.5, Theorem 5.7.
-/

public section

noncomputable section

open CategoryTheory MulAction TauCeti.Projectivization TauCeti.groupHomology
  TauCeti.configurationComplex
open _root_.groupHomology (map)
open scoped LinearAlgebra.Projectivization MatrixGroups

universe u

namespace TauCeti

section Comparison

variable (k : Type u) [CommRing k] (F : Type u) [Field F]

/-- For the monomial matrices, the homology with coefficients in the words in `∞` and `0` is that of
the diagonal torus. -/
private theorem isIso_fixedPointMap_torusMonomialGL {n : ℕ} [NeZero n]
    [IsMultiplyPretransitive (monomialGL F 2) (coordinatePoints F) n]
    (w : Fin n ↪ coordinatePoints F) (q : ℕ) :
    IsIso (fixedPointMap k (torusMonomialGL F) w (stabilizer_eq_range_torusMonomialGL w).ge q) := by
  rw [isIso_fixedPointMap_iff]
  let e : Fˣ × Fˣ ≃* stabilizer (monomialGL F 2) w :=
    (MonoidHom.ofInjective torusMonomialGL_injective).trans
      (MulEquiv.subgroupCongr (stabilizer_eq_range_torusMonomialGL w).symm)
  have h : (e : Fˣ × Fˣ →* stabilizer (monomialGL F 2) w) =
      (torusMonomialGL F).codRestrict (stabilizer (monomialGL F 2) w)
        fun t ↦ (stabilizer_eq_range_torusMonomialGL w).ge ⟨t, rfl⟩ :=
    MonoidHom.ext fun t ↦ Subtype.ext <| by
      simp [e, MulEquiv.subgroupCongr_apply, MonoidHom.ofInjective_apply]
  rw [← map_trivial_congr k h]
  exact e.isIso_groupHomology_map k q

/-- If the diagonal torus has the homology of the stabilizer in `GL₂(F)` of a word in `∞` and `0`,
the words in these two points have, for the monomial matrices, the homology which the words in all
points have for `GL₂(F)`. -/
private theorem isIso_map_configurationMap {n : ℕ} [NeZero n]
    [IsMultiplyPretransitive (monomialGL F 2) (coordinatePoints F) n]
    (w : Fin n ↪ coordinatePoints F) (q : ℕ)
    (x : Fin n ↪ ℙ F (Fin 2 → F)) (hw : ∀ c, (w c : ℙ F (Fin 2 → F)) = x c)
    (hx : ((monomialGL F 2).subtype.comp (torusMonomialGL F)).range ≤ stabilizer (GL (Fin 2) F) x)
    [IsIso (fixedPointMap k ((monomialGL F 2).subtype.comp (torusMonomialGL F)) x hx q)] :
    IsIso (map (monomialGL F 2).subtype
      (configurationMap k n (coordinatePointsHom F) coordinatePointsHom_injective) q) := by
  have := isIso_fixedPointMap_torusMonomialGL k F w q
  refine IsIso.of_isIso_fac_left (fixedPointMap_comp_map_res (monomialGL F 2).subtype
    (configurationMap k n (coordinatePointsHom F) coordinatePointsHom_injective)
      (torusMonomialGL F) _ (stabilizer_eq_range_torusMonomialGL w).ge hx 1 ?_ (by simp) q)
  rw [configurationMap_single, one_smul]
  congr 1
  exact Function.Embedding.ext fun c ↦ by
    rw [Function.Embedding.trans_apply, Function.Embedding.coeFn_mk, coordinatePointsHom_apply, hw]

/-- The words with one letter: the stabilizer of `0` in `GL₂(F)` has the homology of the torus. -/
private theorem isIso_map_configurationMap_one [Infinite F] (q : ℕ) :
    IsIso (map (monomialGL F 2).subtype
      (configurationMap k 1 (coordinatePointsHom F) coordinatePointsHom_injective) q) := by
  have hx : ((monomialGL F 2).subtype.comp (torusMonomialGL F)).range ≤
      stabilizer (GL (Fin 2) F) (zeroEmbedding F) := by
    rw [stabilizer_zeroEmbedding]
    rintro _ ⟨t, rfl⟩
    rw [MonoidHom.comp_apply, Subgroup.subtype_apply, coe_torusMonomialGL]
    exact (GL2Borel.torusHom t).property
  have : IsIso (fixedPointMap k _ _ hx q) := by
    rw [isIso_fixedPointMap_iff]
    have := isIso_map_GL2Borel_torusHom (R := F) (k := k) k q
    let e := (MulEquiv.subgroupCongr (stabilizer_zeroEmbedding F)).symm
    have := e.isIso_groupHomology_map k (k := k) q
    have h : (e : GL2Borel F →* stabilizer (GL (Fin 2) F) (zeroEmbedding F)).comp
          GL2Borel.torusHom =
        ((monomialGL F 2).subtype.comp (torusMonomialGL F)).codRestrict
          (stabilizer (GL (Fin 2) F) (zeroEmbedding F)) fun t ↦ hx ⟨t, rfl⟩ :=
      MonoidHom.ext fun t ↦ Subtype.ext <| by
        rw [MonoidHom.comp_apply, MonoidHom.codRestrict_apply]
        dsimp only
        rw [MonoidHom.comp_apply, Subgroup.subtype_apply, coe_torusMonomialGL,
          MonoidHom.coe_ofClass]
        exact MulEquiv.subgroupCongr_symm_apply (stabilizer_zeroEmbedding F) _
    rw [← map_trivial_congr k h, ← map_trivial_comp_map]
    infer_instance
  exact isIso_map_configurationMap k F
    ⟨fun _ ↦ equivCoordinatePoints F 1, Function.injective_of_subsingleton _⟩ q (zeroEmbedding F)
      (by simp) hx

/-- The words with two letters: the stabilizer of `(∞, 0)` in `GL₂(F)` is the torus. -/
private theorem isIso_map_configurationMap_two (q : ℕ) :
    IsIso (map (monomialGL F 2).subtype
      (configurationMap k 2 (coordinatePointsHom F) coordinatePointsHom_injective) q) := by
  have hx : ((monomialGL F 2).subtype.comp (torusMonomialGL F)).range ≤
      stabilizer (GL (Fin 2) F) (inftyZeroEmbedding F) := by
    rintro _ ⟨t, rfl⟩
    rw [mem_stabilizer_iff, MonoidHom.comp_apply, Subgroup.subtype_apply, coe_torusMonomialGL]
    exact torusHom_smul_inftyZeroEmbedding t
  have : IsIso (fixedPointMap k _ _ hx q) := by
    rw [isIso_fixedPointMap_iff]
    have h : ((stabilizerInftyZeroEquiv F).symm : Fˣ × Fˣ →* _) =
        ((monomialGL F 2).subtype.comp (torusMonomialGL F)).codRestrict
          (stabilizer (GL (Fin 2) F) (inftyZeroEmbedding F)) fun t ↦ hx ⟨t, rfl⟩ :=
      MonoidHom.ext fun t ↦ Subtype.ext <| by
        rw [MonoidHom.codRestrict_apply]
        dsimp only
        rw [MonoidHom.comp_apply, Subgroup.subtype_apply, coe_torusMonomialGL,
          ← coe_stabilizerInftyZeroEquiv_symm_apply_eq_torusHom, MonoidHom.coe_ofClass]
    rw [← map_trivial_congr k h]
    exact (stabilizerInftyZeroEquiv F).symm.isIso_groupHomology_map k q
  exact isIso_map_configurationMap k F (equivCoordinatePoints F).toEmbedding q
    (inftyZeroEmbedding F) (by simp) hx

end Comparison

/-- **The kernel of the rank-two Bloch map** (Weibel, K-book, Theorem VI.5.7). For an infinite field
`F`, every class of `H₃(GL₂(F), ℤ)` which goes to zero in the Bloch group `B(F)` comes from
`H₃(M₂, ℤ)`, where `M₂` is the subgroup of monomial matrices. This is the inclusion of the kernel in
the image in the exact sequence `H₃(M₂, ℤ) → H₃(GL₂(F), ℤ) → B(F) → 0`. -/
theorem ker_rankTwoGroupHomologyToBlochGroup_le_range {F : Type} [Field F] [Infinite F] :
    (rankTwoGroupHomologyToBlochGroup F).ker ≤
      (map (monomialGL F 2).subtype (𝟙 (Rep.trivial ℤ (monomialGL F 2) ℤ))
        3).hom.toAddMonoidHom.range := by
  intro y hy
  have hy' : groupHomologyToCoinvariants ℤ (GL (Fin 2) F) (ℙ F (Fin 2 → F)) 3 y = 0 := by
    rw [← EmbeddingLike.map_eq_zero_iff (f := coinvariantsHomologyThreeEquivPreBloch F),
      ← coe_rankTwoGroupHomologyToBlochGroup, AddMonoidHom.mem_ker.1 hy, ZeroMemClass.coe_zero]
  have := isIso_map_configurationMap_one ℤ F 2
  have := isIso_map_configurationMap_one ℤ F 3
  have := isIso_map_configurationMap_two ℤ F 2
  exact mem_range_map_of_groupHomologyToCoinvariants_eq_zero (n := 2) (coordinatePointsHom F)
    coordinatePointsHom_injective
    (fun p q h ↦ by
      obtain ⟨rfl, rfl⟩ : p = 0 ∧ q = 0 := by omega
      exact exact_homologyDifferential_three_two_projectiveLine ℤ F 1)
    inferInstance inferInstance inferInstance hy'

end TauCeti
