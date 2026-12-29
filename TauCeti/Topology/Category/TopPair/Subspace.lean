/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Category.TopCat.Limits.Pullbacks
public import TauCeti.Topology.Category.TopPair
public import TauCeti.Topology.ContinuousMap.CodRestrict
import TauCeti.Topology.Homeomorph.SetCongr

/-!
# Topological pairs read in a subspace

Let `s ⊆ t ⊆ A` be subsets of a space `X`. The pair `(t, s)` is the same whether `s` and `t` are
read in `X` or in the subspace `A` (`TopPair.ofInclusionPreimageValIso`).

For a map `p : E ⟶ B` and a subset `A ⊆ B`, this identifies the preimages under `p` of subsets of
`A` with their preimages under the restriction `p⁻¹(A) ⟶ A`
(`TopCat.Hom.restrictPreimagePairIso`). Likewise, the base change of `p` along a map `g : U ⟶ B`
with values in `A` is the base change of the restriction `p⁻¹(A) ⟶ A` along the corestriction
`U ⟶ A` of `g`, compatibly with the parts over a subset of `U`
(`TopCat.Hom.pullbackFstPairIso`). So statements about `p` over `A` follow from statements about its
restriction, for instance when `p` is a fibration over `A` only.

## Main definitions

* `TopPair.ofInclusionPreimageValIso`: the pair `(t, s)` read in a subspace `A ⊇ t`.
* `TopCat.Hom.restrictPreimagePairIso`: the pair `(p⁻¹(t), p⁻¹(s))` read over `A ⊇ t`.
* `TopCat.Hom.pullbackFstPairIso`: the base change of `p` along a map with values in `A`, read over
  `A`.
-/

public section

open CategoryTheory Set

universe u

namespace TopPair

variable {X : TopCat.{u}} {A s t : Set X} (hst : s ⊆ t) (htA : t ⊆ A)

/-- The homeomorphism between `t` read in `A` and `t` matches the two copies of `s`. -/
private lemma mem_range_ofInclusion_map_iff_preimageVal (x : (Subtype.val ⁻¹' t : Set A)) :
    x ∈ range (ofInclusion (X := TopCat.of A) (preimage_mono (f := Subtype.val) hst)).map ↔
      Homeomorph.Set.preimageVal htA x ∈ range (ofInclusion hst).map := by
  rw [range_ofInclusion_map, range_ofInclusion_map, Homeomorph.Set.preimageVal_apply]
  -- both sides say that the point of `X` under `x` lies in `s`
  exact Iff.rfl

/-- For nested subsets `s ⊆ t ⊆ A` of a space `X`, the pair `(t, s)` read in the subspace `A` is the
pair `(t, s)` read in `X`. -/
noncomputable def ofInclusionPreimageValIso :
    ofInclusion (X := TopCat.of A) (preimage_mono (f := Subtype.val) hst) ≅ ofInclusion hst :=
  isoOfHomeo (Homeomorph.Set.preimageVal htA) (mem_range_ofInclusion_map_iff_preimageVal hst htA)

/-- Reading the pair `(t, s)` in `X` instead of the subspace `A` does not move points. -/
@[simp]
lemma ofInclusionPreimageValIso_hom_fst_apply (x : (Subtype.val ⁻¹' t : Set A)) :
    Hom.fst (ofInclusionPreimageValIso hst htA).hom x = (⟨x.val.val, x.property⟩ : t) := by
  rw [ofInclusionPreimageValIso]
  exact (isoOfHomeo_hom_fst_apply (P := ofInclusion (X := TopCat.of A) _) (Q := ofInclusion hst)
    (Homeomorph.Set.preimageVal htA) _ x).trans (Homeomorph.Set.preimageVal_apply htA x)

/-- Reading the pair `(t, s)` in the subspace `A` instead of `X` does not move points. -/
@[simp]
lemma ofInclusionPreimageValIso_inv_fst_apply (x : t) :
    Hom.fst (ofInclusionPreimageValIso hst htA).inv x =
      (⟨⟨x.val, htA x.property⟩, x.property⟩ : (Subtype.val ⁻¹' t : Set A)) := by
  rw [ofInclusionPreimageValIso]
  exact (isoOfHomeo_inv_fst_apply (P := ofInclusion (X := TopCat.of A) _) (Q := ofInclusion hst)
    (Homeomorph.Set.preimageVal htA) _ x).trans (Homeomorph.Set.preimageVal_symm_apply htA x)

end TopPair

namespace TopCat.Hom

variable {E B U : TopCat.{u}} (p : E ⟶ B) {A s t : Set B}

/-- For nested subsets `s ⊆ t ⊆ A` of the base of a map `p : E ⟶ B`, the pair `(p⁻¹(t), p⁻¹(s))` is
the same for the restriction `p⁻¹(A) ⟶ A` of `p` and for `p`. -/
noncomputable def restrictPreimagePairIso (hst : s ⊆ t) (htA : t ⊆ A) :
    TopPair.ofInclusion (X := TopCat.of (p ⁻¹' A))
        (preimage_mono (f := TopCat.ofHom (p.hom.restrictPreimage A))
          (preimage_mono (f := Subtype.val) hst)) ≅
      TopPair.ofInclusion (X := E) (preimage_mono (f := p) hst) :=
  TopPair.ofInclusionPreimageValIso (X := E) (preimage_mono hst) (preimage_mono htA)

/-- Reading a pair of preimages in `E` instead of `p⁻¹(A)` does not move points. -/
@[simp]
lemma restrictPreimagePairIso_hom_fst_apply (hst : s ⊆ t) (htA : t ⊆ A)
    (x : (TopCat.ofHom (p.hom.restrictPreimage A) ⁻¹' (Subtype.val ⁻¹' t) : Set (p ⁻¹' A))) :
    TopPair.Hom.fst (restrictPreimagePairIso p hst htA).hom x =
      (⟨x.val.val, x.property⟩ : (p ⁻¹' t : Set E)) :=
  TopPair.ofInclusionPreimageValIso_hom_fst_apply (X := E) (preimage_mono hst) (preimage_mono htA) x

/-- Reading a pair of preimages in `p⁻¹(A)` instead of `E` does not move points. -/
@[simp]
lemma restrictPreimagePairIso_inv_fst_apply (hst : s ⊆ t) (htA : t ⊆ A) (x : (p ⁻¹' t : Set E)) :
    TopPair.Hom.fst (restrictPreimagePairIso p hst htA).inv x =
      (⟨⟨x.val, htA x.property⟩, x.property⟩ :
        (TopCat.ofHom (p.hom.restrictPreimage A) ⁻¹' (Subtype.val ⁻¹' t) : Set (p ⁻¹' A))) :=
  TopPair.ofInclusionPreimageValIso_inv_fst_apply (X := E) (preimage_mono hst) (preimage_mono htA) x

variable (g : U ⟶ B) (hgA : ∀ y, g y ∈ A) (S : Set U)

/-- For a map `g : U ⟶ B` with values in `A`, the base change of `p : E ⟶ B` along `g`, with its
part over a subset `S` of `U`, is the base change of the restriction `p⁻¹(A) ⟶ A` along the
corestriction `U ⟶ A` of `g`. -/
noncomputable def pullbackFstPairIso :
    TopPair.ofSubset (TopCat.pullbackFst g p ⁻¹' S) ≅
      TopPair.ofSubset (TopCat.pullbackFst (TopCat.ofHom (g.hom.codRestrict A hgA))
        (TopCat.ofHom (p.hom.restrictPreimage A)) ⁻¹' S) :=
  TopPair.isoOfHomeo
    { toFun x := ⟨(x.val.1, ⟨x.val.2, mem_preimage.2 (x.property ▸ hgA x.val.1)⟩),
        Subtype.ext ((g.hom.coe_codRestrict_apply A hgA x.val.1).trans x.property)⟩
      invFun x := ⟨(x.val.1, x.val.2.val),
        (g.hom.coe_codRestrict_apply A hgA x.val.1).symm.trans (congrArg Subtype.val x.property)⟩
      left_inv _ := rfl
      right_inv _ := rfl
      continuous_toFun := by fun_prop
      continuous_invFun := ((continuous_fst.comp continuous_subtypeVal).prodMk
        (continuous_subtypeVal.comp (continuous_snd.comp continuous_subtypeVal))).subtype_mk _ }
    fun x ↦ by
      rw [TopPair.range_ofSubset_map, TopPair.range_ofSubset_map]
      -- unfolding the preimages and `TopCat.pullbackFst`, both sides say that `x.val.1 ∈ S`
      exact Iff.rfl

-- The two lemmas below are not `simp` lemmas: `simp` rewrites the type of the ambient map in their
-- left-hand sides, which are then not in simp normal form.
/-- Reading a base change over `A` keeps both coordinates of a point. -/
lemma pullbackFstPairIso_hom_fst_apply (x : {x : U × E // g x.1 = p x.2}) :
    TopPair.Hom.fst (pullbackFstPairIso p g hgA S).hom x =
      (⟨(x.val.1, ⟨x.val.2, mem_preimage.2 (x.property ▸ hgA x.val.1)⟩),
        Subtype.ext ((g.hom.coe_codRestrict_apply A hgA x.val.1).trans x.property)⟩ :
        {x : U × (p ⁻¹' A) // g.hom.codRestrict A hgA x.1 = p.hom.restrictPreimage A x.2}) := by
  rw [pullbackFstPairIso]
  exact TopPair.isoOfHomeo_hom_fst_apply _ _ _

/-- Reading a base change over `B` instead of `A` keeps both coordinates of a point. -/
lemma pullbackFstPairIso_inv_fst_apply
    (x : {x : U × (p ⁻¹' A) // g.hom.codRestrict A hgA x.1 = p.hom.restrictPreimage A x.2}) :
    TopPair.Hom.fst (pullbackFstPairIso p g hgA S).inv x =
      (⟨(x.val.1, x.val.2.val),
        (g.hom.coe_codRestrict_apply A hgA x.val.1).symm.trans (congrArg Subtype.val x.property)⟩ :
        {x : U × E // g x.1 = p x.2}) := by
  rw [pullbackFstPairIso]
  exact TopPair.isoOfHomeo_inv_fst_apply _ _ _

end TopCat.Hom
