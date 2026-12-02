/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Quiver.GradedPair.Image
public import TauCeti.RepresentationTheory.Quiver.GradedPair.PathRank

/-!
# Path ranks of image pairs and reconstruction from the image

For a raising or lowering pair `P = (V, T)` in direction `d`, the degree-`(a + d.step)` piece of
the actual range of `T` is `T (Vₐ)`. Consequently the path ranks of any coordinate model of the
image of `P` are path ranks of `P` itself, moved by one degree and one step:
the rank of `T ^ k` from degree `a + d.step` on the image is the rank of `T ^ (k + 1)` from
degree `a` on `V`. More generally, a model of the range of `T ^ j`, such as the iterated image
`TauCeti.GradedPair.iteratedImage P j`, has the path ranks of `P` moved by `j` degrees and
`j` steps.

Since the path ranks in zero steps are the grade dimensions, the path ranks of `P` are determined
by its grade dimensions together with the path ranks of its image. In particular two pairs in
the same direction with equal grade dimensions and graded-isomorphic image pairs have equal path
ranks. For standard pairs, whose path ranks determine their multisegment, this gives the
reconstruction of a multisegment from its grade dimensions and the isomorphism class of the image
of its standard pair. The grade dimensions cannot be dropped: in the raising direction the
images of the standard pairs of `[0, 2]` and `[0, 2] + [1, 1]` both have type `[1, 2]`.

## Main results

* `TauCeti.GradedPair.SubmoduleModel.pathRank_eq_of_range_pow`: the path ranks of a model of the
  range of `T ^ j` are the path ranks of `P` moved by `j` degrees and `j` steps.
* `TauCeti.GradedPair.ImageModel.pathRank_eq`: the path ranks of an image model are the path
  ranks of `P` moved by one degree and one step.
* `TauCeti.GradedPair.ImageModel.finrank_grade`: the grade dimensions of an image model are the
  ranks of the degree-one components of `T`.
* `TauCeti.GradedPair.ImageModel.isomorphic_of_linearEquiv`: a graded intertwining equivalence of
  the actual ranges of two pairs makes their image models isomorphic.
* `TauCeti.GradedPair.pathRank_eq_of_isomorphic_imageModel`,
  `TauCeti.GradedPair.pathRank_eq_of_range_linearEquiv`: pairs with equal grade dimensions and
  isomorphic images, given as coordinate models or as their actual ranges, have equal path
  ranks.
* `TauCeti.Multisegment.eq_iff_degreeDimension_eq_and_isomorphic_imageModel`: a multisegment is
  determined by its grade dimensions and the image of its standard pair.

## References

* H. Atobe, S. Kondo, S. Yasuda, *Local newforms for the general linear groups over a
  non-archimedean local field*, Forum of Mathematics, Pi 10 (2022), e24, Lemma 3.1.
-/

public section

open Module

namespace TauCeti

namespace GradedPair

variable {S T : GradedCoordSpace} {d : StepDirection}

namespace SubmoduleModel

variable {P : GradedPair S d} {W : Submodule ℂ S.Carrier}

/-- The path ranks of a model of `W` are the dimensions of the images of the grade intersections
`W ⊓ Vₐ` under the powers of the ambient operator. -/
theorem pathRank_eq (M : P.SubmoduleModel W) (a : ℤ) (k : ℕ) :
    M.pair.pathRank a k = finrank ℂ ((W ⊓ S.grade a).map (P.operator ^ k)) := by
  have hcomm : (P.operator ^ k).comp M.embed = M.embed.comp (M.pair.operator ^ k) :=
    Module.End.commute_pow_left_of_commute (LinearMap.ext fun v ↦ (M.embed_operator v).symm) k
  rw [pathRank_def, ← M.map_grade, ← Submodule.map_comp, hcomm, Submodule.map_comp,
    (Submodule.equivMapOfInjective _ M.embed_injective _).finrank_eq]

/-- The path ranks of a model of the range of `P.operator ^ j` are path ranks of `P`: the rank of
the `k`-th power from degree `a + j * d.step` on the model is the rank of the `(j + k)`-th power
from degree `a` on the pair. -/
theorem pathRank_eq_of_range_pow {j : ℕ}
    (M : P.SubmoduleModel (LinearMap.range (P.operator ^ j))) (a : ℤ) (k : ℕ) :
    M.pair.pathRank (a + j * d.step) k = P.pathRank a (j + k) := by
  have hrange : LinearMap.range (P.operator ^ j) ⊓ S.grade (a + j * d.step) =
      (S.grade a).map (P.operator ^ j) := by
    rw [← nsmul_eq_mul]
    exact (P.isHomogeneous.pow j).range_inf_eq_map S.isInternal_grade.submodule_iSup_eq_top
      S.isInternal_grade.submodule_iSupIndep a
  rw [M.pathRank_eq, hrange, ← Submodule.map_comp, ← Module.End.mul_eq_comp, ← pow_add,
    add_comm k j, pathRank_def]

end SubmoduleModel

/-- The path ranks of the `j`-th iterated image of a pair are its path ranks moved by `j` degrees
and `j` steps. -/
theorem pathRank_iteratedImage (P : GradedPair S d) (j : ℕ) (a : ℤ) (k : ℕ) :
    (P.iteratedImage j).pair.pathRank (a + j * d.step) k = P.pathRank a (j + k) :=
  (P.iteratedImage j).pathRank_eq_of_range_pow a k

namespace ImageModel

variable {P : GradedPair S d}

/-- The path ranks of an image model are path ranks of the pair: the rank of the `k`-th power
from degree `a + d.step` on the image is the rank of the `(k + 1)`-st power from degree `a`. -/
theorem pathRank_eq (M : P.ImageModel) (a : ℤ) (k : ℕ) :
    M.pair.pathRank (a + d.step) k = P.pathRank a (k + 1) := by
  have h := SubmoduleModel.pathRank_eq_of_range_pow
    (M.congr (W' := LinearMap.range (P.operator ^ 1)) (by rw [pow_one])) a k
  rwa [SubmoduleModel.congr_pair, Nat.cast_one, one_mul, add_comm 1 k] at h

/-- The degree-`(a + d.step)` piece of an image model has the dimension of the image of the
degree-`a` piece under the operator. -/
theorem finrank_grade (M : P.ImageModel) (a : ℤ) :
    finrank ℂ (M.space.grade (a + d.step)) = P.pathRank a 1 := by
  rw [← pathRank_zero, M.pathRank_eq]

/-- A linear equivalence between the actual ranges of two pairs which preserves grade membership
in both directions and intertwines the restricted operators makes any two of their image models
graded-isomorphic. -/
theorem isomorphic_of_linearEquiv {P : GradedPair S d} {Q : GradedPair T d} (M : P.ImageModel)
    (M' : Q.ImageModel) (e : LinearMap.range P.operator ≃ₗ[ℂ] LinearMap.range Q.operator)
    (hgrade : ∀ (a : ℤ) (v : LinearMap.range P.operator),
      (v : S.Carrier) ∈ S.grade a ↔ (e v : T.Carrier) ∈ T.grade a)
    (hoperator : ∀ v : LinearMap.range P.operator,
      e (P.operator.rangeRestrict (v : S.Carrier)) = Q.operator.rangeRestrict (e v : T.Carrier)) :
    M.pair.Isomorphic M'.pair := by
  -- On the ranges, the model operators are the restricted ambient operators.
  have hM (v : M.space.Carrier) :
      M.equiv (M.pair.operator v) = P.operator.rangeRestrict (M.equiv v : S.Carrier) :=
    Subtype.ext (by simp)
  refine GradedPairEquiv.isomorphic
    { toLinearEquiv := M.equiv.trans (e.trans M'.equiv.symm)
      mem_grade_iff' := fun a v ↦ ?_
      map_operator' := fun v ↦ M'.embed_injective ?_ }
  · rw [← M.embed_mem_grade_iff, ← M'.embed_mem_grade_iff, ← M.coe_equiv_apply, hgrade]
    simp
  · simp only [LinearEquiv.trans_apply, SubmoduleModel.embed_equiv_symm_apply,
      SubmoduleModel.embed_operator, hM, hoperator, LinearMap.rangeRestrict,
      LinearMap.codRestrict_apply]

end ImageModel

/-- Two pairs in the same direction with equal grade dimensions and graded-isomorphic image
models have equal path ranks. -/
theorem pathRank_eq_of_isomorphic_imageModel {P : GradedPair S d} {Q : GradedPair T d}
    (hdim : ∀ a, finrank ℂ (S.grade a) = finrank ℂ (T.grade a)) {M : P.ImageModel}
    {M' : Q.ImageModel} (hM : M.pair.Isomorphic M'.pair) (a : ℤ) (k : ℕ) :
    P.pathRank a k = Q.pathRank a k := by
  cases k with
  | zero => rw [pathRank_zero, pathRank_zero, hdim]
  | succ k => rw [← M.pathRank_eq, ← M'.pathRank_eq, hM.pathRank_eq]

/-- Two pairs in the same direction with equal grade dimensions have equal path ranks as soon as
their actual ranges are related by a linear equivalence preserving grade membership in both
directions and intertwining the restricted operators. -/
theorem pathRank_eq_of_range_linearEquiv {P : GradedPair S d} {Q : GradedPair T d}
    (hdim : ∀ a, finrank ℂ (S.grade a) = finrank ℂ (T.grade a))
    (e : LinearMap.range P.operator ≃ₗ[ℂ] LinearMap.range Q.operator)
    (hgrade : ∀ (a : ℤ) (v : LinearMap.range P.operator),
      (v : S.Carrier) ∈ S.grade a ↔ (e v : T.Carrier) ∈ T.grade a)
    (hoperator : ∀ v : LinearMap.range P.operator,
      e (P.operator.rangeRestrict (v : S.Carrier)) = Q.operator.rangeRestrict (e v : T.Carrier))
    (a : ℤ) (k : ℕ) : P.pathRank a k = Q.pathRank a k :=
  pathRank_eq_of_isomorphic_imageModel hdim
    (P.imageModel.isomorphic_of_linearEquiv Q.imageModel e hgrade hoperator) a k

end GradedPair

namespace Multisegment

variable {m m' : Multisegment} {d : StepDirection}

/-- A multisegment is determined by its grade dimensions together with the isomorphism class of
the image of its standard pair in either direction. -/
theorem eq_of_degreeDimension_eq_of_isomorphic_imageModel
    (hdim : ∀ a, degreeDimension m a = degreeDimension m' a)
    {M : (standardPair m d).ImageModel} {M' : (standardPair m' d).ImageModel}
    (hM : M.pair.Isomorphic M'.pair) : m = m' :=
  eq_of_pathRank_standardPair_eq <|
    GradedPair.pathRank_eq_of_isomorphic_imageModel (by simpa using hdim) hM

/-- Two multisegments are equal if and only if they have the same grade dimensions and the images
of their standard pairs in a fixed direction are graded-isomorphic. -/
theorem eq_iff_degreeDimension_eq_and_isomorphic_imageModel :
    m = m' ↔ (∀ a, degreeDimension m a = degreeDimension m' a) ∧
      ((standardPair m d).imageModel.pair.Isomorphic (standardPair m' d).imageModel.pair) := by
  refine ⟨?_, fun ⟨hdim, hM⟩ ↦ eq_of_degreeDimension_eq_of_isomorphic_imageModel hdim hM⟩
  rintro rfl
  exact ⟨fun _ ↦ rfl, .refl _⟩

end Multisegment

end TauCeti
