/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Quiver.GradedPair.Image
public import TauCeti.RepresentationTheory.Quiver.GradedPair.PathRank
import TauCeti.Algebra.Module.GradedModule.Internal

/-!
# Path ranks of image pairs

Let `P = (V, T)` be a raising or lowering pair in direction `d`, with path ranks
`R(a, k) = dim T ^ k (Vₐ)`. The degree-`(a + j d.step)` piece of the actual range of `T ^ j` is
`T ^ j (Vₐ)`, so every coordinate model of that range, and in particular every image model and
every iterated image, has path ranks `R(a, k + j)` read from degree `a + j d.step`.

Consequently the path ranks of a pair consist of its grade dimensions `R(a, 0)` together with the
path ranks of its image (`TauCeti.GradedPair.forall_pathRank_eq_iff`). Two pairs with equal
grade dimensions and graded-isomorphic image pairs therefore have the same path ranks; since path
ranks determine a multisegment through its standard pair, a multisegment is determined by its
degree dimensions and the image of its standard pair. Comparing grade dimensions is essential:
the standard raising pairs of `[0, 2] + [1, 1]` and `[0, 2]` have the same image, of type
`[1, 2]`.

For the standard pair of a multisegment `m`, the image of an occurrence `[b, e]` is `[b + 1, e]`
for a raising operator and `[b, e - 1]` for a lowering one. Accordingly the image of the standard
raising pair has the path ranks of the standard raising pair of the right truncation of `m`
translated by one, and the image of the standard lowering pair those of the standard lowering
pair of the right truncation itself.

## Main results

* `TauCeti.GradedPair.SubmoduleModel.pathRank_range_pow` and
  `TauCeti.GradedPair.ImageModel.pathRank_add_step`: the path ranks of models of the range of
  `T ^ j`, in particular of image models.
* `TauCeti.GradedPair.pathRank_iteratedImage`: the path ranks of the iterated images.
* `TauCeti.GradedPair.ImageModel.finrank_grade`: the grade dimensions of an image model are the
  ranks of the degree-one components of `T`.
* `TauCeti.GradedPair.ImageModel.isomorphic_of_linearEquiv`: a graded intertwining equivalence of
  the actual ranges of two pairs makes their image models isomorphic.
* `TauCeti.GradedPair.forall_pathRank_eq_iff`: two pairs have equal path ranks if and only if
  they have equal grade dimensions and their image pairs have equal path ranks.
* `TauCeti.GradedPair.pathRank_eq_of_isomorphic_imageModel`: two pairs with equal grade
  dimensions and graded-isomorphic image pairs have equal path ranks.
* `TauCeti.GradedPair.pathRank_eq_of_range_linearEquiv`: the same, with the images given as the
  actual ranges related by a graded intertwining linear equivalence.
* `TauCeti.Multisegment.eq_of_isomorphic_imageModel`: a multisegment is determined by its degree
  dimensions and the isomorphism class of the image of its standard pair;
  `TauCeti.Multisegment.eq_iff_degreeDimension_eq_and_isomorphic_imageModel` is the
  corresponding characterization of equality.
* `TauCeti.Multisegment.pathRank_imageModel_standardPair_up`,
  `TauCeti.Multisegment.pathRank_imageModel_standardPair_down`: path ranks of the images of
  standard pairs.

## References

* H. Atobe, S. Kondo, S. Yasuda, *Local newforms for the general linear groups over a
  non-archimedean local field*, Forum of Mathematics, Pi 10 (2022), e24, §3.1 and Lemma 3.1.
* A. Zelevinsky, *Multisegment duality, canonical bases and total positivity*, Doc. Math. Extra
  Vol. ICM 1998, III, 409–417, §3, formula (2).
-/

public section

open Module

namespace TauCeti

namespace GradedPair

variable {S T : GradedCoordSpace} {d : StepDirection}

namespace SubmoduleModel

variable {P : GradedPair S d} {W : Submodule ℂ S.Carrier}

/-- The path ranks of a model of `W` are the ranks of the powers of the ambient operator on the
grade intersections `W ⊓ S.grade a`. -/
theorem pathRank_eq (M : P.SubmoduleModel W) (a : ℤ) (k : ℕ) :
    M.pair.pathRank a k = finrank ℂ ((W ⊓ S.grade a).map (P.operator ^ k)) := by
  have hcomm : (P.operator ^ k).comp M.embed = M.embed.comp (M.pair.operator ^ k) :=
    Module.End.commute_pow_left_of_commute (LinearMap.ext fun v ↦ (M.embed_operator v).symm) k
  rw [pathRank_def, (Submodule.equivMapOfInjective _ M.embed_injective
      ((M.space.grade a).map (M.pair.operator ^ k))).finrank_eq,
    ← Submodule.map_comp, ← hcomm, Submodule.map_comp, M.map_grade]

/-- A model of the range of `P.operator ^ j` has, from degree `a + j * d.step` in `k` steps, the
path rank of `P` from degree `a` in `k + j` steps. -/
theorem pathRank_range_pow {j : ℕ} (M : P.SubmoduleModel W)
    (hW : W = LinearMap.range (P.operator ^ j)) (a : ℤ) (k : ℕ) :
    M.pair.pathRank (a + j * d.step) k = P.pathRank a (k + j) := by
  let _ : DirectSum.Decomposition S.grade := S.isInternal_grade.chooseDecomposition
  have hj : LinearMap.IsHomogeneous (P.operator ^ j) S.grade S.grade (j * d.step) := by
    simpa only [nsmul_eq_mul] using P.isHomogeneous.pow j
  rw [M.pathRank_eq, hW, inf_comm, ← hj.map_piece_eq_inf_range, ← Submodule.map_comp,
    ← Module.End.mul_eq_comp, ← pow_add, pathRank_def]

end SubmoduleModel

/-- The `j`-th iterated image of a pair has, from degree `a + j * d.step` in `k` steps, the path
rank of the pair from degree `a` in `k + j` steps. -/
theorem pathRank_iteratedImage (P : GradedPair S d) (j : ℕ) (a : ℤ) (k : ℕ) :
    (P.iteratedImage j).pair.pathRank (a + j * d.step) k = P.pathRank a (k + j) :=
  (P.iteratedImage j).pathRank_range_pow rfl a k

/-- An image model has, from degree `a + d.step` in `k` steps, the path rank of the pair from
degree `a` in `k + 1` steps. -/
theorem ImageModel.pathRank_add_step {P : GradedPair S d} (M : P.ImageModel) (a : ℤ) (k : ℕ) :
    M.pair.pathRank (a + d.step) k = P.pathRank a (k + 1) := by
  simpa using M.pathRank_range_pow (j := 1) (by rw [pow_one]) a k

namespace ImageModel

variable {P : GradedPair S d}

/-- The degree-`(a + d.step)` piece of an image model has the dimension of the image of the
degree-`a` piece under the operator. -/
theorem finrank_grade (M : P.ImageModel) (a : ℤ) :
    finrank ℂ (M.space.grade (a + d.step)) = P.pathRank a 1 := by
  rw [← pathRank_zero, M.pathRank_add_step]

/-- A linear equivalence between the actual ranges of two pairs which preserves grade membership
in both directions and intertwines the restricted operators makes any two of their image models
graded-isomorphic. -/
theorem isomorphic_of_linearEquiv {Q : GradedPair T d} (M : P.ImageModel)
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

/-- Two pairs in the same direction have equal path ranks if and only if they have equal grade
dimensions and their image pairs have equal path ranks. -/
theorem forall_pathRank_eq_iff {P : GradedPair S d} {Q : GradedPair T d} (M : P.ImageModel)
    (N : Q.ImageModel) :
    (∀ a k, P.pathRank a k = Q.pathRank a k) ↔
      (∀ a, finrank ℂ (S.grade a) = finrank ℂ (T.grade a)) ∧
        ∀ a k, M.pair.pathRank a k = N.pair.pathRank a k := by
  refine ⟨fun h ↦ ⟨fun a ↦ ?_, fun a k ↦ ?_⟩, fun ⟨hdim, himg⟩ a k ↦ ?_⟩
  · simpa only [pathRank_zero] using h a 0
  · have h' := h (a - d.step) (k + 1)
    rwa [← M.pathRank_add_step, ← N.pathRank_add_step, sub_add_cancel] at h'
  · cases k with
    | zero => simpa only [pathRank_zero] using hdim a
    | succ k => rw [← M.pathRank_add_step, ← N.pathRank_add_step, himg]

/-- Two pairs in the same direction with equal grade dimensions and graded-isomorphic image pairs
have equal path ranks. -/
theorem pathRank_eq_of_isomorphic_imageModel {P : GradedPair S d} {Q : GradedPair T d}
    (M : P.ImageModel) (N : Q.ImageModel)
    (hdim : ∀ a, finrank ℂ (S.grade a) = finrank ℂ (T.grade a)) (h : M.pair.Isomorphic N.pair)
    (a : ℤ) (k : ℕ) : P.pathRank a k = Q.pathRank a k :=
  (forall_pathRank_eq_iff M N).2 ⟨hdim, h.pathRank_eq⟩ a k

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
  pathRank_eq_of_isomorphic_imageModel P.imageModel Q.imageModel hdim
    (P.imageModel.isomorphic_of_linearEquiv Q.imageModel e hgrade hoperator) a k

end GradedPair

namespace Multisegment

variable {m : Multisegment}

/-- A multisegment is determined by its degree dimensions together with the isomorphism class of
the image of its standard pair in either direction. -/
theorem eq_of_isomorphic_imageModel {m' : Multisegment} {d : StepDirection}
    (M : (m.standardPair d).ImageModel) (N : (m'.standardPair d).ImageModel)
    (hdim : ∀ a, degreeDimension m a = degreeDimension m' a) (h : M.pair.Isomorphic N.pair) :
    m = m' :=
  eq_of_pathRank_standardPair_eq <| GradedPair.pathRank_eq_of_isomorphic_imageModel M N
    (fun a ↦ by rw [finrank_grade_standardSpace, finrank_grade_standardSpace, hdim]) h

/-- Two multisegments are equal if and only if they have the same degree dimensions and the
images of their standard pairs in a fixed direction are graded-isomorphic. -/
theorem eq_iff_degreeDimension_eq_and_isomorphic_imageModel {m' : Multisegment}
    {d : StepDirection} :
    m = m' ↔ (∀ a, degreeDimension m a = degreeDimension m' a) ∧
      (m.standardPair d).imageModel.pair.Isomorphic (m'.standardPair d).imageModel.pair := by
  refine ⟨?_, fun ⟨hdim, h⟩ ↦ eq_of_isomorphic_imageModel _ _ hdim h⟩
  rintro rfl
  exact ⟨fun _ ↦ rfl, .refl _⟩

/-- The image of the standard raising pair of `m` has the path ranks of the standard raising pair
of `rightTruncate m` translated by one: the image of an occurrence `[b, e]` is `[b + 1, e]`. -/
theorem pathRank_imageModel_standardPair_up (M : (m.standardPair .up).ImageModel) (a : ℤ)
    (k : ℕ) : M.pair.pathRank a k = ((m.rightTruncate.shift 1).standardPair .up).pathRank a k := by
  have hM := M.pathRank_add_step (a - 1) k
  rw [StepDirection.step_up, sub_add_cancel] at hM
  rw [hM, pathRank_standardPair_up, pathRank_standardPair_up, containCount_shift,
    containCount_rightTruncate _ (by omega)]
  congr 1
  push_cast
  ring

/-- The image of the standard lowering pair of `m` has the path ranks of the standard lowering
pair of `rightTruncate m`: the image of an occurrence `[b, e]` is `[b, e - 1]`. -/
theorem pathRank_imageModel_standardPair_down (M : (m.standardPair .down).ImageModel) (a : ℤ)
    (k : ℕ) : M.pair.pathRank a k = (m.rightTruncate.standardPair .down).pathRank a k := by
  have hM := M.pathRank_add_step (a + 1) k
  rw [StepDirection.step_down, add_neg_cancel_right] at hM
  rw [hM, pathRank_standardPair_down, pathRank_standardPair_down,
    containCount_rightTruncate _ (by omega)]
  congr 1
  push_cast
  ring

end Multisegment

end TauCeti
