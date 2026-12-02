/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Quiver.GradedPair.Image
public import TauCeti.RepresentationTheory.Quiver.GradedPair.PathRank
import TauCeti.Algebra.DirectSum.Internal

/-!
# Path ranks of image pairs and reconstruction from the image

Let `P = (V, T)` be a raising or lowering pair in direction `d`, with path ranks
`R(a, k) = dim T ^ k (Vₐ)`. The degree-`(a + j d.step)` piece of the actual range of `T ^ j` is
`T ^ j (Vₐ)`, so every coordinate model of that range, and in particular every image model and
every iterated image, has path ranks `R(a, k + j)` read from degree `a + j d.step`.

Consequently the path ranks of a pair consist of its grade dimensions `R(a, 0)` together with the
path ranks of its image (`TauCeti.GradedPair.forall_pathRank_eq_iff`). Two pairs with equal
grade dimensions and graded-isomorphic image pairs therefore have the same path ranks, and since
path ranks determine the interval type of a pair isomorphic to a standard pair, such pairs are
graded-isomorphic as soon as each is isomorphic to some standard pair. Comparing grade
dimensions is essential: the standard raising pairs of `[0, 2] + [1, 1]` and `[0, 2]` have the
same image, of type `[1, 2]`.

For the standard pair of a multisegment `m`, the image of an occurrence `[b, e]` is `[b + 1, e]`
for a raising operator and `[b, e - 1]` for a lowering one. Accordingly the image of the standard
raising pair has the path ranks of the standard raising pair of the right truncation of `m`
translated by one, and the image of the standard lowering pair those of the standard lowering
pair of the right truncation itself.

## Main results

* `TauCeti.GradedPair.range_pow_inf_grade_eq_map`: the degree-`(a + k d.step)` piece of the
  range of `T ^ k` is `T ^ k (Vₐ)`.
* `TauCeti.GradedPair.SubmoduleModel.pathRank_range_pow` and
  `TauCeti.GradedPair.ImageModel.pathRank_add_step`: the path ranks of models of the range of
  `T ^ j`, in particular of image models.
* `TauCeti.GradedPair.forall_pathRank_eq_iff`: two pairs have equal path ranks if and only if
  they have equal grade dimensions and their image pairs have equal path ranks.
* `TauCeti.GradedPair.isomorphic_of_isomorphic_imageModel`: two pairs isomorphic to standard
  pairs, with equal grade dimensions and graded-isomorphic image pairs, are graded-isomorphic.
* `TauCeti.Multisegment.eq_of_isomorphic_imageModel`: a multisegment is determined by its degree
  dimensions and the isomorphism class of the image of its standard pair.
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

/-- The degree-`(a + k * d.step)` piece of the range of `P.operator ^ k` is the image of the
degree-`a` piece under `P.operator ^ k`. -/
theorem range_pow_inf_grade_eq_map (P : GradedPair S d) (a : ℤ) (k : ℕ) :
    LinearMap.range (P.operator ^ k) ⊓ S.grade (a + k * d.step) =
      (S.grade a).map (P.operator ^ k) := by
  classical
  let _ : DirectSum.Decomposition S.grade := S.isInternal_grade.chooseDecomposition
  have hk : LinearMap.IsHomogeneous (P.operator ^ k) S.grade S.grade (k * d.step) := by
    simpa only [nsmul_eq_mul] using P.isHomogeneous.pow k
  refine le_antisymm ?_
    (le_inf LinearMap.map_le_range (Submodule.map_le_iff_le_comap.2 fun _ hx ↦ hk.map_mem hx))
  rintro _ ⟨⟨v, rfl⟩, hv⟩
  -- The degree-`a` component of `v` has the same image as `v` itself.
  have hproj := DirectSum.map_decompose_shift S.grade S.grade
    (P.operator ^ k).toAddMonoidHom (· + k * d.step) (add_left_injective _)
    (fun _ _ hx ↦ hk.map_mem hx) a v
  rw [LinearMap.toAddMonoidHom_coe, DirectSum.decompose_of_mem_same S.grade hv] at hproj
  exact ⟨_, (DirectSum.decompose S.grade v a).property, hproj⟩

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
theorem pathRank_range_pow {j : ℕ} (M : P.SubmoduleModel (LinearMap.range (P.operator ^ j)))
    (a : ℤ) (k : ℕ) : M.pair.pathRank (a + j * d.step) k = P.pathRank a (k + j) := by
  rw [M.pathRank_eq, P.range_pow_inf_grade_eq_map, ← Submodule.map_comp,
    ← Module.End.mul_eq_comp, ← pow_add, pathRank_def]

end SubmoduleModel

/-- An image model has, from degree `a + d.step` in `k` steps, the path rank of the pair from
degree `a` in `k + 1` steps. -/
theorem ImageModel.pathRank_add_step {P : GradedPair S d} (M : P.ImageModel) (a : ℤ) (k : ℕ) :
    M.pair.pathRank (a + d.step) k = P.pathRank a (k + 1) := by
  have h := P.range_pow_inf_grade_eq_map a 1
  rw [pow_one, Nat.cast_one, one_mul] at h
  rw [M.pathRank_eq, h, ← Submodule.map_comp, ← Module.End.mul_eq_comp, ← pow_succ,
    pathRank_def]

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

/-- Reconstruction from the image for pairs of standard type: two pairs in the same direction,
each graded-isomorphic to a standard pair, with equal grade dimensions and graded-isomorphic image
pairs, are graded-isomorphic. -/
theorem isomorphic_of_isomorphic_imageModel {m m' : Multisegment} {P : GradedPair S d}
    {Q : GradedPair T d} (hP : P.Isomorphic (m.standardPair d))
    (hQ : Q.Isomorphic (m'.standardPair d)) (M : P.ImageModel) (N : Q.ImageModel)
    (hdim : ∀ a, finrank ℂ (S.grade a) = finrank ℂ (T.grade a)) (h : M.pair.Isomorphic N.pair) :
    P.Isomorphic Q := by
  have hm : m = m' := Multisegment.eq_of_pathRank_standardPair_eq fun a k ↦ by
    rw [← hP.pathRank_eq, ← hQ.pathRank_eq, pathRank_eq_of_isomorphic_imageModel M N hdim h]
  subst hm
  exact hP.trans hQ.symm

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
