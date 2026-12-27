/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Quiver.GradedPair.Centralizer
import TauCeti.LinearAlgebra.Graded.Intertwiner

/-!
# Surjectivity of restriction to images of graded pairs

An opposite-degree endomorphism of the image of a raising or lowering operator that commutes
with the restricted operator extends to the ambient graded space. The extension theorem
`TauCeti.GradedPair.exists_mem_centralizer_extension` uses the actual range with its induced
grading. Transporting it along the embedding of any image model gives surjectivity of the
linear map `TauCeti.GradedPair.SubmoduleModel.restrictCentralizer`.

Iterating restriction gives a surjection onto the opposite-degree centralizer on every power
image. The embedding formula identifies the resulting operator with the restriction of one
and the same ambient map. This permits simultaneous generic choices on all these images.

## References

* H. Atobe, S. Kondo, S. Yasuda, *Local newforms for the general linear groups over a
  non-archimedean local field*, Forum of Mathematics, Pi 10 (2022), e24, Lemma 3.2 and §3.2.
-/

public noncomputable section

namespace TauCeti.GradedPair

variable {S : GradedCoordSpace} {d : StepDirection}

/-- **Extension from the actual image** (Atobe–Kondo–Yasuda, Lemma 3.2).
Every commuting opposite-degree operator on the range extends to a member of the ambient
centralizer, for either direction. -/
theorem exists_mem_centralizer_extension (P : GradedPair S d)
    (L : Module.End ℂ (LinearMap.range P.operator))
    (hgrade : ∀ (a : ℤ) (v : LinearMap.range P.operator),
      (v : S.Carrier) ∈ S.grade a → (L v : S.Carrier) ∈ S.grade (a - d.step))
    (hcomm : ∀ v : LinearMap.range P.operator,
      L (P.operator.rangeRestrict v) = P.operator.rangeRestrict (L v)) :
    ∃ T ∈ P.centralizer, ∀ v : LinearMap.range P.operator, T v = (L v : S.Carrier) := by
  let G : InternalGrading ℂ S.Carrier ℤ := ⟨S.grade, S.isInternal_grade⟩
  obtain ⟨p, hp⟩ := IsSemisimpleModule.extension_property P.operator.range.subtype
    P.operator.range.injective_subtype .id
  obtain ⟨s, hs⟩ := IsSemisimpleModule.lifting_property P.operator.rangeRestrict
    P.operator.surjective_rangeRestrict .id
  obtain ⟨T, ht, hc, he⟩ := LinearMap.IsHomogeneous.exists_intertwiner_extension
    (G := G) (H := G) (q := -d.step) P.isHomogeneous P.isHomogeneous p hp s hs L
    (LinearMap.isHomogeneous_def.2 fun a v hv ↦ by
      rw [G.mem_submodule_piece] at hv ⊢
      simpa only [sub_eq_add_neg] using hgrade a v hv)
    (LinearMap.ext fun v ↦ by
      simpa only [LinearMap.comp_apply, Submodule.subtype_apply] using hcomm v)
  exact ⟨T, mem_centralizer_iff.2 ⟨ht, hc⟩, he⟩

/-- Restriction onto the opposite centralizer of any coordinate model of the image is
surjective. This includes models of the zero image. -/
theorem SubmoduleModel.restrictCentralizer_surjective {P : GradedPair S d} (M : P.ImageModel) :
    Function.Surjective M.restrictCentralizer := by
  intro L
  let E := M.equiv.conjAlgEquiv ℂ
  let F := E L.val
  have hF (v : M.space.Carrier) : F (M.equiv v) = M.equiv (L.val v) := by
    simp [F, E, LinearEquiv.conjAlgEquiv_apply]
  have hgrade (a : ℤ) (v : LinearMap.range P.operator) (hv : (v : S.Carrier) ∈ S.grade a) :
      (F v : S.Carrier) ∈ S.grade (a - d.step) := by
    obtain ⟨w, rfl⟩ := M.equiv.surjective v
    rw [hF, M.coe_equiv_apply, M.embed_mem_grade_iff, sub_eq_add_neg]
    rw [M.coe_equiv_apply, M.embed_mem_grade_iff] at hv
    exact (isHomogeneous_of_mem_centralizer L.property).map_mem hv
  have hE : E M.pair.operator = P.operator.restrict M.operator_mem := by
    apply LinearMap.ext
    intro v
    simp [E, LinearEquiv.conjAlgEquiv_apply]
  have hcomm (v : LinearMap.range P.operator) :
      F (P.operator.rangeRestrict v) = P.operator.rangeRestrict (F v) := by
    have h := (commute_of_mem_centralizer L.property).map E
    rw [hE, LinearMap.restrict_eq_domRestrict_codRestrict
      (LinearMap.mem_range_self P.operator)] at h
    simpa only [mul_apply_eq_comp, LinearMap.domRestrict_apply] using
      LinearMap.congr_fun h.eq v
  obtain ⟨T, hT, he⟩ := P.exists_mem_centralizer_extension F hgrade hcomm
  refine ⟨⟨T, hT⟩, (M.restrictCentralizer_eq_iff _ _).2 fun v ↦ ?_⟩
  simpa only [hF, M.coe_equiv_apply] using (he (M.equiv v)).symm

variable (P : GradedPair S d)

/-- Every commuting opposite operator on the `k`-th iterated image is the restriction of
one on the ambient space. -/
theorem restrictCentralizerIterated_surjective (k : ℕ) :
    Function.Surjective (P.restrictCentralizerIterated k) := by
  induction k with
  | zero =>
    rw [restrictCentralizerIterated_zero]
    -- The codomain still names the zeroth image, so the identity coercion cannot match.
    change Function.Surjective (LinearMap.id : P.centralizer →ₗ[ℂ] P.centralizer)
    rw [LinearMap.id_coe]
    exact Function.surjective_id
  | succ k ih =>
    rw [restrictCentralizerIterated_succ]
    -- Use the image model as codomain to match the coercion of the composite.
    change Function.Surjective ((P.iteratedImage k).pair.imageModel.restrictCentralizer ∘ₗ
      P.restrictCentralizerIterated k)
    rw [LinearMap.coe_comp]
    exact (P.iteratedImage k).pair.imageModel.restrictCentralizer_surjective.comp ih

end TauCeti.GradedPair
