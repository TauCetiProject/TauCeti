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
  obtain ⟨T, ht, hc, he⟩ := LinearMap.IsHomogeneous.exists_intertwiner_extension
    (G := G) (H := G) (q := -d.step) P.isHomogeneous P.isHomogeneous L
    (fun a v hv ↦ by simpa only [sub_eq_add_neg] using hgrade a v hv) hcomm
  exact ⟨T, mem_centralizer_iff.2 ⟨ht, hc⟩, he⟩

/-- Restriction onto the opposite centralizer of any coordinate model of the image is
surjective. This includes models of the zero image. -/
theorem SubmoduleModel.restrictCentralizer_surjective {P : GradedPair S d} (M : P.ImageModel) :
    Function.Surjective M.restrictCentralizer := by
  intro L
  let F := M.equiv.conj (L : Module.End ℂ M.space.Carrier)
  have hF (v : M.space.Carrier) : F (M.equiv v) = M.equiv (L.val v) := by
    simp [F]
  have hop (v : M.space.Carrier) :
      P.operator.rangeRestrict (M.equiv v) = M.equiv (M.pair.operator v) := by
    apply Subtype.ext
    simp
  have hgrade (a : ℤ) (v : LinearMap.range P.operator) (hv : (v : S.Carrier) ∈ S.grade a) :
      (F v : S.Carrier) ∈ S.grade (a - d.step) := by
    obtain ⟨w, rfl⟩ := M.equiv.surjective v
    rw [hF, M.coe_equiv_apply, M.embed_mem_grade_iff, sub_eq_add_neg]
    rw [M.coe_equiv_apply, M.embed_mem_grade_iff] at hv
    exact (isHomogeneous_of_mem_centralizer L.property).map_mem hv
  have hcomm (v : LinearMap.range P.operator) :
      F (P.operator.rangeRestrict v) = P.operator.rangeRestrict (F v) := by
    obtain ⟨w, rfl⟩ := M.equiv.surjective v
    simp only [hop, hF, apply_operator_of_mem_centralizer L.property]
  obtain ⟨T, hT, he⟩ := P.exists_mem_centralizer_extension F hgrade hcomm
  refine ⟨⟨T, hT⟩, (M.restrictCentralizer_eq_iff _ _).2 fun v ↦ ?_⟩
  simpa only [hF, M.coe_equiv_apply] using (he (M.equiv v)).symm

variable (P : GradedPair S d)

/-- Restrict the same ambient opposite operator successively to the images of the powers
of the operator of `P`, starting with the identity restriction at power zero. -/
def restrictCentralizerIterated :
    (k : ℕ) → P.centralizer →ₗ[ℂ] (P.iteratedImage k).pair.centralizer
  | 0 => LinearMap.id
  | k + 1 => (P.iteratedImage k).pair.imageModel.restrictCentralizer ∘ₗ
      restrictCentralizerIterated k

@[simp]
theorem restrictCentralizerIterated_zero :
    P.restrictCentralizerIterated 0 = LinearMap.id := by
  rw [restrictCentralizerIterated]

/-- Restriction at the next power factors through the current image. -/
@[simp]
theorem restrictCentralizerIterated_succ (k : ℕ) :
    P.restrictCentralizerIterated (k + 1) =
      (P.iteratedImage k).pair.imageModel.restrictCentralizer ∘ₗ
        P.restrictCentralizerIterated k :=
  (rfl)

/-- The embedding onto the range of the `k`-th power intertwines the iterated restriction
with the original opposite operator. -/
@[simp]
theorem embed_restrictCentralizerIterated_apply (k : ℕ) (L : P.centralizer)
    (v : (P.iteratedImage k).space.Carrier) :
    (P.iteratedImage k).embed ((P.restrictCentralizerIterated k L).val v) =
      L.val ((P.iteratedImage k).embed v) := by
  induction k with
  | zero =>
    rw [restrictCentralizerIterated_zero, iteratedImage_zero_embed]
    rfl
  | succ k ih =>
    -- The successor model uses the composite embedding on the very same carrier
    -- as the image model of the previous pair.
    let M := P.iteratedImage k
    rw [restrictCentralizerIterated_succ, iteratedImage_succ_embed]
    exact (congrArg M.embed (M.pair.imageModel.embed_restrictCentralizer_apply
      (P.restrictCentralizerIterated k L) v)).trans (ih (M.pair.imageModel.embed v))

/-- The iterated restriction is uniquely characterized by its action through the embedding
of the power image. -/
theorem restrictCentralizerIterated_eq_iff (k : ℕ) (L : P.centralizer)
    (F : (P.iteratedImage k).pair.centralizer) :
    P.restrictCentralizerIterated k L = F ↔
      ∀ v, (P.iteratedImage k).embed (F.val v) = L.val ((P.iteratedImage k).embed v) := by
  simp only [← P.embed_restrictCentralizerIterated_apply k L,
    (P.iteratedImage k).embed_injective.eq_iff, ← LinearMap.ext_iff, Subtype.val_inj, eq_comm]

/-- Every commuting opposite operator on the `k`-th iterated image is the restriction of
one on the ambient space. -/
theorem restrictCentralizerIterated_surjective (k : ℕ) :
    Function.Surjective (P.restrictCentralizerIterated k) := by
  induction k with
  | zero =>
    rw [restrictCentralizerIterated_zero]
    exact Function.surjective_id
  | succ k ih =>
    rw [restrictCentralizerIterated_succ]
    exact (P.iteratedImage k).pair.imageModel.restrictCentralizer_surjective.comp ih

end TauCeti.GradedPair
