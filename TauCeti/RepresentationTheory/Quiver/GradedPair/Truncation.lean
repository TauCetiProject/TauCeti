/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Quiver.GradedPair.Image
public import TauCeti.RepresentationTheory.Quiver.GradedPair.Standard
public import TauCeti.RepresentationTheory.Quiver.Multisegment.Truncation

/-!
# Standard interval operators and right truncation

The actual image of a standard lowering operator is the standard pair of the right truncation.
For a raising operator the same pair must be shifted by one: the image of `[b,e]` has support
`[b+1,e]`. The embeddings send each surviving block to its original occurrence, preserving
multiplicity, grades and the operator. Singleton blocks contribute no image vectors.

`TauCeti.Multisegment.standardImageModel` supplies these explicit models of the actual ranges;
comparison with any chosen image model gives the corresponding graded isomorphisms.

The image dictionary follows Atobe–Kondo–Yasuda, *Local newforms for the general linear groups
over a non-archimedean local field*, §3.1, pp.15–16, and Lemma 3.3.
-/

public section

open Module

namespace TauCeti

namespace StepDirection

/-- The shift turning a right-shortened block into the unshifted image in this direction. -/
def imageShift : StepDirection → ℤ
  | .up => 1
  | .down => 0

@[simp] theorem imageShift_up : up.imageShift = 1 := (rfl)

@[simp] theorem imageShift_down : down.imageShift = 0 := (rfl)

end StepDirection

namespace Multisegment

private noncomputable def imageIndex (m : Multisegment) (d : StepDirection) :
    StandardIndex (rightTruncate m) ↪ StandardIndex m where
  toFun x := StandardIndex.mk (truncationOccurrenceEquiv m x.1).val
    (x.2 + d.imageShift) (by
      rw [occurrenceInterval_truncationOccurrenceEquiv, NonemptyInterval.mem_def]
      have hx := NonemptyInterval.mem_def.mp x.mem_occurrenceInterval
      simp only [IntInterval.fst_extendRight, IntInterval.snd_extendRight]
      cases d <;> simp only [StepDirection.imageShift_up, StepDirection.imageShift_down] <;> omega)
  inj' := by
    intro x y h
    have hi := congrArg Sigma.fst h
    have ha := congrArg (fun z : StandardIndex m ↦ (z.2 : ℤ)) h
    simp only [StandardIndex.fst_mk, StandardIndex.coe_snd_mk] at hi ha
    have hxy := (truncationOccurrenceEquiv m).injective (Subtype.ext hi)
    obtain ⟨i, a⟩ := x
    obtain ⟨j, b⟩ := y
    dsimp only at hxy ha
    subst j
    exact congrArg (Sigma.mk i) (Subtype.ext (by omega))

@[simp] private theorem fst_imageIndex (m : Multisegment) (d : StepDirection)
    (x : StandardIndex (rightTruncate m)) :
    (imageIndex m d x).1 = (truncationOccurrenceEquiv m x.1).val :=
  StandardIndex.fst_mk _ _ _

@[simp] private theorem degree_imageIndex (m : Multisegment) (d : StepDirection)
    (x : StandardIndex (rightTruncate m)) :
    ((imageIndex m d x).2 : ℤ) = x.2 + d.imageShift :=
  StandardIndex.coe_snd_mk _ _ _

/-- Embed the right-truncated standard space into the original space, shifting its degrees by
one in the raising direction and by zero in the lowering direction. -/
noncomputable def standardImageEmbed (m : Multisegment) (d : StepDirection) :
    (standardSpace (rightTruncate m)).Carrier →ₗ[ℂ] (standardSpace m).Carrier :=
  (standardBasis (rightTruncate m)).constr ℂ fun x ↦ standardBasis m (imageIndex m d x)

private theorem standardImageEmbed_basis (m : Multisegment) (d : StepDirection)
    (x : StandardIndex (rightTruncate m)) :
    standardImageEmbed m d (standardBasis (rightTruncate m) x) =
      standardBasis m (imageIndex m d x) :=
  (standardBasis (rightTruncate m)).constr_basis ℂ _ x

/-- The embedding maps each surviving standard vector to its matched original occurrence. -/
@[simp]
theorem standardImageEmbed_standardVector (m : Multisegment) (d : StepDirection)
    {i : Fin (rightTruncate m).card} {a : ℤ}
    (ha : a ∈ occurrenceInterval (rightTruncate m) i) :
    standardImageEmbed m d (standardVector (rightTruncate m) i a) =
      standardVector m (truncationOccurrenceEquiv m i).val (a + d.imageShift) := by
  rw [standardVector_of_mem ha, standardImageEmbed_basis, standardBasis_eq_standardVector]
  simp only [fst_imageIndex, degree_imageIndex, StandardIndex.fst_mk,
    StandardIndex.coe_snd_mk]

/-- The standard image embedding is injective, including for an empty truncation. -/
theorem standardImageEmbed_injective (m : Multisegment) (d : StepDirection) :
    Function.Injective (standardImageEmbed m d) :=
  (standardBasis (rightTruncate m)).injective_constr_of_linearIndependent
    ((standardBasis m).linearIndependent.comp _ (imageIndex m d).injective)

private theorem repr_standardImageEmbed (m : Multisegment) (d : StepDirection)
    (v : (standardSpace (rightTruncate m)).Carrier) :
    (standardBasis m).repr (standardImageEmbed m d v) =
      Finsupp.embDomain (imageIndex m d)
        ((standardBasis (rightTruncate m)).repr v) := by
  have h : (standardBasis m).repr.toLinearMap ∘ₗ standardImageEmbed m d =
      Finsupp.lmapDomain ℂ ℂ (imageIndex m d) ∘ₗ
        (standardBasis (rightTruncate m)).repr.toLinearMap := by
    apply (standardBasis (rightTruncate m)).ext
    intro x
    simp [standardImageEmbed_basis]
  simpa only [LinearMap.comp_apply, LinearEquiv.coe_coe, Finsupp.lmapDomain_apply,
    Finsupp.embDomain_eq_mapDomain] using LinearMap.congr_fun h v

/-- Grade membership is preserved in both directions by the shifted standard image embedding. -/
@[simp]
theorem standardImageEmbed_mem_grade_iff (m : Multisegment) (d : StepDirection)
    (a : ℤ) (v : (standardSpace (rightTruncate m)).Carrier) :
    standardImageEmbed m d v ∈ (standardSpace m).grade a ↔
      v ∈ ((standardSpace (rightTruncate m)).shift d.imageShift).grade a := by
  rw [GradedCoordSpace.mem_grade_shift, mem_grade_standardSpace_iff,
    mem_grade_standardSpace_iff]
  simp only [repr_standardImageEmbed]
  constructor
  · intro h x hx
    have hdeg : ((imageIndex m d x).2 : ℤ) ≠ a := by
      rw [degree_imageIndex]
      omega
    simpa only [Finsupp.embDomain_apply_self] using h (imageIndex m d x) hdeg
  · intro h y hy
    by_cases hmem : y ∈ Set.range (imageIndex m d)
    · obtain ⟨x, rfl⟩ := hmem
      rw [Finsupp.embDomain_apply_self]
      apply h x
      rw [degree_imageIndex] at hy
      omega
    · exact Finsupp.embDomain_of_notMem_range _ _ _ hmem

/-- The standard image embedding intertwines the truncated and original operators. -/
theorem standardImageEmbed_operator (m : Multisegment) (d : StepDirection)
    (v : (standardSpace (rightTruncate m)).Carrier) :
    standardImageEmbed m d ((standardPair (rightTruncate m) d).operator v) =
      (standardPair m d).operator (standardImageEmbed m d v) := by
  have h : standardImageEmbed m d ∘ₗ (standardPair (rightTruncate m) d).operator =
      (standardPair m d).operator ∘ₗ standardImageEmbed m d := by
    apply (standardBasis (rightTruncate m)).ext
    intro x
    simp only [LinearMap.comp_apply, standardPair_operator_standardBasis,
      standardImageEmbed_basis, fst_imageIndex, degree_imageIndex]
    have hx := NonemptyInterval.mem_def.mp x.mem_occurrenceInterval
    by_cases hn : (x.2 : ℤ) + d.step ∈ occurrenceInterval (rightTruncate m) x.1
    · rw [standardImageEmbed_standardVector m d hn]
      congr 1
      ring
    · rw [standardVector_of_notMem hn, map_zero, eq_comm, standardVector_eq_zero_iff,
        occurrenceInterval_truncationOccurrenceEquiv, NonemptyInterval.mem_def]
      rw [NonemptyInterval.mem_def] at hn
      simp only [IntInterval.fst_extendRight, IntInterval.snd_extendRight]
      cases d <;> simp only [StepDirection.step_up, StepDirection.step_down,
        StepDirection.imageShift_up, StepDirection.imageShift_down] at hn ⊢ <;> omega
  exact LinearMap.congr_fun h v

private theorem range_standardImageEmbed_le (m : Multisegment) (d : StepDirection) :
    LinearMap.range (standardImageEmbed m d) ≤ LinearMap.range (standardPair m d).operator := by
  rw [standardImageEmbed, Basis.constr_range, Submodule.span_le]
  rintro _ ⟨x, rfl⟩
  have hx := NonemptyInterval.mem_def.mp x.mem_occurrenceInterval
  have hp : (x.2 : ℤ) + d.imageShift - d.step ∈
      occurrenceInterval m (truncationOccurrenceEquiv m x.1).val := by
    rw [occurrenceInterval_truncationOccurrenceEquiv, NonemptyInterval.mem_def]
    simp only [IntInterval.fst_extendRight, IntInterval.snd_extendRight]
    cases d <;> simp only [StepDirection.step_up, StepDirection.step_down,
      StepDirection.imageShift_up, StepDirection.imageShift_down] <;> omega
  refine ⟨standardVector m (truncationOccurrenceEquiv m x.1).val
    (x.2 + d.imageShift - d.step), ?_⟩
  simp only [standardPair_operator_standardVector d hp, standardBasis_eq_standardVector,
    fst_imageIndex, degree_imageIndex, sub_add_cancel]

private theorem range_operator_le_standardImageEmbed (m : Multisegment) (d : StepDirection) :
    LinearMap.range (standardPair m d).operator ≤ LinearMap.range (standardImageEmbed m d) := by
  rw [← Submodule.map_top, ← (standardBasis m).span_eq, Submodule.map_span, Submodule.span_le]
  rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
  rw [standardPair_operator_standardBasis]
  by_cases hn : (x.2 : ℤ) + d.step ∈ occurrenceInterval m x.1
  · have hx := NonemptyInterval.mem_def.mp x.mem_occurrenceInterval
    have hn' := NonemptyInterval.mem_def.mp hn
    have hlt : (occurrenceInterval m x.1).fst < (occurrenceInterval m x.1).snd := by
      cases d <;> simp only [StepDirection.step_up, StepDirection.step_down] at hn' <;> omega
    obtain ⟨j, hj⟩ := (truncationOccurrenceEquiv m).surjective ⟨x.1, hlt⟩
    have hi : (truncationOccurrenceEquiv m j).val = x.1 := congrArg Subtype.val hj
    have he : occurrenceInterval m x.1 = (occurrenceInterval (rightTruncate m) j).extendRight := by
      rw [← hi, occurrenceInterval_truncationOccurrenceEquiv]
    have hb : (x.2 : ℤ) + d.step - d.imageShift ∈ occurrenceInterval (rightTruncate m) j := by
      simp only [he, IntInterval.fst_extendRight, IntInterval.snd_extendRight] at hx hn'
      rw [NonemptyInterval.mem_def]
      cases d <;> simp only [StepDirection.step_up, StepDirection.step_down,
        StepDirection.imageShift_up, StepDirection.imageShift_down] at hn' ⊢ <;> omega
    refine ⟨standardVector (rightTruncate m) j (x.2 + d.step - d.imageShift), ?_⟩
    rw [standardImageEmbed_standardVector m d hb, hi, sub_add_cancel]
  · rw [standardVector_of_notMem hn]
    exact zero_mem _

/-- The standard image embedding has exactly the actual range of the standard operator. -/
@[simp]
theorem range_standardImageEmbed (m : Multisegment) (d : StepDirection) :
    LinearMap.range (standardImageEmbed m d) = LinearMap.range (standardPair m d).operator :=
  le_antisymm (range_standardImageEmbed_le m d) (range_operator_le_standardImageEmbed m d)

-- Expose the record so its dependent pair and embedding have the explicit truncated-space types.
/-- A concrete actual-image model: right truncation, shifted by one for raising operators and
by zero for lowering operators, embedded into the original occurrence blocks. -/
@[expose] noncomputable def standardImageModel (m : Multisegment) (d : StepDirection) :
    (standardPair m d).ImageModel where
  space := (standardSpace (rightTruncate m)).shift d.imageShift
  pair := (standardPair (rightTruncate m) d).shift d.imageShift
  embed := standardImageEmbed m d
  embed_injective := standardImageEmbed_injective m d
  range_embed := range_standardImageEmbed m d
  embed_mem_grade_iff := standardImageEmbed_mem_grade_iff m d _ _
  embed_operator v := by
    rw [GradedPair.operator_shift]
    exact standardImageEmbed_operator m d v

@[simp]
theorem standardImageModel_space (m : Multisegment) (d : StepDirection) :
    (standardImageModel m d).space = (standardSpace (rightTruncate m)).shift d.imageShift :=
  (rfl)

@[simp]
theorem standardImageModel_pair (m : Multisegment) (d : StepDirection) :
    (standardImageModel m d).pair = (standardPair (rightTruncate m) d).shift d.imageShift :=
  (rfl)

@[simp]
theorem standardImageModel_embed (m : Multisegment) (d : StepDirection) :
    (standardImageModel m d).embed = standardImageEmbed m d :=
  (rfl)

/-- Every actual image model of a standard pair is its right truncation with the direction's
image shift. -/
theorem imageModel_standardPair_isomorphic (m : Multisegment) (d : StepDirection)
    (M : (standardPair m d).ImageModel) :
    M.pair.Isomorphic ((standardPair (rightTruncate m) d).shift d.imageShift) :=
  M.isomorphic (standardImageModel m d)

/-- The actual image of a standard raising operator, shifted by minus one, is the right
truncation of its multisegment. -/
theorem imageModel_standardPair_up_shift_isomorphic (m : Multisegment)
    (M : (standardPair m .up).ImageModel) :
    (M.pair.shift (-1)).Isomorphic (standardPair (rightTruncate m) .up) := by
  have h := (GradedPair.isomorphic_shift_iff (-1)).2
    (imageModel_standardPair_isomorphic m .up M)
  have hshift := GradedPair.isomorphic_shift_shift
    (standardPair (rightTruncate m) .up) 1 (-1)
  exact h.trans (hshift.trans (GradedPair.isomorphic_shift_zero _))

/-- The actual image of a standard lowering operator is the standard pair of the right
truncation, without a shift. -/
theorem imageModel_standardPair_down_isomorphic (m : Multisegment)
    (M : (standardPair m .down).ImageModel) :
    M.pair.Isomorphic (standardPair (rightTruncate m) .down) :=
  (imageModel_standardPair_isomorphic m .down M).trans
    (GradedPair.isomorphic_shift_zero _)

end Multisegment

end TauCeti
