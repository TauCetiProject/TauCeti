/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Species.Necessity.Criterion
public import TauCeti.RepresentationTheory.Species.Necessity.Index

/-!
# Necessity of a dimension sequence in finite type

Suppose an additive functor between finite-dimensional vector spaces over division rings
admits a chain of successive left adjoints. If the set of indecomposable dimensions has
size `d` and there are at least `d` coefficients, the first `d` multipliers form a dimension
sequence. The source simple is the last branch. Applying the same argument to the
next functor identifies the following vector as the negative sink simple.

In particular, given sufficiently many adjoints, finiteness of the set of dimensions
alone implies finite representation type. The number of isomorphism classes then equals
the number of distinct dimensions. The existence of the adjoints is a separate issue.

## Reference

P. Dowbor, C. M. Ringel and D. Simson, *Hereditary artinian rings of finite
representation type*, LNM 832 (1980), Proposition 1.
-/

public section

open CategoryTheory Comma TauCeti.DimensionSequence

universe u

namespace TauCeti.Species

variable {D E : Type u} [DivisionRing D] [DivisionRing E]
    {F : FGModuleCat.{u} D ⥤ FGModuleCat.{u} E} [F.Additive] {l : List ℕ}

/-- The dimension vectors form a finite set of size bounded by the number of
isomorphism classes when the representation category is of finite type. -/
theorem finite_indecomposableVectors_and_ncard_le
    (hf : Finite (Skeleton (ObjectProperty.FullSubcategory
      (Indecomposable (C := Comma F (𝟭 _)))))) :
    (indecomposableVectors F).Finite ∧ (indecomposableVectors F).ncard ≤
      Nat.card (Skeleton (ObjectProperty.FullSubcategory
        (Indecomposable (C := Comma F (𝟭 _))))) := by
  let P : ObjectProperty (Comma F (𝟭 _)) := Indecomposable
  let f : P.FullSubcategory → indecomposableVectors F := fun X ↦
    ⟨X.obj.dimensionVector, mem_indecomposableVectors_iff.mpr ⟨X.obj, X.property, rfl⟩⟩
  have he : ∀ X Y : P.FullSubcategory, Nonempty (X.obj ≅ Y.obj) → f X = f Y :=
    fun _ _ ⟨e⟩ ↦ Subtype.ext (dimensionVector_eq_of_iso e)
  have hs : Function.Surjective (P.skeletonLift f he) := by
    rintro ⟨v, hv⟩
    obtain ⟨X, hX, rfl⟩ := mem_indecomposableVectors_iff.mp hv
    exact ⟨toSkeleton (⟨X, hX⟩ : P.FullSubcategory), by
      rw [ObjectProperty.skeletonLift_toSkeleton]⟩
  exact ⟨Set.finite_coe_iff.mp (Finite.of_surjective _ hs), Nat.card_le_card_of_surjective _ hs⟩

namespace IsReflectionSequence

/-- The source simple reaches the sink in the last position. -/
theorem sinkReflections_take_source (h : IsReflectionSequence F l)
    (hf : (indecomposableVectors F).Finite) (hl : (indecomposableVectors F).ncard ≤ l.length) :
    sinkReflections (l.take ((indecomposableVectors F).ncard - 1)) (1, 0) = (0, 1) := by
  rw [← branchIndex_source_eq hf, Nat.add_sub_cancel]
  exact h.sinkReflections_take_branchIndex hf (source_mem_indecomposableVectors _)
    ((branchIndex_lt_ncard hf (source_mem_indecomposableVectors _)).trans_le hl)

/-- After the last branch comes the negative sink simple. The first reflection takes
it to the source simple for the next functor. When the prefix consumes the entire
list, the final step uses the identity structure map and determinant preservation. -/
theorem sinkReflections_take_neg_sink (h : IsReflectionSequence F l)
    (hf : (indecomposableVectors F).Finite) (hl : (indecomposableVectors F).ncard ≤ l.length) :
    sinkReflections (l.take (indecomposableVectors F).ncard) (0, -1) = (0, 1) := by
  have hp := branchIndex_pos (v := (1, 0)) hf (sink_mem_indecomposableVectors F) (by decide)
  have hc := branchIndex_source_eq hf
  have hs := h.sinkReflections_take_source hf hl
  have hd : 0 < (indecomposableVectors F).ncard := by omega
  have he : sinkReflections (l.take (indecomposableVectors F).ncard) (1, 0) = (-1, 0) := by
    generalize (indecomposableVectors F).ncard = d at *
    cases d with
    | zero => contradiction
    | succ d =>
      rw [Nat.add_sub_cancel] at hs
      rw [List.take_succ_eq_append_getElem hl, sinkReflections_append, hs]
      simp [sinkReflection]
  have hdet := det_sinkReflections (l.take (indecomposableVectors F).ncard) (1, 0) (0, -1)
  rw [he] at hdet
  refine Prod.ext ?_ (by simpa [det_def] using hdet)
  cases h with
  | single => simp only [List.length_singleton] at hl; omega
  | @cons D E _ _ F G _ _ a l rank adj tail =>
    have him := image_sinkReflection_indecomposableVectors adj rank
    have heq := ncard_of_image_sinkReflection (sink_mem_indecomposableVectors F)
      (source_mem_indecomposableVectors G) him
    have ht := finite_of_image_sinkReflection hf him
    rw [← Nat.sub_add_cancel hd, List.take_succ_cons, sinkReflections_cons,
      show sinkReflection a (0, -1) = (1, 0) by simp [sinkReflection], ← heq]
    rcases Nat.lt_or_eq_of_le hl with hlt | he'
    · rw [tail.sinkReflections_take_source ht (heq.trans_le (Nat.le_of_lt_succ hlt))]
    · have hlen : (indecomposableVectors G).ncard - 1 = l.length := by
        rw [heq, he', List.length_cons, Nat.add_sub_cancel]
      rw [hlen, List.take_length]
      exact tail.sinkReflections_fst_eq_zero_of_branchIndex_eq_length
        (source_mem_indecomposableVectors _) (by rw [← hlen, ← branchIndex_source_eq ht]; simp)

/-- A finite set of indecomposable dimensions forces a dimension sequence
as soon as we have one coefficient per vector. -/
theorem isDimensionSequence_take_ncard (h : IsReflectionSequence F l)
    (hf : (indecomposableVectors F).Finite) (hl : (indecomposableVectors F).ncard ≤ l.length) :
    IsDimensionSequence (l.take (indecomposableVectors F).ncard) := by
  refine isDimensionSequence_take_of_hits (h.sinkReflections_take_source hf hl)
    (h.sinkReflections_take_neg_sink hf hl) fun i hi ↦ ?_
  obtain ⟨v, he⟩ := (h.bijective_branchIndex hf hl).2 ⟨i, hi⟩
  have he' : branchIndex (indecomposableVectors F) v = i := congrArg Fin.val he
  refine ⟨v, nonneg_of_mem_indecomposableVectors v.property, ?_⟩
  rw [← he']
  exact h.sinkReflections_take_branchIndex hf v.property
    ((branchIndex_lt_ncard hf v.property).trans_le hl)

/-- With enough adjoints, finiteness of the dimension vectors gives the exact
number of indecomposable classes by reconstruction. -/
theorem card_indecomposable_eq_ncard (h : IsReflectionSequence F l)
    (hl : (indecomposableVectors F).ncard ≤ l.length) :
    Nat.card (Skeleton (ObjectProperty.FullSubcategory (Indecomposable (C := Comma F (𝟭 _))))) =
      (indecomposableVectors F).ncard := by
  by_cases hf : (indecomposableVectors F).Finite
  · have hp := (Set.ncard_pos hf).mpr ⟨_, sink_mem_indecomposableVectors F⟩
    rw [(h.take hp).card_indecomposable (h.isDimensionSequence_take_ncard hf hl),
      List.length_take, min_eq_left hl]
  rw [Set.Infinite.ncard hf]
  by_contra hn
  exact hf (finite_indecomposableVectors_and_ncard_le (Nat.finite_of_card_ne_zero hn)).1

/-- In finite representation type the first coefficients form a dimension sequence
of length the number of indecomposable isomorphism classes. -/
theorem isDimensionSequence_take (h : IsReflectionSequence F l)
    (hf : Finite (Skeleton (ObjectProperty.FullSubcategory
      (Indecomposable (C := Comma F (𝟭 _))))))
    (hl : Nat.card (Skeleton (ObjectProperty.FullSubcategory
      (Indecomposable (C := Comma F (𝟭 _))))) ≤ l.length) :
    IsDimensionSequence (l.take (Nat.card (Skeleton (ObjectProperty.FullSubcategory
      (Indecomposable (C := Comma F (𝟭 _))))))) := by
  obtain ⟨hs, hc⟩ := finite_indecomposableVectors_and_ncard_le hf
  have ht := hc.trans hl
  rw [h.card_indecomposable_eq_ncard ht]
  exact h.isDimensionSequence_take_ncard hs ht

/-- For a given chain of adjoints the dimension sequence condition is equivalent to
having exactly as many indecomposable classes as coefficients. Since the chain is
nonempty, the cardinality equality already implies finiteness. -/
theorem isDimensionSequence_iff_card_indecomposable (h : IsReflectionSequence F l) :
    IsDimensionSequence l ↔ Nat.card (Skeleton (ObjectProperty.FullSubcategory
      (Indecomposable (C := Comma F (𝟭 _))))) = l.length := by
  refine ⟨h.card_indecomposable, fun he ↦ ?_⟩
  have hp : 0 < l.length := by cases h <;> simp
  have hf := Nat.finite_of_card_ne_zero (he.trans_ne hp.ne')
  simpa [he] using h.isDimensionSequence_take hf he.le

/-- A chain long enough to cover the distinct dimension vectors detects finite type
by the dimension sequence condition on its corresponding prefix. -/
theorem finite_iff_isDimensionSequence_take_ncard (h : IsReflectionSequence F l)
    (hl : (indecomposableVectors F).ncard ≤ l.length) :
    Finite (Skeleton (ObjectProperty.FullSubcategory (Indecomposable (C := Comma F (𝟭 _))))) ↔
      IsDimensionSequence (l.take (indecomposableVectors F).ncard) := by
  refine ⟨fun hf ↦ h.isDimensionSequence_take_ncard
    (finite_indecomposableVectors_and_ncard_le hf).1 hl, fun hd ↦ ?_⟩
  have hp := hd.length_pos
  rw [List.length_take, min_eq_left hl] at hp
  exact Nat.finite_of_card_ne_zero ((h.card_indecomposable_eq_ncard hl).trans_ne hp.ne')

end IsReflectionSequence

end TauCeti.Species
