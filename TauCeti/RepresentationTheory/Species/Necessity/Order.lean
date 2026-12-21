/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Set.Card
public import TauCeti.RepresentationTheory.Species.BranchReflection
import Mathlib.Tactic.Ring

/-!
# Counting predecessors under rank-two reflection

Order rays in the nonnegative quadrant from the sink towards the source by
the sign of the determinant. Reflection has determinant one, so it preserves
the comparison of any two surviving vectors. Removing the old sink and
adjoining the new source therefore decreases the number of strict predecessors
of every vector with positive first coordinate by one.

This argument works before we know that distinct indecomposable dimension
vectors lie on distinct rays. It supplies the count needed to recover a
dimension sequence in the necessity direction of Dowbor–Ringel–Simson,
*Hereditary artinian rings of finite representation type*, Proposition 1.
-/

public section

namespace TauCeti.DimensionSequence

/-- Reflection at the sink preserves the oriented area of a pair of vectors. -/
@[simp] theorem det_sinkReflection (a : ℕ) (u v : ℤ × ℤ) :
    det (sinkReflection a u) (sinkReflection a v) = det u v := by
  simp only [det_def, sinkReflection_fst, sinkReflection_snd]
  ring

/-- The composite of any list of sink reflections preserves oriented area. -/
@[simp] theorem det_sinkReflections (l : List ℕ) (u v : ℤ × ℤ) :
    det (sinkReflections l u) (sinkReflections l v) = det u v := by
  induction l generalizing u v with
  | nil => simp
  | cons a l ih => rw [sinkReflections_cons, sinkReflections_cons, ih, det_sinkReflection]

end TauCeti.DimensionSequence

namespace TauCeti.Species

open DimensionSequence

/-- The number of vectors of a finite set strictly preceding `v` in determinant order.
In the nonnegative quadrant the count starts at the sink simple. -/
@[expose] noncomputable def branchIndex (S : Set (ℤ × ℤ)) (v : ℤ × ℤ) : ℕ :=
  {w ∈ S | det w v < 0}.ncard

variable {S T : Set (ℤ × ℤ)} {a : ℕ} {v : ℤ × ℤ}

/-- Every vector in the set misses at least itself in the predecessor count. -/
theorem branchIndex_lt_ncard (hf : S.Finite) (hv : v ∈ S) :
    branchIndex S v < S.ncard := by
  refine Set.ncard_lt_ncard ⟨Set.sep_subset _ _, fun h => ?_⟩ hf
  have hn := (h hv).2
  simp [det_def, mul_comm v.1 v.2] at hn

/-- The sink contributes a predecessor for every vector off the vertical axis
in the nonnegative quadrant. -/
theorem branchIndex_pos (hf : S.Finite) (hs : (0, 1) ∈ S) (hv : 0 < v.1) :
    0 < branchIndex S v := by
  exact (Set.ncard_pos (hf.sep _)).mpr ⟨(0, 1), hs, by simpa [det_def] using hv⟩

/-- The sink is first in the closed right half-plane. -/
theorem branchIndex_sink (h : ∀ w ∈ S, 0 ≤ w.1) : branchIndex S (0, 1) = 0 := by
  have he : {w ∈ S | det w (0, 1) < 0} = ∅ := by
    refine Set.eq_empty_of_forall_notMem fun w hw => ?_
    exact (h w hw.1).not_gt (by simpa [det_def] using hw.2)
  rw [branchIndex, he, Set.ncard_empty]

/-- The source is last when every other vector has positive second coordinate. -/
theorem branchIndex_source (hf : S.Finite) (hx : (1, 0) ∈ S)
    (hy : ∀ w ∈ S, w ≠ (1, 0) → 0 < w.2) :
    branchIndex S (1, 0) + 1 = S.ncard := by
  have he : {w ∈ S | det w (1, 0) < 0} = S \ {(1, 0)} := by
    ext w
    simp only [Set.mem_ofPred_eq, Set.mem_sdiff, Set.mem_singleton_iff, det_def,
      mul_zero, mul_one, zero_sub, neg_lt_zero]
    exact ⟨fun ⟨hw, hw'⟩ => ⟨hw, by rintro rfl; exact lt_irrefl _ hw'⟩,
      fun ⟨hw, hw'⟩ => ⟨hw, hy w hw hw'⟩⟩
  rw [branchIndex, he, Set.ncard_sdiff_singleton_add_one hx hf]

/-- Finiteness passes to the reflected set even if the new source is added. -/
theorem finite_of_image_sinkReflection (hf : S.Finite)
    (h : sinkReflection a '' (S \ {(0, 1)}) = T \ {(1, 0)}) : T.Finite := by
  have ht : (T \ {(1, 0)}).Finite := h ▸ hf.sdiff.image _
  exact (ht.union (Set.finite_singleton _)).subset (Set.subset_sdiff_union _ _)

/-- Trading the old sink for the new source preserves cardinality. -/
theorem ncard_of_image_sinkReflection (hs : (0, 1) ∈ S)
    (ht : (1, 0) ∈ T) (h : sinkReflection a '' (S \ {(0, 1)}) = T \ {(1, 0)}) :
    T.ncard = S.ncard := by
  rw [Set.ncard_def, Set.ncard_def, ← Set.encard_sdiff_singleton_add_one ht, ← h,
    (sinkReflection_injective a).encard_image, Set.encard_sdiff_singleton_add_one hs]

private theorem image_predecessors (h : sinkReflection a '' (S \ {(0, 1)}) = T \ {(1, 0)})
    (hv : 0 ≤ v.1) :
    sinkReflection a '' ({w ∈ S | det w v < 0} \ {(0, 1)}) =
      {w ∈ T | det w (sinkReflection a v) < 0} := by
  ext w
  constructor
  · rintro ⟨u, ⟨⟨hu, hu'⟩, hne⟩, rfl⟩
    have hm : sinkReflection a u ∈ T \ {(1, 0)} := h ▸ Set.mem_image_of_mem _ ⟨hu, hne⟩
    exact ⟨hm.1, by simpa using hu'⟩
  · rintro ⟨hw, hw'⟩
    have hne : w ≠ (1, 0) := by
      rintro rfl
      exact hv.not_gt (by simpa [det_def] using hw')
    obtain ⟨u, ⟨hu, hu'⟩, rfl⟩ := h.symm.subset ⟨hw, hne⟩
    exact ⟨u, ⟨⟨hu, by simpa using hw'⟩, hu'⟩, rfl⟩

/-- A reflection removes precisely the old sink from the predecessor count. -/
theorem branchIndex_sinkReflection (hf : {w ∈ S | det w v < 0}.Finite) (hs : (0, 1) ∈ S)
    (h : sinkReflection a '' (S \ {(0, 1)}) = T \ {(1, 0)}) (hv : 0 < v.1) :
    branchIndex S v = branchIndex T (sinkReflection a v) + 1 := by
  have hm : (0, 1) ∈ {w ∈ S | det w v < 0} := ⟨hs, by simpa [det_def] using hv⟩
  rw [branchIndex, branchIndex, ← image_predecessors h hv.le,
    Set.ncard_image_of_injective _ (sinkReflection_injective a),
    Set.ncard_sdiff_singleton_add_one hm hf]

end TauCeti.Species
