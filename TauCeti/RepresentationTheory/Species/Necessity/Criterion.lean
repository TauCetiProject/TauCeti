/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Species.BranchReflection

/-!
# Recognizing dimension sequences by reflection at the sink

Each prefix of a coefficient list has a unique vector that it sends to the sink simple.
If these vectors are nonnegative for all proper prefixes, it remains to identify the
last branch and its successor. Those two preimages must be the source simple and
the negative of the sink simple, respectively.
-/

public section

namespace TauCeti.DimensionSequence

/-- Recognize a dimension sequence in the first `d` coefficients from the preimages of
the sink simple. The nonnegative witnesses need not be distinct a priori. -/
theorem isDimensionSequence_take_of_hits {l : List ℕ} {d : ℕ}
    (hsource : sinkReflections (l.take (d - 1)) (1, 0) = (0, 1))
    (hnext : sinkReflections (l.take d) (0, -1) = (0, 1))
    (hhit : ∀ i < d, ∃ v, 0 ≤ v ∧ sinkReflections (l.take i) v = (0, 1)) :
    IsDimensionSequence (l.take d) := by
  have hl : d ≤ l.length := by
    by_contra! h
    rw [List.take_of_length_le (by omega)] at hsource
    rw [List.take_of_length_le h.le] at hnext
    have := sinkReflections_injective l (hsource.trans hnext.symm)
    contradiction
  obtain _ | n := d
  · simp at hsource
  rw [isDimensionSequence_iff, valid_iff]
  rw [sinkReflections_eq_simple_iff] at hsource hnext
  refine ⟨Prod.ext ?_ hnext.symm, ?_⟩
  · rw [List.take_succ_eq_append_getElem hl, endPair_append, endPair_cons, endPair_nil]
    exact hsource.symm
  · intro v hv
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hv
    have hid : i < n.succ := by simpa [List.length_take, min_eq_left hl] using hi
    obtain ⟨w, hw, he⟩ := hhit i hid
    rw [sinkReflections_eq_simple_iff] at he
    rw [getElem_branches, List.take_take, min_eq_left hid.le, ← he]
    exact hw

end TauCeti.DimensionSequence
