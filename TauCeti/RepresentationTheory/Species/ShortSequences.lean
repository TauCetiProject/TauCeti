/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Species.DimensionSequence

/-!
# Dimension sequences of length at most five

The length of a dimension sequence determines it up to cyclic rotation through length
five. This gives all possible labels on the edges of H₃ and H₄.

## Reference

P. Dowbor, C. M. Ringel and D. Simson, *Hereditary artinian rings of finite representation
type*, LNM 832 (1980), §2, p. 236.
-/

public section

namespace TauCeti.DimensionSequence

/-- The only two-term sequence represents an absent edge. -/
theorem IsDimensionSequence.eq_of_length_eq_two {w : List ℕ}
    (h : IsDimensionSequence w) (hl : w.length = 2) : w = [0, 0] := by
  cases h with
  | base => rfl
  | insert l r a b h =>
    simp only [List.length_append, List.length_cons] at hl
    omega

/-- The unique three-term dimension sequence (Dowbor–Ringel–Simson, LNM 832 (1980),
§2, p. 236). -/
theorem IsDimensionSequence.eq_of_length_eq_three {w : List ℕ} (h : IsDimensionSequence w)
    (hl : w.length = 3) : w = [1, 1, 1] := by
  cases h with
  | base => simp at hl
  | insert l r a b h =>
    simp only [List.length_append, List.length_cons] at hl
    have he := h.eq_of_length_eq_two (by simp only [List.length_append, List.length_cons]; omega)
    cases l with
    | nil => simp_all
    | cons x l =>
      simp only [List.length_cons] at hl
      omega

/-- A four-term dimension sequence alternates ones and twos (Dowbor–Ringel–Simson,
LNM 832 (1980), §2, p. 236). -/
theorem IsDimensionSequence.eq_or_eq_of_length_eq_four {w : List ℕ} (h : IsDimensionSequence w)
    (hl : w.length = 4) : w = [1, 2, 1, 2] ∨ w = [2, 1, 2, 1] := by
  cases h with
  | base => simp at hl
  | insert l r a b h =>
    simp only [List.length_append, List.length_cons] at hl
    have he := h.eq_of_length_eq_three (by simp only [List.length_append, List.length_cons]; omega)
    rcases l with _ | ⟨x, _ | ⟨y, l⟩⟩
    · simp_all
    · simp_all
    · simp only [List.length_cons] at hl
      omega

/-- A dimension sequence with at most four terms has period two. Longer ones need not: the
six-term sequence `[1, 2, 2, 2, 1, 4]` does not. -/
theorem IsDimensionSequence.rotate_two_of_length_le_four {w : List ℕ}
    (h : IsDimensionSequence w) (hl : w.length ≤ 4) : w.rotate 2 = w := by
  have h₂ : 2 ≤ w.length := h.two_le_length
  obtain h₂ | h₃ | h₄ : w.length = 2 ∨ w.length = 3 ∨ w.length = 4 := by omega
  · rw [h.eq_of_length_eq_two h₂]; decide
  · rw [h.eq_of_length_eq_three h₃]; decide
  · obtain rfl | rfl := h.eq_or_eq_of_length_eq_four h₄ <;> decide

/-- Every five-term dimension sequence is a rotation of the Schofield sequence.
See Dowbor–Ringel–Simson, LNM 832 (1980), §2, p. 236. -/
theorem IsDimensionSequence.exists_rotate_of_length_eq_five {w : List ℕ}
    (h : IsDimensionSequence w) (hl : w.length = 5) :
    ∃ k : Fin 5, w = [1, 2, 2, 1, 3].rotate k.val := by
  cases h with
  | base => simp at hl
  | insert l r a b h =>
    simp only [List.length_append, List.length_cons] at hl
    have hlen : (l ++ a :: b :: r).length = 4 := by
      simp only [List.length_append, List.length_cons]
      omega
    -- Rotate the predecessor so the insertion is after its first coefficient.
    have hrot := (h.rotate l.length).eq_or_eq_of_length_eq_four
      (by simpa only [List.length_rotate] using hlen)
    rw [List.rotate_append_length_eq] at hrot
    simp only [List.cons_append] at hrot
    let s := (a + 1) :: 1 :: (b + 1) :: r
    obtain ⟨k, hk⟩ : ∃ k : ℕ, s ++ l = [1, 2, 2, 1, 3].rotate k := by
      rcases hrot with he | he <;> simp only [List.cons.injEq] at he
      · obtain ⟨rfl, rfl, he⟩ := he
        exact ⟨2, by simp only [s, List.cons_append, he]; decide⟩
      · obtain ⟨rfl, rfl, he⟩ := he
        exact ⟨4, by simp only [s, List.cons_append, he]; decide⟩
    refine ⟨⟨(k + s.length) % 5, Nat.mod_lt _ (by decide)⟩, ?_⟩
    -- Name the suffix again so the inverse rotation matches the original insertion.
    change l ++ s = [1, 2, 2, 1, 3].rotate ((k + s.length) % 5)
    rw [← List.rotate_append_length_eq s l, hk, List.rotate_rotate]
    exact (List.rotate_mod _ _).symm

end TauCeti.DimensionSequence
