/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Instances.CantorSet
import Mathlib.Topology.Algebra.GroupWithZero

/-!
# Endpoints and gaps of the middle-thirds Cantor set

Elementary facts about Mathlib's middle-thirds construction `preCantorSet` and its intersection
`cantorSet`, complementing `Mathlib.Topology.Instances.CantorSet`.

* The right endpoint `1` of the unit interval lies in every stage and in the Cantor set
  (`TauCeti.one_mem_preCantorSet`, `TauCeti.one_mem_cantorSet`), the counterparts of Mathlib's
  `zero_mem_preCantorSet` and `zero_mem_cantorSet`.
* The endpoints of the closed intervals of each stage, `frontier (preCantorSet n)`, satisfy the
  recursion `TauCeti.frontier_preCantorSet_succ_subset`, so they form a finite set
  (`TauCeti.finite_frontier_preCantorSet`) lying in the Cantor set
  (`TauCeti.frontier_preCantorSet_subset_cantorSet`).
* The open middle thirds removed in the construction are the intervals
  `Ioo (cantorGapLeft w) (cantorGapRight w)`, indexed by the finite binary words `w`: the word lists
  the choices of the left or right third that lead to the interval whose middle third is removed.
  Their union is the complement of the Cantor set in the unit interval
  (`TauCeti.iUnion_Ioo_cantorGap`), and their closures are pairwise disjoint
  (`TauCeti.pairwise_disjoint_Icc_cantorGap`). Their endpoints lie in the Cantor set
  (`TauCeti.cantorGapLeft_mem_cantorSet`, `TauCeti.cantorGapRight_mem_cantorSet`).
-/

public section

open Function Set

namespace TauCeti

/-- The right endpoint `1` of the unit interval lies in every stage of the middle-thirds
construction. -/
theorem one_mem_preCantorSet (n : ℕ) : (1 : ℝ) ∈ preCantorSet n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [preCantorSet_succ]
    exact Or.inr ⟨1, ih, by norm_num⟩

/-- The right endpoint `1` of the unit interval lies in the middle-thirds Cantor set. -/
theorem one_mem_cantorSet : (1 : ℝ) ∈ cantorSet := by
  simp [cantorSet, one_mem_preCantorSet]

/-- Each stage of the middle-thirds construction is the union of two copies of the previous stage,
shrunk by the homeomorphisms `x ↦ x / 3` and `x ↦ (2 + x) / 3` of `ℝ`, so its frontier lies in the
images of the previous frontier. -/
theorem frontier_preCantorSet_succ_subset (n : ℕ) :
    frontier (preCantorSet (n + 1)) ⊆
      (· / 3) '' frontier (preCantorSet n) ∪
        (fun x ↦ (2 + x) / 3) '' frontier (preCantorSet n) := by
  let h₀ : ℝ ≃ₜ ℝ := Homeomorph.mulRight₀ 3⁻¹ (by norm_num)
  let h₂ : ℝ ≃ₜ ℝ := (Homeomorph.addLeft 2).trans h₀
  have e₀ : (· / 3 : ℝ → ℝ) = ⇑h₀ := funext fun x ↦ by
    simp [h₀, Homeomorph.coe_mulRight₀, div_eq_mul_inv]
  have e₂ : (fun x : ℝ ↦ (2 + x) / 3) = ⇑h₂ := funext fun x ↦ by
    simp [h₀, h₂, Homeomorph.coe_mulRight₀, div_eq_mul_inv]
  rw [preCantorSet_succ, e₀, e₂, h₀.image_frontier, h₂.image_frontier]
  exact (frontier_union_subset _ _).trans (union_subset_union inter_subset_left inter_subset_right)

/-- Each stage of the middle-thirds construction has finitely many endpoints. -/
theorem finite_frontier_preCantorSet (n : ℕ) : (frontier (preCantorSet n)).Finite := by
  induction n with
  | zero => simp [frontier_Icc zero_le_one]
  | succ n ih =>
    exact ((ih.image _).union (ih.image _)).subset (frontier_preCantorSet_succ_subset n)

/-- The endpoints of each stage of the middle-thirds construction lie in the Cantor set. -/
theorem frontier_preCantorSet_subset_cantorSet (n : ℕ) :
    frontier (preCantorSet n) ⊆ cantorSet := by
  induction n with
  | zero =>
    rw [preCantorSet_zero, frontier_Icc zero_le_one, insert_subset_iff, singleton_subset_iff]
    exact ⟨zero_mem_cantorSet, one_mem_cantorSet⟩
  | succ n ih =>
    refine (frontier_preCantorSet_succ_subset n).trans ?_
    rw [cantorSet_eq_union_halves]
    exact union_subset_union (image_mono ih) (image_mono ih)

/-! ### The gaps of the Cantor set -/

/-- The left endpoint of the middle third removed at the binary word `w` in the construction of the
Cantor set. The empty word gives the middle third `(1/3, 2/3)` of the unit interval; prefixing
`false` or `true` shrinks a gap into the left or the right third of the unit interval. -/
noncomputable def cantorGapLeft : List Bool → ℝ
  | [] => 1 / 3
  | false :: w => cantorGapLeft w / 3
  | true :: w => (2 + cantorGapLeft w) / 3

/-- The right endpoint of the middle third removed at the binary word `w` in the construction of the
Cantor set; see `TauCeti.cantorGapLeft`. -/
noncomputable def cantorGapRight : List Bool → ℝ
  | [] => 2 / 3
  | false :: w => cantorGapRight w / 3
  | true :: w => (2 + cantorGapRight w) / 3

/-- The left endpoint of the first gap, the middle third of the unit interval. -/
@[simp]
theorem cantorGapLeft_nil : cantorGapLeft [] = 1 / 3 := (rfl)

/-- Prefixing `false` shrinks the left endpoint of a gap into the left third. -/
@[simp]
theorem cantorGapLeft_false_cons (w : List Bool) :
    cantorGapLeft (false :: w) = cantorGapLeft w / 3 := (rfl)

/-- Prefixing `true` shrinks the left endpoint of a gap into the right third. -/
@[simp]
theorem cantorGapLeft_true_cons (w : List Bool) :
    cantorGapLeft (true :: w) = (2 + cantorGapLeft w) / 3 := (rfl)

/-- The right endpoint of the first gap, the middle third of the unit interval. -/
@[simp]
theorem cantorGapRight_nil : cantorGapRight [] = 2 / 3 := (rfl)

/-- Prefixing `false` shrinks the right endpoint of a gap into the left third. -/
@[simp]
theorem cantorGapRight_false_cons (w : List Bool) :
    cantorGapRight (false :: w) = cantorGapRight w / 3 := (rfl)

/-- Prefixing `true` shrinks the right endpoint of a gap into the right third. -/
@[simp]
theorem cantorGapRight_true_cons (w : List Bool) :
    cantorGapRight (true :: w) = (2 + cantorGapRight w) / 3 := (rfl)

/-- The gap removed at a word of length `n` has length `3⁻ⁿ⁻¹`. -/
theorem cantorGapRight_sub_cantorGapLeft (w : List Bool) :
    cantorGapRight w - cantorGapLeft w = (1 / 3) ^ (w.length + 1) := by
  induction w with
  | nil => norm_num
  | cons b w ih =>
    rw [List.length_cons, pow_succ, ← ih]
    cases b <;> simp only [cantorGapLeft_false_cons, cantorGapRight_false_cons,
      cantorGapLeft_true_cons, cantorGapRight_true_cons] <;> ring

/-- Every gap of the Cantor set has positive length. -/
theorem cantorGapLeft_lt_cantorGapRight (w : List Bool) : cantorGapLeft w < cantorGapRight w :=
  sub_pos.1 (cantorGapRight_sub_cantorGapLeft w ▸ by positivity)

/-- No gap of the Cantor set reaches the left end `0` of the unit interval. -/
theorem cantorGapLeft_pos (w : List Bool) : 0 < cantorGapLeft w := by
  induction w with
  | nil => norm_num
  | cons b w ih => cases b <;> simp <;> linarith

/-- No gap of the Cantor set reaches the right end `1` of the unit interval. -/
theorem cantorGapRight_lt_one (w : List Bool) : cantorGapRight w < 1 := by
  induction w with
  | nil => norm_num
  | cons b w ih => cases b <;> simp <;> linarith

/-- The left endpoint of each gap lies in the Cantor set. -/
theorem cantorGapLeft_mem_cantorSet (w : List Bool) : cantorGapLeft w ∈ cantorSet := by
  induction w with
  | nil =>
    rw [cantorSet_eq_union_halves]
    exact Or.inl ⟨1, one_mem_cantorSet, by simp⟩
  | cons b w ih =>
    rw [cantorSet_eq_union_halves]
    cases b
    · exact Or.inl ⟨_, ih, by simp⟩
    · exact Or.inr ⟨_, ih, by simp⟩

/-- The right endpoint of each gap lies in the Cantor set. -/
theorem cantorGapRight_mem_cantorSet (w : List Bool) : cantorGapRight w ∈ cantorSet := by
  induction w with
  | nil =>
    rw [cantorSet_eq_union_halves]
    exact Or.inr ⟨0, zero_mem_cantorSet, by simp⟩
  | cons b w ih =>
    rw [cantorSet_eq_union_halves]
    cases b
    · exact Or.inl ⟨_, ih, by simp⟩
    · exact Or.inr ⟨_, ih, by simp⟩

/-- The closures of the gaps of the Cantor set are pairwise disjoint. -/
theorem pairwise_disjoint_Icc_cantorGap :
    Pairwise (Disjoint on fun w ↦ Icc (cantorGapLeft w) (cantorGapRight w)) := by
  intro v w hvw
  refine disjoint_left.2 fun x hv hw ↦ hvw ?_
  clear hvw
  induction v generalizing w x with
  | nil =>
    rcases w with _ | ⟨_ | _, w⟩
    · rfl
    all_goals
      have := cantorGapLeft_pos w
      have := cantorGapRight_lt_one w
      simp only [mem_Icc, cantorGapLeft_nil, cantorGapRight_nil, cantorGapLeft_false_cons,
        cantorGapRight_false_cons, cantorGapLeft_true_cons, cantorGapRight_true_cons] at hv hw
      linarith
  | cons b v ih =>
    have := cantorGapLeft_pos v
    have := cantorGapRight_lt_one v
    rcases w with _ | ⟨c, w⟩
    · cases b <;> simp at hv hw <;> linarith
    have := cantorGapLeft_pos w
    have := cantorGapRight_lt_one w
    cases b <;> cases c <;> simp only [mem_Icc, cantorGapLeft_false_cons,
      cantorGapRight_false_cons, cantorGapLeft_true_cons, cantorGapRight_true_cons] at hv hw
    · rw [ih (x := 3 * x) (by constructor <;> linarith) (by constructor <;> linarith)]
    · linarith
    · linarith
    · rw [ih (x := 3 * x - 2) (by constructor <;> linarith) (by constructor <;> linarith)]

/-- A point of a gap does not lie in the Cantor set. -/
theorem notMem_cantorSet_of_mem_Ioo_cantorGap {w : List Bool} {x : ℝ}
    (hx : x ∈ Ioo (cantorGapLeft w) (cantorGapRight w)) : x ∉ cantorSet := by
  induction w generalizing x with
  | nil =>
    rw [cantorSet_eq_union_halves]
    rintro (⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩) <;>
    · have := cantorSet_subset_unitInterval hy
      simp only [mem_Ioo, cantorGapLeft_nil, cantorGapRight_nil, mem_Icc] at hx this
      linarith
  | cons b w ih =>
    have := cantorGapLeft_pos w
    have := cantorGapRight_lt_one w
    rw [cantorSet_eq_union_halves]
    rintro (⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩) <;>
    · have := cantorSet_subset_unitInterval hy
      cases b <;> simp only [mem_Ioo, cantorGapLeft_false_cons, cantorGapRight_false_cons,
        cantorGapLeft_true_cons, cantorGapRight_true_cons, mem_Icc] at hx this <;>
      first
        | linarith
        | exact ih (by constructor <;> linarith) hy

/-- **The gaps exhaust the complement of the Cantor set**: the open middle thirds removed from the
unit interval are together the complement of the Cantor set in it. -/
theorem iUnion_Ioo_cantorGap :
    ⋃ w, Ioo (cantorGapLeft w) (cantorGapRight w) = Icc 0 1 \ cantorSet := by
  refine Subset.antisymm (iUnion_subset fun w x hx ↦
    ⟨⟨(cantorGapLeft_pos w).le.trans hx.1.le, hx.2.le.trans (cantorGapRight_lt_one w).le⟩,
      notMem_cantorSet_of_mem_Ioo_cantorGap hx⟩) fun x hx ↦ ?_
  obtain ⟨n, hn⟩ : ∃ n, x ∉ preCantorSet n := by simpa [cantorSet] using hx.2
  replace hx := hx.1
  rw [mem_iUnion]
  induction n generalizing x with
  | zero => exact absurd hx (by simpa using hn)
  | succ n ih =>
    rw [preCantorSet_succ, mem_union, not_or] at hn
    rcases le_or_gt x (1 / 3) with h | h
    · obtain ⟨w, hw⟩ := ih (x := 3 * x) (fun h' ↦ hn.1 ⟨_, h', by ring⟩)
        ⟨by linarith [hx.1], by linarith⟩
      exact ⟨false :: w, by simp only [cantorGapLeft_false_cons]; linarith [hw.1],
        by simp only [cantorGapRight_false_cons]; linarith [hw.2]⟩
    rcases lt_or_ge x (2 / 3) with h' | h'
    · exact ⟨[], by simpa using h, by simpa using h'⟩
    · obtain ⟨w, hw⟩ := ih (x := 3 * x - 2) (fun h' ↦ hn.2 ⟨_, h', by ring⟩)
        ⟨by linarith, by linarith [hx.2]⟩
      exact ⟨true :: w, by simp only [cantorGapLeft_true_cons]; linarith [hw.1],
        by simp only [cantorGapRight_true_cons]; linarith [hw.2]⟩

end TauCeti
