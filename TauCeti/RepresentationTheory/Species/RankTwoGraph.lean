/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Set.Card
public import TauCeti.RepresentationTheory.Species.BranchReflection
public import TauCeti.RepresentationTheory.Species.LabeledGraph

/-!
# Branches of a two-vertex labeled graph

In source–sink order the graph branches are exactly the vectors of the dimension
sequence recurrence. A proper prefix of the sequence suffices to reach a simple
vector from any recurrence branch. In the converse direction an admissible list
can be arbitrarily long and intermediate vectors need not stay nonnegative.
We therefore pull back the branches together with their negatives, then use
nonnegativity only at the initial graph.

## References

* P. Dowbor, C. M. Ringel and D. Simson, *Hereditary artinian rings of finite
  representation type*, LNM 832 (1980), §§2–3, pp. 235–237.
-/

public section

namespace TauCeti.DimensionSequence

variable {w : List ℕ}

private theorem pullback_branch {a : ℕ} {s : List ℕ} (h : IsDimensionSequence (a :: s))
    {v : ℤ × ℤ} (hv : sinkReflection a v ∈ branchSystem (s ++ [a])) :
    v ∈ branchSystem (a :: s) ∨ -v ∈ branchSystem (a :: s) := by
  by_cases he : sinkReflection a v = (1, 0)
  · have eq : v = (0, -1) := sinkReflection_injective a (by simpa [sinkReflection] using he)
    right
    simp [eq]
  have hm := Finset.mem_erase.mpr ⟨he, hv⟩
  rw [← h.image_sinkReflection, Finset.mem_image] at hm
  obtain ⟨u, hu, hu'⟩ := hm
  exact .inl (sinkReflection_injective a hu' ▸ (Finset.mem_erase.mp hu).2)

/-- Pulling a branch back across a reflection gives a branch up to sign.
The new source simple pulls back to the negative of the old sink simple. -/
theorem IsDimensionSequence.signed_mem_of_sinkReflection (h : IsDimensionSequence w)
    {v : ℤ × ℤ} (hv : sinkReflection (w.headD 0) v ∈ branchSystem (w.rotate 1) ∨
      -sinkReflection (w.headD 0) v ∈ branchSystem (w.rotate 1)) :
    v ∈ branchSystem w ∨ -v ∈ branchSystem w := by
  obtain _ | ⟨a, s⟩ := w
  · have := h.length_pos
    simp at this
  simp only [List.rotate_cons_succ, List.rotate_zero, List.headD_cons] at hv
  rcases hv with hv | hv
  · exact pullback_branch h hv
  · have he : sinkReflection a (-v) = -sinkReflection a v := by
      ext <;> simp [sub_eq_add_neg, add_comm]
    rw [← he] at hv
    simpa only [neg_neg] using (pullback_branch h hv).symm

namespace LabeledGraph

/-- The two-vertex graph with label `w` from `!i` to `i`. The base label gives
two isolated vertices. -/
@[expose] def rankTwo (i : Bool) (h : IsDimensionSequence w) : LabeledGraph Bool where
  label j k := if j = !i ∧ k = i then w else [0, 0]
  isDimensionSequence _ _ := by split; exacts [h, .base]

variable (i : Bool) (h : IsDimensionSequence w)

/-- Only the ordered pair from the designated source to the sink carries the label. -/
@[simp] theorem label_rankTwo (j k : Bool) :
    (rankTwo i h).label j k = (if j = !i ∧ k = i then w else [0, 0]) := (rfl)

/-- Reflecting the designated sink exchanges the vertices' roles and rotates the label. -/
theorem reflectAt_rankTwo :
    (rankTwo i h).reflectAt i = rankTwo (!i) (h.rotate 1) := by
  ext j k : 3
  cases i <;> cases j <;> cases k <;> simp [reflectAt]

/-- Both vertices are sinks precisely for the base sequence. -/
theorem isSink_rankTwo_iff (j : Bool) :
    @Quiver.IsSink Bool (rankTwo i h).toQuiver j ↔ j = i ∨ w = [0, 0] := by
  rw [isSink_iff]
  cases i <;> cases j <;> simp

/-- On a nontrivial edge each admissible step must use the current sink.
The tail starts with the opposite orientation. -/
theorem isSinkAdmissible_rankTwo_cons_iff (hw : w ≠ [0, 0]) (j : Bool) (l : List Bool) :
    Quiver.IsSinkAdmissible (rankTwo i h).toQuiver (j :: l) ↔
      j = i ∧ Quiver.IsSinkAdmissible (rankTwo (!i) (h.rotate 1)).toQuiver l := by
  rw [Quiver.isSinkAdmissible_cons, isSink_rankTwo_iff, or_iff_left hw]
  exact and_congr_right fun e => by rw [e, ← toQuiver_reflectAt, reflectAt_rankTwo]

/-- In source–sink coordinates the graph reflection acts by the rank-two recurrence. -/
theorem reflection_rankTwo (x : Bool → ℤ) :
    ((rankTwo i h).reflection i x i, (rankTwo i h).reflection i x (!i)) =
      sinkReflection (w.headD 0) (x (!i), x i) := by
  have hu : Finset.univ.erase i = {!i} := by cases i <;> decide
  rw [reflection_apply_self, reflection_apply_of_ne _ (by simp : (!i) ≠ i), hu,
    Finset.sum_singleton]
  simp [sinkReflection, sub_eq_add_neg, add_comm]

private theorem signed_mem_of_simple (x : Bool → ℤ) (l : List Bool)
    (hl : Quiver.IsSinkAdmissible (rankTwo i h).toQuiver l)
    (he : ∃ j, (rankTwo i h).reflectionList l x = Pi.single j 1) :
    (x (!i), x i) ∈ DimensionSequence.branchSystem w ∨
      -(x (!i), x i) ∈ DimensionSequence.branchSystem w := by
  induction l generalizing i w x with
  | nil =>
    obtain ⟨j, hj⟩ := he
    simp only [reflectionList_nil, LinearEquiv.refl_apply] at hj
    subst x
    left
    cases i <;> cases j <;> simp [h.simple_mem.1, h.simple_mem.2]
  | cons j l ih =>
    rw [Quiver.isSinkAdmissible_cons, isSink_rankTwo_iff, ← toQuiver_reflectAt] at hl
    have hg : rankTwo i h = rankTwo j h := by
      rcases hl.1 with rfl | rfl
      · rfl
      · ext a b : 3
        simp
    have ht := hl.2
    rw [hg, reflectAt_rankTwo] at ht
    rw [hg, reflectionList_cons, reflectAt_rankTwo] at he
    have hs := ih (!j) (h.rotate 1) ((rankTwo j h).reflection j x) ht he
    rw [Bool.not_not, reflection_rankTwo] at hs
    have hv := h.signed_mem_of_sinkReflection hs
    rcases hl.1 with rfl | rfl
    · exact hv
    · cases i <;> cases j <;>
        simpa [branches, step, and_comm, or_comm] using hv

private theorem exists_reflectionList_of_prefix (x : Bool → ℤ) (s : List ℕ)
    (hs : s <+: w) (hx : sinkReflections s (x (!i), x i) = (0, 1)) :
    ∃ l : List Bool, Quiver.IsSinkAdmissible (rankTwo i h).toQuiver l ∧
      ∃ j, (rankTwo i h).reflectionList l x = Pi.single j 1 := by
  induction s generalizing i w x with
  | nil =>
    simp only [sinkReflections_nil, Prod.mk.injEq] at hx
    refine ⟨[], Quiver.isSinkAdmissible_nil _, i, ?_⟩
    funext j
    cases i <;> cases j <;> simp_all
  | cons a s ih =>
    obtain ⟨t, rfl⟩ := hs
    have hp : s <+: ((a :: s) ++ t).rotate 1 := ⟨t ++ [a], by simp⟩
    obtain ⟨l, hl, j, hj⟩ := ih (!i) (h.rotate 1) ((rankTwo i h).reflection i x) hp (by
      rw [Bool.not_not, reflection_rankTwo]
      exact hx)
    refine ⟨i :: l, ?_, j, ?_⟩
    · rw [Quiver.isSinkAdmissible_cons, isSink_rankTwo_iff, ← toQuiver_reflectAt,
        reflectAt_rankTwo]
      exact ⟨.inl rfl, hl⟩
    · rw [reflectionList_cons, reflectAt_rankTwo]
      exact hj

/-- Graph branches, read in source–sink order, are exactly the recurrence branches. -/
theorem mem_branchSystem_rankTwo_iff (x : Bool → ℤ) :
    x ∈ (rankTwo i h).branchSystem ↔ (x (!i), x i) ∈ DimensionSequence.branchSystem w := by
  rw [mem_branchSystem_iff]
  constructor
  · rintro ⟨hx, l, hl, he⟩
    rcases signed_mem_of_simple i h x l hl he with hv | hv
    · exact hv
    · obtain ⟨hp, hn⟩ := h.nonneg_and_ne_zero_of_mem hv
      have hle : -(x (!i), x i) ≤ (0 : ℤ × ℤ) :=
        ⟨neg_nonpos.mpr (hx _), neg_nonpos.mpr (hx _)⟩
      exact (hn (le_antisymm hle hp)).elim
  · intro hv
    have hp := (h.nonneg_and_ne_zero_of_mem hv).1
    obtain ⟨n, _, he⟩ := (DimensionSequence.mem_branchSystem_iff_exists _ _).mp hv
    refine ⟨?_, ?_⟩
    · intro j
      cases i <;> cases j <;> first | exact hp.1 | exact hp.2
    exact exists_reflectionList_of_prefix i h x _ (List.take_prefix n w) he

/-- The source–sink coordinate map gives a bijection onto the finite recurrence system. -/
theorem bijOn_branchSystem_rankTwo :
    Set.BijOn (fun x : Bool → ℤ => (x (!i), x i)) (rankTwo i h).branchSystem
      (DimensionSequence.branchSystem w : Set (ℤ × ℤ)) := by
  refine ⟨fun x hx => (mem_branchSystem_rankTwo_iff i h x).mp hx, ?_, ?_⟩
  · intro x _ y _ he
    funext j
    cases i <;> cases j <;> first | exact congrArg Prod.fst he | exact congrArg Prod.snd he
  · rintro ⟨a, b⟩ hv
    let x := fun j => if j = i then b else a
    have he : (x (!i), x i) = (a, b) := by simp [x]
    exact ⟨x, (mem_branchSystem_rankTwo_iff i h x).mpr (he.symm ▸ hv), he⟩

/-- The graph branch system is finite even though the witnessing lists are unbounded. -/
theorem finite_branchSystem_rankTwo : (rankTwo i h).branchSystem.Finite :=
  (bijOn_branchSystem_rankTwo i h).finite_iff_finite.mpr (Finset.finite_toSet _)

/-- The branch count of a rank-two edge is its label length, including the two
isolated vertices for the base sequence. -/
theorem ncard_branchSystem_rankTwo : (rankTwo i h).branchSystem.ncard = w.length := by
  rw [(bijOn_branchSystem_rankTwo i h).ncard_eq, Set.ncard_coe_finset, h.card_branchSystem]

example (x : Bool → ℤ) : x ∈ (rankTwo true typeA₂.1).branchSystem ↔
    (x false, x true) ∈ [(0, 1), (1, 1), (1, 0)] := by
  rw [mem_branchSystem_rankTwo_iff, DimensionSequence.mem_branchSystem, typeA₂.2]
  rfl

example (x : Bool → ℤ) : x ∈ (rankTwo true typeB₂.1).branchSystem ↔
    (x false, x true) ∈ [(0, 1), (1, 1), (2, 1), (1, 0)] := by
  rw [mem_branchSystem_rankTwo_iff, DimensionSequence.mem_branchSystem, typeB₂.2]
  rfl

example (x : Bool → ℤ) : x ∈ (rankTwo true typeG₂.1).branchSystem ↔
    (x false, x true) ∈ [(0, 1), (1, 1), (3, 2), (2, 1), (3, 1), (1, 0)] := by
  rw [mem_branchSystem_rankTwo_iff, DimensionSequence.mem_branchSystem, typeG₂.2]
  rfl

example (x : Bool → ℤ) : x ∈ (rankTwo true schofield_dimensionSequence).branchSystem ↔
    (x false, x true) ∈ [(0, 1), (1, 1), (2, 1), (3, 1), (1, 0)] := by
  rw [mem_branchSystem_rankTwo_iff, DimensionSequence.mem_branchSystem, schofield_branches]
  rfl

end LabeledGraph

end TauCeti.DimensionSequence
