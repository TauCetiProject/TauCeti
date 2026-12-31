/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Set.Card
public import TauCeti.RepresentationTheory.Species.BranchReflection
public import TauCeti.RepresentationTheory.Species.LabeledGraph
import Mathlib.Logic.Equiv.Prod
import TauCeti.RepresentationTheory.Species.SinkSequence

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

namespace LabeledGraph

/-- The two-vertex graph with label `w` from `!i` to `i`. The base label gives
two isolated vertices. -/
def rankTwo (i : Bool) (h : IsDimensionSequence w) : LabeledGraph Bool where
  label j k := if j = !i ∧ k = i then w else [0, 0]
  isDimensionSequence _ _ := by split; exacts [h, .base]

variable (i : Bool) (h : IsDimensionSequence w)

/-- Only the ordered pair from the designated source to the sink carries the label. -/
@[simp] theorem label_rankTwo (j k : Bool) :
    (rankTwo i h).label j k = (if j = !i ∧ k = i then w else [0, 0]) := (rfl)

/-- Reflecting the designated sink exchanges the vertices' roles and rotates the label. -/
@[simp] theorem reflectAt_rankTwo :
    (rankTwo i h).reflectAt i = rankTwo (!i) (h.rotate 1) := by
  ext j k : 3
  cases i <;> cases j <;> cases k <;> simp [reflectAt]

/-- Both vertices are sinks precisely for the base sequence. -/
theorem isSink_rankTwo_iff (j : Bool) :
    @Quiver.IsSink Bool (rankTwo i h).toQuiver j ↔ j = i ∨ w = [0, 0] := by
  rw [isSink_iff]
  cases i <;> cases j <;> simp

/-- The graph with two isolated vertices is independent of the chosen sink. -/
theorem rankTwo_base_eq_rankTwo (j : Bool) (hb : IsDimensionSequence [0, 0]) :
    rankTwo i hb = rankTwo j hb := by
  ext a b : 3
  simp

/-- Starting with the designated sink leaves the tail in the reflected orientation. -/
theorem isSinkAdmissible_rankTwo_cons_self (l : List Bool) :
    Quiver.IsSinkAdmissible (rankTwo i h).toQuiver (i :: l) ↔
      Quiver.IsSinkAdmissible (rankTwo (!i) (h.rotate 1)).toQuiver l := by
  rw [Quiver.isSinkAdmissible_cons, isSink_rankTwo_iff, ← toQuiver_reflectAt,
    reflectAt_rankTwo, and_iff_right (.inl rfl)]

/-- On a nontrivial edge each admissible step must use the current sink.
The tail starts with the opposite orientation. -/
theorem isSinkAdmissible_rankTwo_cons_iff (hw : w ≠ [0, 0]) (j : Bool) (l : List Bool) :
    Quiver.IsSinkAdmissible (rankTwo i h).toQuiver (j :: l) ↔
      j = i ∧ Quiver.IsSinkAdmissible (rankTwo (!i) (h.rotate 1)).toQuiver l := by
  by_cases e : j = i
  · subst j
    rw [isSinkAdmissible_rankTwo_cons_self, and_iff_right rfl]
  · simp [Quiver.isSinkAdmissible_cons, isSink_rankTwo_iff, e, hw]

/-- In source–sink coordinates the graph reflection acts by the rank-two recurrence. -/
theorem reflection_rankTwo (x : Bool → ℤ) :
    ((rankTwo i h).reflection i x i, (rankTwo i h).reflection i x (!i)) =
      sinkReflection (w.headD 0) (x (!i), x i) := by
  have hu : Finset.univ.erase i = {!i} := by cases i <;> decide
  rw [reflection_apply_self, reflection_apply_of_ne _ (by simp : (!i) ≠ i), hu,
    Finset.sum_singleton]
  simp [sinkReflection, sub_eq_add_neg, add_comm]

include h in
private theorem nonneg_of_mem_rankTwo {x : Bool → ℤ}
    (hx : (x (!i), x i) ∈ DimensionSequence.branchSystem w) : 0 ≤ x := by
  have hp := (h.nonneg_and_ne_zero_of_mem hx).1
  intro j
  rcases eq_or_ne j i with rfl | hj
  · exact hp.2
  · rw [Bool.eq_not_iff.mpr hj]
    exact hp.1

private theorem branchSystem_rankTwo_subset :
    (rankTwo i h).branchSystem ⊆ {x | (x (!i), x i) ∈ DimensionSequence.branchSystem w} := by
  let S := Bool × {w // IsDimensionSequence w}
  let G : S → LabeledGraph Bool := fun s => rankTwo s.1 s.2.property
  let B : S → Set (Bool → ℤ) := fun s =>
    {x | (x (!s.1), x s.1) ∈ DimensionSequence.branchSystem s.2.val}
  refine branchSystem_subset_of_reflection G B ?_ ?_ (i, ⟨w, h⟩)
    (fun _ hx => nonneg_of_mem_rankTwo i h hx)
  · rintro ⟨a, v, hv⟩ j
    cases a <;> cases j <;> first | exact hv.simple_mem.1 | exact hv.simple_mem.2
  · rintro ⟨a, v, hv⟩ j hj
    have hs := (isSink_rankTwo_iff a hv j).mp hj
    obtain ⟨hg, transport⟩ : rankTwo a hv = rankTwo j hv ∧
        ∀ y : Bool → ℤ, (y (!j), y j) ∈ DimensionSequence.branchSystem v →
          (y (!a), y a) ∈ DimensionSequence.branchSystem v := by
      by_cases haj : a = j
      · subst a
        exact ⟨rfl, fun _ => id⟩
      have he := hs.resolve_left (Ne.symm haj)
      subst v
      refine ⟨rankTwo_base_eq_rankTwo a j hv, ?_⟩
      intro y hy
      rw [Bool.eq_not_iff.mpr haj, Bool.not_not]
      exact (swap_mem_branchSystem_base (y (!j), y j)).mpr hy
    refine ⟨(!j, ⟨v.rotate 1, hv.rotate 1⟩), ?_, ?_⟩
    · exact (congrArg (fun g => g.reflectAt j) hg).trans (reflectAt_rankTwo j hv)
    intro x hx
    -- Unfold membership in `B` here so `Bool.not_not` can rewrite the rotated coordinates.
    change (x (!(!j)), x (!j)) ∈ DimensionSequence.branchSystem (v.rotate 1) at hx
    dsimp only [G, B]
    rw [hg]
    apply Or.imp (transport _) (transport _)
    apply hv.mem_or_neg_mem_of_sinkReflection_mem_or_neg_mem
    left
    rw [← reflection_rankTwo j hv, reflection_reflection]
    simpa only [Bool.not_not] using hx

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
    · exact (isSinkAdmissible_rankTwo_cons_self _ _ _).mpr hl
    · rw [reflectionList_cons, reflectAt_rankTwo]
      exact hj

/-- Graph branches, read in source–sink order, are exactly the recurrence branches. -/
theorem mem_branchSystem_rankTwo_iff (x : Bool → ℤ) :
    x ∈ (rankTwo i h).branchSystem ↔ (x (!i), x i) ∈ DimensionSequence.branchSystem w := by
  refine ⟨fun hx => branchSystem_rankTwo_subset i h hx, fun hv => ?_⟩
  obtain ⟨n, _, he⟩ := (DimensionSequence.mem_branchSystem_iff_exists _ _).mp hv
  exact (rankTwo i h).mem_branchSystem_iff.mpr ⟨nonneg_of_mem_rankTwo i h hv,
    exists_reflectionList_of_prefix i h x _ (List.take_prefix n w) he⟩

/-- The source–sink coordinate map gives a bijection onto the finite recurrence system. -/
theorem bijOn_branchSystem_rankTwo :
    Set.BijOn (fun x : Bool → ℤ => (x (!i), x i)) (rankTwo i h).branchSystem
      (DimensionSequence.branchSystem w : Set (ℤ × ℤ)) := by
  obtain ⟨e, he⟩ : ∃ e : (Bool → ℤ) ≃ ℤ × ℤ, ∀ x, e x = (x (!i), x i) := by
    cases i
    · exact ⟨(Equiv.boolArrowEquivProd ℤ).trans (Equiv.prodComm _ _), fun _ => by simp⟩
    · exact ⟨Equiv.boolArrowEquivProd ℤ, fun _ => by simp⟩
  rw [← funext he]
  have hs : (rankTwo i h).branchSystem =
      e ⁻¹' (DimensionSequence.branchSystem w : Set (ℤ × ℤ)) := by
    ext x
    rw [Set.mem_preimage, Finset.mem_coe, he, mem_branchSystem_rankTwo_iff]
  rw [hs]
  exact e.bijective.bijOn_preimage

/-- The graph branch system is finite even though the witnessing lists are unbounded. -/
theorem finite_branchSystem_rankTwo : (rankTwo i h).branchSystem.Finite :=
  (bijOn_branchSystem_rankTwo i h).finite_iff_finite.mpr (Finset.finite_toSet _)

/-- The branch count of a rank-two edge is its label length, including the two
isolated vertices for the base sequence. -/
theorem ncard_branchSystem_rankTwo : (rankTwo i h).branchSystem.ncard = w.length := by
  rw [(bijOn_branchSystem_rankTwo i h).ncard_eq, Set.ncard_coe_finset, h.card_branchSystem]

example (x : Bool → ℤ) : x ∈ (rankTwo true typeA₂.1).branchSystem ↔
    (x false, x true) ∈ [(0, 1), (1, 1), (1, 0)] := by
  rw [mem_branchSystem_rankTwo_iff, Bool.not_true, DimensionSequence.mem_branchSystem, typeA₂.2]

example (x : Bool → ℤ) : x ∈ (rankTwo true typeB₂.1).branchSystem ↔
    (x false, x true) ∈ [(0, 1), (1, 1), (2, 1), (1, 0)] := by
  rw [mem_branchSystem_rankTwo_iff, Bool.not_true, DimensionSequence.mem_branchSystem, typeB₂.2]

example (x : Bool → ℤ) : x ∈ (rankTwo true typeG₂.1).branchSystem ↔
    (x false, x true) ∈ [(0, 1), (1, 1), (3, 2), (2, 1), (3, 1), (1, 0)] := by
  rw [mem_branchSystem_rankTwo_iff, Bool.not_true, DimensionSequence.mem_branchSystem, typeG₂.2]

example (x : Bool → ℤ) : x ∈ (rankTwo true schofield_dimensionSequence).branchSystem ↔
    (x false, x true) ∈ [(0, 1), (1, 1), (2, 1), (3, 1), (1, 0)] := by
  rw [mem_branchSystem_rankTwo_iff, Bool.not_true, DimensionSequence.mem_branchSystem,
    schofield_branches]

-- The original orientation returns after two sinks, but the incoming coefficient
-- for the third step has changed from one to two.
example : ((rankTwo true schofield_dimensionSequence).reflectList [true, false]).label false true =
    [2, 1, 3, 1, 2] := by
  decide

-- The third step sends (1, 2) to (1, 0). Using the original coefficient would give (1, -1).
example : (fun i => if i then 1 else 3) ∈
    (rankTwo true schofield_dimensionSequence).branchSystem := by
  rw [mem_branchSystem_iff]
  refine ⟨fun i => by cases i <;> decide, [true, false, true], ?_, false, ?_⟩
  · simp only [Quiver.isSinkAdmissible_cons, Quiver.isSinkAdmissible_nil,
      ← toQuiver_reflectAt, isSink_iff]
    decide
  · funext i
    cases i <;> decide

end LabeledGraph

end TauCeti.DimensionSequence
