/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Species.LabeledGraph

/-!
# Sink sequences and branch bounds

Suppose a family of candidate sets contains the simple vectors and is closed up to sign
under pulling back across sinks. If all vectors in the initial set are nonnegative,
that set contains the branch system of the initial graph.

For a sink-admissible list, `pullbacks` records the simple vector at each step pulled
back through the preceding reflections. Every nonnegative vector in the resulting
list is a branch.

## Reference

P. Dowbor, C. M. Ringel and D. Simson, *Hereditary artinian rings of finite representation
type*, LNM 832 (1980), §3, pp. 236–237.
-/

public section

namespace TauCeti.DimensionSequence.LabeledGraph

variable {V : Type*} [DecidableEq V] [Fintype V]

section Bounds

variable {S : Type*} (G : S → LabeledGraph V) (B : S → Set (V → ℤ))
  (hsingle : ∀ s i, Pi.single i 1 ∈ B s)
  (hpull : ∀ s i, @Quiver.IsSink V (G s).toQuiver i →
    ∃ t, (G s).reflectAt i = G t ∧
      ∀ x ∈ B t, (G s).reflection i x ∈ B s ∨ -((G s).reflection i x) ∈ B s)

include hsingle hpull

/-- If the candidate sets contain the simples and are closed up to sign under pulling back
across sinks, any vector sent to a simple by an admissible list belongs up to sign to the
initial set. Neither the candidates nor any of the intermediate vectors need be nonnegative. -/
theorem mem_or_neg_mem_of_reflectionList_eq_single (s : S) {l : List V} {j : V} {x : V → ℤ}
    (hl : Quiver.IsSinkAdmissible (G s).toQuiver l)
    (hj : (G s).reflectionList l x = Pi.single j 1) : x ∈ B s ∨ -x ∈ B s := by
  induction l generalizing s x with
  | nil =>
    simp only [reflectionList_nil, LinearEquiv.refl_apply] at hj
    exact Or.inl (hj.symm ▸ hsingle s j)
  | cons i l ih =>
    obtain ⟨hi, hl⟩ := Quiver.isSinkAdmissible_cons.mp hl
    obtain ⟨t, ht, hB⟩ := hpull s i hi
    rw [← toQuiver_reflectAt, ht] at hl
    rw [reflectionList_cons, LinearEquiv.trans_apply, ht] at hj
    rcases ih t hl hj with hy | hy
    · simpa only [reflection_reflection] using hB _ hy
    · simpa only [map_neg, reflection_reflection, neg_neg, or_comm] using hB _ hy

/-- The signed bound gives an upper bound on the branch system whenever the candidate set
at the initial graph is nonnegative. -/
theorem branchSystem_subset_of_reflection (s : S)
    (hnonneg : ∀ x ∈ B s, 0 ≤ x) : (G s).branchSystem ⊆ B s := by
  intro x hx
  obtain ⟨hn, l, hl, j, hj⟩ := (G s).mem_branchSystem_iff.mp hx
  rcases mem_or_neg_mem_of_reflectionList_eq_single G B hsingle hpull s hl hj with h | h
  · exact h
  · have hzero : x = 0 := le_antisymm (neg_nonneg.mp (hnonneg (-x) h)) hn
    simpa only [hzero, neg_zero] using h

end Bounds

/-- Pull back the simple vector at each vertex in the list through the reflections before
that vertex, using the labels at each step. -/
@[expose] def pullbacks (G : LabeledGraph V) : List V → List (V → ℤ)
  | [] => []
  | i :: l => Pi.single i 1 :: ((G.reflectAt i).pullbacks l).map (G.reflection i)

variable (G : LabeledGraph V)

@[simp] theorem pullbacks_nil : G.pullbacks [] = [] := (rfl)

@[simp] theorem pullbacks_cons (i : V) (l : List V) :
    G.pullbacks (i :: l) = Pi.single i 1 :: ((G.reflectAt i).pullbacks l).map (G.reflection i) :=
  (rfl)

/-- Compute the pullbacks for `m` on the graph reached after `l`, then pull them back
through `l` in the same order. -/
theorem pullbacks_append (l m : List V) :
    G.pullbacks (l ++ m) = G.pullbacks l ++
      ((G.reflectList l).pullbacks m).map (G.reflectionList l).symm := by
  induction l generalizing G with
  | nil => exact (List.map_id (G.pullbacks m)).symm
  | cons i l ih =>
    simp only [List.cons_append, pullbacks_cons, ih, List.map_append, List.map_map,
      reflectList_cons, reflectionList_cons, LinearEquiv.trans_symm, reflection_symm]
    rfl

@[simp] theorem length_pullbacks (l : List V) : (G.pullbacks l).length = l.length := by
  induction l generalizing G with
  | nil => simp
  | cons i l ih => simp [ih]

/-- The pullbacks are exactly the vectors sent by a proper prefix to the simple at the
next vertex of the list. No admissibility or positivity is required. -/
theorem mem_pullbacks_iff {l : List V} {x : V → ℤ} :
    x ∈ G.pullbacks l ↔ ∃ p i t, l = p ++ i :: t ∧ G.reflectionList p x = Pi.single i 1 := by
  induction l generalizing G x with
  | nil => simp
  | cons i l ih =>
    rw [pullbacks_cons, List.mem_cons, List.mem_map]
    constructor
    · rintro (rfl | ⟨y, hy, rfl⟩)
      · exact ⟨[], i, l, rfl, by simp⟩
      obtain ⟨p, j, t, rfl, hj⟩ := (ih _).mp hy
      refine ⟨i :: p, j, t, rfl, ?_⟩
      rw [reflectionList_cons, LinearEquiv.trans_apply, reflection_reflection, hj]
    · rintro ⟨_ | ⟨k, p⟩, j, t, he, hj⟩
      · obtain ⟨rfl, rfl⟩ := List.cons.inj he
        exact Or.inl (by simpa using hj)
      · obtain ⟨rfl, rfl⟩ := List.cons.inj he
        rw [reflectionList_cons, LinearEquiv.trans_apply] at hj
        exact Or.inr ⟨_, (ih _).mpr ⟨p, j, t, rfl, hj⟩, G.reflection_reflection _ x⟩

/-- Each nonnegative pullback along a sink-admissible list is a branch, witnessed by the
prefix before the corresponding sink. -/
theorem mem_branchSystem_of_mem_pullbacks {l : List V} {x : V → ℤ}
    (hl : Quiver.IsSinkAdmissible G.toQuiver l) (hx : x ∈ G.pullbacks l) (hn : 0 ≤ x) :
    x ∈ G.branchSystem := by
  obtain ⟨p, i, t, rfl, hi⟩ := G.mem_pullbacks_iff.mp hx
  exact G.mem_branchSystem_iff.mpr ⟨hn, p, (Quiver.isSinkAdmissible_append.mp hl).1, i, hi⟩

end TauCeti.DimensionSequence.LabeledGraph
