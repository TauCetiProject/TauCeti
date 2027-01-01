/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Species.Orientation
public import TauCeti.RepresentationTheory.Species.SinkSequence
import TauCeti.RepresentationTheory.Species.ShortSequences

/-!
# Branches of type H₃

The dimension-sequence orientations of `CoxeterMatrix.H₃` are exactly the twenty
graphs `h₃ a b k`. Each has fifteen branches. Five passes through any complete
sink-admissible order restore the labels and negate every vector over any commutative
ring. The pullbacks of the successive simple vectors give the entire branch system.

For the count we use the word obtained by repeating `h₃Order a b` five times.
Closure of its pullbacks up to sign across sinks accounts for branches witnessed
by arbitrary admissible lists.

## References

* P. Dowbor, C. M. Ringel and D. Simson, *Hereditary artinian rings of finite
  representation type*, LNM 832 (1980), §3, Theorem 1 and the H₃ example on p. 237.
-/

public section

namespace TauCeti.DimensionSequence.LabeledGraph

/-- The path of type H₃. The first flag directs the three-edge from 0 to 1 when true,
the second directs the five-edge from 1 to 2 when true. The rotation starts at
`[1, 2, 2, 1, 3]` in the order used by the sink recurrence. -/
def h₃ (a b : Bool) (k : Fin 5) : LabeledGraph (Fin 3) where
  label i j :=
    if (i, j) = (if a then (0, 1) else (1, 0)) then [1, 1, 1]
    else if (i, j) = (if b then (1, 2) else (2, 1)) then [1, 2, 2, 1, 3].rotate k.val
    else [0, 0]
  isDimensionSequence i j := by
    split_ifs <;>
      first | exact typeA₂.1 | exact schofield_dimensionSequence.rotate _ | exact .base

@[simp] theorem label_h₃ (a b : Bool) (k : Fin 5) (i j : Fin 3) :
    (h₃ a b k).label i j =
      if (i, j) = (if a then (0, 1) else (1, 0)) then [1, 1, 1]
      else if (i, j) = (if b then (1, 2) else (2, 1)) then [1, 2, 2, 1, 3].rotate k.val
      else [0, 0] := (rfl)

/-- The two directions and the rotation uniquely determine the graph and can be
recovered from its labels. -/
@[simp] theorem h₃_eq_h₃_iff {a b a' b' : Bool} {k k' : Fin 5} :
    h₃ a b k = h₃ a' b' k' ↔ a = a' ∧ b = b' ∧ k = k' := by
  constructor
  · intro h
    have he : ∀ i j, (h₃ a b k).label i j = (h₃ a' b' k').label i j := by
      intro i j
      rw [h]
    clear h
    simp only [label_h₃] at he
    revert he
    decide +revert +kernel
  · rintro ⟨rfl, rfl, rfl⟩
    rfl

/-- Reflection reverses each incident edge and advances the five-term label at 1 and 2.
Use this formula explicitly so that `simp` can cancel inverse reflections first. -/
theorem reflectAt_h₃ (a b : Bool) (k : Fin 5) (i : Fin 3) :
    (h₃ a b k).reflectAt i = h₃ (if i = 2 then a else !a) (if i = 0 then b else !b)
      (if i = 0 then k else k + 1) := by
  ext j l : 3
  decide +revert +kernel

/-- Each choice of directions and rotation orients the Coxeter matrix of type H₃. -/
@[simp] theorem isOrientation_h₃ (a b : Bool) (k : Fin 5) :
    (h₃ a b k).IsOrientation CoxeterMatrix.H₃ := by
  constructor
  · decide +revert +kernel
  · intro i j
    fin_cases i <;> fin_cases j <;> decide +revert +kernel

/-- The four edge orientations and five rotations exhaust the graphs of type H₃. -/
theorem IsOrientation.exists_eq_h₃ {G : LabeledGraph (Fin 3)}
    (h : G.IsOrientation CoxeterMatrix.H₃) : ∃ a b k, G = h₃ a b k := by
  obtain ⟨a, h01, h10⟩ : ∃ a : Bool,
      G.label 0 1 = (if a then [1, 1, 1] else [0, 0]) ∧
      G.label 1 0 = (if a then [0, 0] else [1, 1, 1]) := by
    rcases h.edge 0 1 (by decide) with ⟨hl, he⟩ | ⟨he, hl⟩
    · exact ⟨true, (G.isDimensionSequence 0 1).eq_of_length_eq_three hl, he⟩
    · exact ⟨false, he, (G.isDimensionSequence 1 0).eq_of_length_eq_three hl⟩
  obtain ⟨b, k, h12, h21⟩ : ∃ (b : Bool) (k : Fin 5),
      G.label 1 2 = (if b then [1, 2, 2, 1, 3].rotate k.val else [0, 0]) ∧
      G.label 2 1 = (if b then [0, 0] else [1, 2, 2, 1, 3].rotate k.val) := by
    rcases h.edge 1 2 (by decide) with ⟨hl, he⟩ | ⟨he, hl⟩
    · obtain ⟨k, hk⟩ := (G.isDimensionSequence 1 2).exists_rotate_of_length_eq_five hl
      exact ⟨true, k, hk, he⟩
    · obtain ⟨k, hk⟩ := (G.isDimensionSequence 2 1).exists_rotate_of_length_eq_five hl
      exact ⟨false, k, he, hk⟩
  obtain ⟨h02, h20⟩ := (h.eq_two_iff (i := 0) (j := 2) (by decide)).mp (by decide)
  refine ⟨a, b, k, ?_⟩
  ext i j : 3
  fin_cases i <;> fin_cases j <;> cases a <;> cases b <;>
    simp [h.loopless, h01, h10, h02, h20, h12, h21]

/-- A complete sink ordering, choosing vertex 0 first when both ends are sinks. -/
def h₃Order : Bool → Bool → List (Fin 3)
  | true, true => [2, 1, 0]
  | true, false => [1, 0, 2]
  | false, true => [0, 2, 1]
  | false, false => [0, 1, 2]

/-- For the chain `0 → 1 → 2` the order starts at vertex 2. -/
@[simp] theorem h₃Order_true_true : h₃Order true true = [2, 1, 0] := (rfl)

/-- For two arrows into the middle vertex the order starts there. -/
@[simp] theorem h₃Order_true_false : h₃Order true false = [1, 0, 2] := (rfl)

/-- For two arrows out of the middle vertex the order visits both ends first. -/
@[simp] theorem h₃Order_false_true : h₃Order false true = [0, 2, 1] := (rfl)

/-- For the chain `2 → 1 → 0` the order starts at vertex 0. -/
@[simp] theorem h₃Order_false_false : h₃Order false false = [0, 1, 2] := (rfl)

/-- The order visits each vertex exactly once. -/
theorem h₃Order_perm (a b : Bool) : (h₃Order a b).Perm [0, 1, 2] := by
  rw [← List.mem_permutations']
  cases a <;> cases b <;> decide +kernel

/-- Each vertex is a sink when reached by the chosen order. -/
theorem isSinkAdmissible_h₃Order (a b : Bool) (k : Fin 5) :
    Quiver.IsSinkAdmissible (h₃ a b k).toQuiver (h₃Order a b) := by
  decide +revert +kernel

/-- Rotating the five-term label does not change the quiver of H₃. -/
theorem toQuiver_h₃_eq (a b : Bool) (k k' : Fin 5) :
    (h₃ a b k).toQuiver = (h₃ a b k').toQuiver := by
  refine congrArg _root_.Quiver.mk (funext fun i => funext fun j => ?_)
  rw [hom_toQuiver, hom_toQuiver]
  apply congrArg PLift
  apply propext
  decide +revert +kernel

/-- A complete sink order valid at one rotation can be repeated any number of times
from any rotation of the five-term label. -/
theorem isSinkAdmissible_h₃_replicate {a b : Bool} {k : Fin 5} {l : List (Fin 3)}
    (hp : l.Perm [0, 1, 2]) (hl : Quiver.IsSinkAdmissible (h₃ a b k).toQuiver l)
    (k' : Fin 5) (n : ℕ) :
    Quiver.IsSinkAdmissible (h₃ a b k').toQuiver (List.replicate n l).flatten := by
  rw [toQuiver_h₃_eq a b k' k]
  have hnd := hp.nodup_iff.mpr (by decide)
  have hall : ∀ i, i ∈ l := fun i =>
    hp.mem_iff.mpr ((by decide : ∀ j : Fin 3, j ∈ [0, 1, 2]) i)
  exact hl.flatten_replicate (Quiver.reflectList_eq_self _ hnd hall) n

private abbrev State := Bool × Bool × Fin 5

private def diagram (s : State) := h₃ s.1 s.2.1 s.2.2

variable {G : LabeledGraph (Fin 3)}

/-- Five complete passes in any order restore the labels. Ten rotations preserve
both the constant three-term label and the five-term label. -/
theorem IsOrientation.reflectList_flatten_replicate_five_eq_self_H₃
    (h : G.IsOrientation CoxeterMatrix.H₃) {l : List (Fin 3)} (hp : l.Perm [0, 1, 2]) :
    G.reflectList (List.replicate 5 l).flatten = G := by
  have hall : ∀ i, i ∈ l := fun i =>
    hp.mem_iff.mpr ((by decide : ∀ j : Fin 3, j ∈ [0, 1, 2]) i)
  ext i j : 3
  by_cases hij : i = j
  · subst j
    rw [(h.reflectList _).loopless, h.loopless]
  rw [G.label_reflectList_flatten_replicate (hp.nodup_iff.mpr (by decide))
    hij (hall i) (hall j)]
  obtain ⟨a, b, k, rfl⟩ := h.exists_eq_h₃
  rw [label_h₃]
  have hk := List.rotate_length_mul (([1, 2, 2, 1, 3] : List ℕ).rotate k.val) 2
  rw [List.length_rotate] at hk
  split_ifs <;> first | rfl | exact hk

/-- Five passes through any complete sink-admissible order negate every vector.
The coefficients come from the current labels at each of the fifteen steps. -/
theorem IsOrientation.reflectionList_flatten_replicate_five_eq_neg_H₃
    (h : G.IsOrientation CoxeterMatrix.H₃) {l : List (Fin 3)}
    (hp : l.Perm [0, 1, 2]) (hl : Quiver.IsSinkAdmissible G.toQuiver l)
    {R : Type*} [CommRing R] (x : Fin 3 → R) :
    G.reflectionList (List.replicate 5 l).flatten x = -x := by
  refine G.reflectionList_eq_neg_of_single ?_ x
  obtain ⟨a, b, k, rfl⟩ := h.exists_eq_h₃
  exact (by decide +kernel : ∀ s : State, ∀ p ∈ ([0, 1, 2] : List (Fin 3)).permutations',
    Quiver.IsSinkAdmissible (diagram s).toQuiver p →
      ∀ i, (diagram s).reflectionList (List.replicate 5 p).flatten (Pi.single i (1 : ℤ)) =
        -(Pi.single i 1)) (a, b, k) l (List.mem_permutations'.mpr hp) hl

private def next (s : State) (i : Fin 3) : State :=
  (if i = 2 then s.1 else !s.1, if i = 0 then s.2.1 else !s.2.1,
   if i = 0 then s.2.2 else s.2.2 + 1)

private def candidates (s : State) :=
  (diagram s).pullbacks (List.replicate 5 (h₃Order s.1 s.2.1)).flatten

private theorem pullbacks_perm_candidates :
    ∀ s : State, ∀ p ∈ ([0, 1, 2] : List (Fin 3)).permutations',
      Quiver.IsSinkAdmissible (diagram s).toQuiver p →
        ((diagram s).pullbacks (List.replicate 5 p).flatten).Perm (candidates s) := by
  decide +kernel

private theorem simple_mem_candidates :
    ∀ s i, Pi.single i 1 ∈ candidates s := by decide +kernel

private theorem nonneg_candidates :
    ∀ s, ∀ x ∈ candidates s, 0 ≤ x := by decide +kernel

private theorem nodup_candidates : ∀ s, (candidates s).Nodup := by decide +kernel

private theorem reflection_mem_or_neg_mem_candidates :
    ∀ s i, (∀ j, (diagram s).label i j = [0, 0]) →
      ∀ x ∈ candidates (next s i), (diagram s).reflection i x ∈ candidates s ∨
        -((diagram s).reflection i x) ∈ candidates s := by decide +kernel

/-- Five passes through any complete sink-admissible order reconstruct the entire branch
system from the successive sink simples. -/
theorem IsOrientation.branchSystem_H₃ (h : G.IsOrientation CoxeterMatrix.H₃)
    {l : List (Fin 3)} (hp : l.Perm [0, 1, 2]) (hl : Quiver.IsSinkAdmissible G.toQuiver l) :
    G.branchSystem = {x | x ∈ G.pullbacks (List.replicate 5 l).flatten} := by
  obtain ⟨a, b, k, rfl⟩ := h.exists_eq_h₃
  have hperm := pullbacks_perm_candidates (a, b, k) l (List.mem_permutations'.mpr hp) hl
  have hsub := branchSystem_subset_of_reflection diagram (fun s => {x | x ∈ candidates s})
    simple_mem_candidates (fun s i hi => ⟨next s i, reflectAt_h₃ s.1 s.2.1 s.2.2 i,
      reflection_mem_or_neg_mem_candidates s i (((diagram s).isSink_iff i).mp hi)⟩)
    (a, b, k) (nonneg_candidates (a, b, k))
  refine Set.Subset.antisymm (fun _ hx => hperm.mem_iff.mpr (hsub hx)) fun x hx => ?_
  exact (h₃ a b k).mem_branchSystem_of_mem_pullbacks (isSinkAdmissible_h₃_replicate hp hl k 5)
    hx (nonneg_candidates (a, b, k) x (hperm.mem_iff.mp hx))

/-- Type H₃ has fifteen branches in every orientation and rotation. -/
theorem IsOrientation.ncard_branchSystem_H₃
    (h : G.IsOrientation CoxeterMatrix.H₃) : G.branchSystem.ncard = 15 := by
  obtain ⟨a, b, k, rfl⟩ := h.exists_eq_h₃
  have he : (h₃ a b k).branchSystem = ↑(candidates (a, b, k)).toFinset := by
    rw [h.branchSystem_H₃ (h₃Order_perm a b) (isSinkAdmissible_h₃Order a b k)]
    ext x
    exact List.mem_toFinset.symm
  rw [he, Set.ncard_coe_finset, List.toFinset_card_of_nodup (nodup_candidates _)]
  rw [candidates, length_pullbacks]
  cases a <;> cases b <;> rfl

/-- The branch system of any dimension-sequence orientation of H₃ is finite. -/
theorem IsOrientation.finite_branchSystem_H₃
    (h : G.IsOrientation CoxeterMatrix.H₃) : G.branchSystem.Finite :=
  Set.finite_of_ncard_ne_zero (by rw [h.ncard_branchSystem_H₃]; decide)

end TauCeti.DimensionSequence.LabeledGraph
