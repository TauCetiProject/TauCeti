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
# Branches of type H₄

Every orientation of the path with edge exponents 3, 3 and 5 has sixty branches.
The three directions and the rotation of the five-term dimension sequence give
forty labeled graphs. For each graph we pull the successive simple vectors back
along fifteen passes through a complete sink order. The lists contain all simples
and are closed up to sign under pullback across every sink, so they account for
arbitrary admissible lists.

This adapts the argument in `TauCeti.RepresentationTheory.Species.H3` to H₄.
The label on the edge of exponent five rotates at each of its endpoints.
The branch vectors have integral coordinates even in this noncrystallographic type.

## References

* P. Dowbor, C. M. Ringel and D. Simson, *Hereditary artinian rings of finite
  representation type*, LNM 832 (1980), §3, Theorem 1, p. 237.
-/

public section

namespace TauCeti.DimensionSequence.LabeledGraph

/-- The path of type H₄. A true flag directs the corresponding edge from the
smaller vertex to the larger one. The five-edge joins vertices 2 and 3. -/
def h₄ (a b c : Bool) (k : Fin 5) : LabeledGraph (Fin 4) where
  label i j :=
    if (i, j) = (if a then (0, 1) else (1, 0)) then [1, 1, 1]
    else if (i, j) = (if b then (1, 2) else (2, 1)) then [1, 1, 1]
    else if (i, j) = (if c then (2, 3) else (3, 2)) then [1, 2, 2, 1, 3].rotate k.val
    else [0, 0]
  isDimensionSequence i j := by
    split_ifs <;>
      first | exact typeA₂.1 | exact schofield_dimensionSequence.rotate _ | exact .base

@[simp] theorem label_h₄ (a b c : Bool) (k : Fin 5) (i j : Fin 4) :
    (h₄ a b c k).label i j =
      if (i, j) = (if a then (0, 1) else (1, 0)) then [1, 1, 1]
      else if (i, j) = (if b then (1, 2) else (2, 1)) then [1, 1, 1]
      else if (i, j) = (if c then (2, 3) else (3, 2)) then [1, 2, 2, 1, 3].rotate k.val
      else [0, 0] := (rfl)

/-- Reflection reverses all incident edges and advances the five-term label
when the reflecting vertex is 2 or 3. -/
theorem reflectAt_h₄ (a b c : Bool) (k : Fin 5) (i : Fin 4) :
    (h₄ a b c k).reflectAt i =
      h₄ (if i = 0 ∨ i = 1 then !a else a) (if i = 1 ∨ i = 2 then !b else b)
        (if i = 2 ∨ i = 3 then !c else c) (if i = 2 ∨ i = 3 then k + 1 else k) := by
  ext j l : 3
  fin_cases i <;> decide +revert +kernel

/-- Each choice of directions and rotation orients the Coxeter matrix of type H₄. -/
@[simp] theorem isOrientation_h₄ (a b c : Bool) (k : Fin 5) :
    (h₄ a b c k).IsOrientation CoxeterMatrix.H₄ := by
  constructor
  · decide +revert +kernel
  · intro i j
    fin_cases i <;> fin_cases j <;> decide +revert +kernel

/-- The eight edge orientations and five rotations exhaust the graphs of type H₄. -/
theorem IsOrientation.exists_eq_h₄ {G : LabeledGraph (Fin 4)}
    (h : G.IsOrientation CoxeterMatrix.H₄) : ∃ a b c k, G = h₄ a b c k := by
  have threeEdge (i j : Fin 4) (hne : i ≠ j) (hlen : CoxeterMatrix.H₄ i j = 3) :
      ∃ d : Bool, G.label i j = (if d then [1, 1, 1] else [0, 0]) ∧
        G.label j i = (if d then [0, 0] else [1, 1, 1]) := by
    have hedge := h.edge i j hne
    rw [hlen] at hedge
    rcases hedge with ⟨hl, he⟩ | ⟨he, hl⟩
    · exact ⟨true, (G.isDimensionSequence i j).eq_of_length_eq_three hl, he⟩
    · exact ⟨false, he, (G.isDimensionSequence j i).eq_of_length_eq_three hl⟩
  obtain ⟨a, h01, h10⟩ := threeEdge 0 1 (by decide) (by decide)
  obtain ⟨b, h12, h21⟩ := threeEdge 1 2 (by decide) (by decide)
  obtain ⟨c, k, h23, h32⟩ : ∃ (c : Bool) (k : Fin 5),
      G.label 2 3 = (if c then [1, 2, 2, 1, 3].rotate k.val else [0, 0]) ∧
      G.label 3 2 = (if c then [0, 0] else [1, 2, 2, 1, 3].rotate k.val) := by
    rcases h.edge 2 3 (by decide) with ⟨hl, he⟩ | ⟨he, hl⟩
    · obtain ⟨k, hk⟩ := (G.isDimensionSequence 2 3).exists_rotate_of_length_eq_five hl
      exact ⟨true, k, hk, he⟩
    · obtain ⟨k, hk⟩ := (G.isDimensionSequence 3 2).exists_rotate_of_length_eq_five hl
      exact ⟨false, k, he, hk⟩
  obtain ⟨h02, h20⟩ := (h.eq_two_iff (i := 0) (j := 2) (by decide)).mp (by decide)
  obtain ⟨h03, h30⟩ := (h.eq_two_iff (i := 0) (j := 3) (by decide)).mp (by decide)
  obtain ⟨h13, h31⟩ := (h.eq_two_iff (i := 1) (j := 3) (by decide)).mp (by decide)
  refine ⟨a, b, c, k, ?_⟩
  ext i j : 3
  fin_cases i <;> fin_cases j <;> cases a <;> cases b <;> cases c <;>
    simp [h.loopless, h01, h10, h12, h21, h23, h32, h02, h20, h03, h30, h13, h31]

/-- The three directions and the rotation are recoverable from the labels. -/
@[simp] theorem h₄_eq_h₄_iff {a b c a' b' c' : Bool} {k k' : Fin 5} :
    h₄ a b c k = h₄ a' b' c' k' ↔ a = a' ∧ b = b' ∧ c = c' ∧ k = k' := by
  constructor
  · intro h
    have he (i j : Fin 4) : (h₄ a b c k).label i j = (h₄ a' b' c' k').label i j := by
      rw [h]
    clear h
    revert he
    decide +revert +kernel
  · rintro ⟨rfl, rfl, rfl, rfl⟩
    rfl

/-! ## A complete sink order and its successive pullbacks -/

private abbrev State := Bool × Bool × Bool × Fin 5

private def diagram (s : State) := h₄ s.1 s.2.1 s.2.2.1 s.2.2.2

private def next (s : State) (i : Fin 4) : State :=
  (if i = 0 ∨ i = 1 then !s.1 else s.1, if i = 1 ∨ i = 2 then !s.2.1 else s.2.1,
   if i = 2 ∨ i = 3 then !s.2.2.1 else s.2.2.1, if i = 2 ∨ i = 3 then s.2.2.2 + 1 else s.2.2.2)

-- Choose the least available sink among the vertices not yet visited.
private def order : Bool → Bool → Bool → List (Fin 4)
  | false, false, false => [0, 1, 2, 3]
  | true,  false, false => [1, 0, 2, 3]
  | false, true,  false => [0, 2, 1, 3]
  | true,  true,  false => [2, 1, 0, 3]
  | false, false, true  => [0, 1, 3, 2]
  | true,  false, true  => [1, 0, 3, 2]
  | false, true,  true  => [0, 3, 2, 1]
  | true,  true,  true  => [3, 2, 1, 0]

private def word (s : State) := (List.replicate 15 (order s.1 s.2.1 s.2.2.1)).flatten

private theorem order_perm (a b c : Bool) : (order a b c).Perm [0, 1, 2, 3] := by
  rw [← List.mem_permutations']
  decide +revert +kernel

private theorem admissible_order (s : State) :
    Quiver.IsSinkAdmissible (diagram s).toQuiver (order s.1 s.2.1 s.2.2.1) := by
  decide +revert +kernel

private theorem admissible_word (s : State) :
    Quiver.IsSinkAdmissible (diagram s).toQuiver (word s) := by
  have hp := order_perm s.1 s.2.1 s.2.2.1
  have hall : ∀ i, i ∈ order s.1 s.2.1 s.2.2.1 :=
    fun i => hp.mem_iff.mpr ((by decide : ∀ j : Fin 4, j ∈ [0, 1, 2, 3]) i)
  exact (admissible_order s).flatten_replicate
    (Quiver.reflectList_eq_self _ (hp.nodup_iff.mpr (by decide)) hall) 15

-- Evaluate the four coordinates directly. This keeps the kernel calculation free
-- of nested finite sums and linear equivalences. The state still changes at every step.
private abbrev Vec := ℤ × ℤ × ℤ × ℤ

private def vector (x : Vec) : Fin 4 → ℤ := ![x.1, x.2.1, x.2.2.1, x.2.2.2]

private theorem vector_injective : Function.Injective vector := by
  intro x y he
  exact Prod.ext (congrFun he 0)
    (Prod.ext (congrFun he 1) (Prod.ext (congrFun he 2) (congrFun he 3)))

private theorem vector_nonneg {x : Vec} (hx : 0 ≤ x) : 0 ≤ vector x := by
  intro i
  fin_cases i
  · exact hx.1
  · exact hx.2.1
  · exact hx.2.2.1
  · exact hx.2.2.2

private theorem vector_neg (x : Vec) : vector (-x) = -vector x := by
  funext i
  fin_cases i <;> rfl

private def coord : Fin 4 → Vec
  | 0 => (1, 0, 0, 0)
  | 1 => (0, 1, 0, 0)
  | 2 => (0, 0, 1, 0)
  | 3 => (0, 0, 0, 1)

private theorem vector_coord (i : Fin 4) : vector (coord i) = Pi.single i 1 := by
  funext j
  decide +revert +kernel

private def weight (s : State) : ℤ := [1, 2, 2, 1, 3].getD s.2.2.2.val 0

private def step (s : State) (i : Fin 4) (x : Vec) : Vec :=
  let (a, b, c, d) := x
  match i with
  | 0 => (b - a, b, c, d)
  | 1 => (a, a + c - b, c, d)
  | 2 => (a, b, b + weight s * d - c, d)
  | 3 => (a, b, c, weight s * c - d)

private theorem incoming (s : State) (i : Fin 4) (hi : ∀ j, (diagram s).label i j = [0, 0]) :
    ∀ j, (((diagram s).label j i).headD 0 : ℤ) =
      (match i with
       | 0 => ![0, 1, 0, 0]
       | 1 => ![1, 0, 1, 0]
       | 2 => ![0, 1, 0, weight s]
       | 3 => ![0, 0, weight s, 0]) j := by
  decide +revert +kernel

private theorem vector_step (s : State) (i : Fin 4) (hi : @Quiver.IsSink _ (diagram s).toQuiver i)
    (x : Vec) : vector (step s i x) = (diagram s).reflection i (vector x) := by
  funext j
  by_cases hj : j = i
  · subst j
    rw [reflection_apply_self, Finset.sum_erase_eq_sub (Finset.mem_univ _), Fin.sum_univ_four]
    simp only [incoming s i (((diagram s).isSink_iff i).mp hi)]
    fin_cases i <;> simp [step, vector] <;> ring
  · rw [reflection_apply_of_ne _ hj]
    fin_cases i <;> fin_cases j <;> first | rfl | exact (hj rfl).elim

private def rows (s : State) : List (Fin 4) → List Vec
  | [] => []
  | i :: l => coord i :: (rows (next s i) l).map (step s i)

private theorem map_vector_rows (s : State) {l : List (Fin 4)}
    (hl : Quiver.IsSinkAdmissible (diagram s).toQuiver l) :
    (rows s l).map vector = (diagram s).pullbacks l := by
  induction l generalizing s with
  | nil => simp [rows]
  | cons i l ih =>
    obtain ⟨hi, ht⟩ := Quiver.isSinkAdmissible_cons.mp hl
    have hr : (diagram s).reflectAt i = diagram (next s i) :=
      reflectAt_h₄ s.1 s.2.1 s.2.2.1 s.2.2.2 i
    rw [← toQuiver_reflectAt, hr] at ht
    rw [rows, List.map_cons, vector_coord, pullbacks_cons, hr, ← ih _ ht]
    rw [List.map_map, List.map_map]
    exact congrArg (List.cons _) (List.map_congr_left fun x _ => vector_step s i hi x)

private def candidates (s : State) := rows s (word s)

-- Partition the checks by the first two directions to bound the size of each kernel reduction.
private theorem candidates_spec (s : State) :
    (∀ x ∈ candidates s, 0 ≤ x) ∧ (candidates s).Nodup ∧ ∀ i, coord i ∈ candidates s := by
  obtain ⟨a, b, c, k⟩ := s
  cases a <;> cases b <;> decide +revert +kernel

private theorem candidates_closed (s : State) (i : Fin 4)
    (hi : ∀ j, (diagram s).label i j = [0, 0]) :
    ∀ x ∈ candidates (next s i), step s i x ∈ candidates s ∨ -step s i x ∈ candidates s := by
  obtain ⟨a, b, c, k⟩ := s
  cases a <;> cases b <;> decide +revert +kernel

-- Transfer all the finite checks through a single comparison with the abstract pullbacks.
private theorem pullbacks_eq_map (s : State) :
    (diagram s).pullbacks (word s) = (candidates s).map vector :=
  (map_vector_rows s (admissible_word s)).symm

private theorem pullbacks_nonneg (s : State) (x : Fin 4 → ℤ)
    (hx : x ∈ (diagram s).pullbacks (word s)) : 0 ≤ x := by
  rw [pullbacks_eq_map] at hx
  obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hx
  exact vector_nonneg ((candidates_spec s).1 v hv)

private theorem branchSystem_diagram (s : State) :
    (diagram s).branchSystem = {x | x ∈ (diagram s).pullbacks (word s)} := by
  refine Set.Subset.antisymm ?_ fun x hx =>
    (diagram s).mem_branchSystem_of_mem_pullbacks (admissible_word s) hx (pullbacks_nonneg s x hx)
  refine branchSystem_subset_of_reflection diagram
    (fun t => {x | x ∈ (diagram t).pullbacks (word t)}) ?_ ?_ s (pullbacks_nonneg s)
  · intro t i
    rw [Set.mem_ofPred, pullbacks_eq_map]
    exact List.mem_map.mpr ⟨coord i, (candidates_spec t).2.2 i, vector_coord i⟩
  · intro t i hi
    refine ⟨next t i, reflectAt_h₄ t.1 t.2.1 t.2.2.1 t.2.2.2 i, ?_⟩
    intro x hx
    rw [Set.mem_ofPred, pullbacks_eq_map] at hx
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hx
    rw [Set.mem_ofPred, Set.mem_ofPred, pullbacks_eq_map, ← vector_step t i hi, ← vector_neg]
    exact (candidates_closed t i (((diagram t).isSink_iff i).mp hi) v hv).imp
      (List.mem_map_of_mem (f := vector)) (List.mem_map_of_mem (f := vector))

variable {G : LabeledGraph (Fin 4)}

/-- In type H₄ there is a complete sink order whose first fifteen passes give
each branch exactly once as a pullback of a successive simple vector. -/
theorem IsOrientation.exists_branchSystem_eq_pullbacks_H₄
    (h : G.IsOrientation CoxeterMatrix.H₄) :
    ∃ l : List (Fin 4), l.Perm [0, 1, 2, 3] ∧ Quiver.IsSinkAdmissible G.toQuiver l ∧
      (G.pullbacks (List.replicate 15 l).flatten).Nodup ∧
      G.branchSystem = {x | x ∈ G.pullbacks (List.replicate 15 l).flatten} := by
  obtain ⟨a, b, c, k, rfl⟩ := h.exists_eq_h₄
  let s : State := (a, b, c, k)
  refine ⟨order a b c, order_perm a b c, admissible_order s, ?_, branchSystem_diagram s⟩
  have hn : ((diagram s).pullbacks (word s)).Nodup := by
    rw [pullbacks_eq_map]
    exact (candidates_spec s).2.1.map vector_injective
  exact hn

/-- Every dimension-sequence orientation of H₄ has exactly sixty branches. -/
theorem IsOrientation.ncard_branchSystem_H₄ (h : G.IsOrientation CoxeterMatrix.H₄) :
    G.branchSystem.ncard = 60 := by
  obtain ⟨l, hp, _, hnd, he⟩ := h.exists_branchSystem_eq_pullbacks_H₄
  have he' : G.branchSystem = ↑(G.pullbacks (List.replicate 15 l).flatten).toFinset := by
    ext x
    rw [he, Set.mem_ofPred, Finset.mem_coe, List.mem_toFinset]
  rw [he', Set.ncard_coe_finset, List.toFinset_card_of_nodup hnd, length_pullbacks]
  simp [hp.length_eq]

/-- The branch system of any dimension-sequence orientation of H₄ is finite. -/
theorem IsOrientation.finite_branchSystem_H₄ (h : G.IsOrientation CoxeterMatrix.H₄) :
    G.branchSystem.Finite :=
  Set.finite_of_ncard_ne_zero (by rw [h.ncard_branchSystem_H₄]; decide)

end TauCeti.DimensionSequence.LabeledGraph
