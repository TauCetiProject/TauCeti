/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Quiver.UnderlyingGraph
public import TauCeti.LinearAlgebra.RootSystem.FiniteType.Diagram
public import TauCeti.RepresentationTheory.Species.LabeledGraph
import TauCeti.RepresentationTheory.Quiver.Acyclic.Forest

/-!
# Crystallographic labeled graphs

The reflections of a graph labeled by dimension sequences use the current labels, which a sink
reflection rotates by one place. If every label has period two, such as `[1, 1, 1]`, `[1, 2, 1, 2]`
or `[1, 3, 1, 3, 1, 3]`, then only two coefficients occur on each edge, one for each endpoint. They
are the entries of a generalized Cartan matrix. This matrix does not change under reflection, and
at every sink the labeled reflection is the simple reflection of this fixed matrix.

If the Cartan matrix is of finite type, then each edge is labeled in one direction only and the
diagram is a forest. A loopless graph of this kind is therefore acyclic, so its sinks can be
reflected one after the other until every vertex has been used.

## Main definitions

* `TauCeti.DimensionSequence.LabeledGraph.IsCrystallographic`: every label has period two.
* `TauCeti.DimensionSequence.LabeledGraph.cartanMatrix`: the Cartan matrix read off the first two
  entries of the labels.

## Main results

* `TauCeti.DimensionSequence.LabeledGraph.IsCrystallographic.cartanMatrix_reflectList`: the Cartan
  matrix of a crystallographic graph is invariant under reflections.
* `TauCeti.DimensionSequence.LabeledGraph.reflection_eq_sub_single_mulVec`: at a sink `i` the
  labeled reflection subtracts the `i`-th entry of `A x` from the coordinate at `i`.
* `TauCeti.DimensionSequence.LabeledGraph.isGeneralizedCartan_cartanMatrix`: the matrix is a
  generalized Cartan matrix.
* `TauCeti.DimensionSequence.LabeledGraph.isAcyclic_toQuiver_of_isFiniteType`: a loopless graph
  with Cartan matrix of finite type is acyclic.

## References

* P. Dowbor, C. M. Ringel and D. Simson, *Hereditary artinian rings of finite representation
  type*, LNM 832 (1980), §§2–3, pp. 236–237.
-/

public section

open Matrix

namespace TauCeti.DimensionSequence.LabeledGraph

variable {V : Type*} {G : LabeledGraph V}

/-- A labeled graph is **crystallographic** when every label has period two: rotating it by two
places gives it back. The labels `[0, 0]`, `[1, 1, 1]`, `[1, 2, 1, 2]` and `[1, 3, 1, 3, 1, 3]` have
period two, while `[1, 2, 2, 1, 3]` does not. -/
def IsCrystallographic (G : LabeledGraph V) : Prop :=
  ∀ i j, (G.label i j).rotate 2 = G.label i j

/-- The defining condition of a crystallographic graph. -/
theorem isCrystallographic_iff :
    G.IsCrystallographic ↔ ∀ i j, (G.label i j).rotate 2 = G.label i j := Iff.rfl

variable [DecidableEq V]

/-- Reflection at any vertex preserves the crystallographic condition. -/
theorem IsCrystallographic.reflectAt (h : G.IsCrystallographic) (i : V) :
    (G.reflectAt i).IsCrystallographic := by
  intro j k
  have rot (a b : V) : ((G.label a b).rotate 1).rotate 2 = (G.label a b).rotate 1 := by
    rw [List.rotate_rotate, Nat.add_comm, ← List.rotate_rotate, h a b]
  by_cases hj : j = i
  · subst j
    simpa only [label_reflectAt_left] using rot k i
  by_cases hk : k = i
  · subst k
    simpa only [label_reflectAt_right] using rot i j
  simpa only [label_reflectAt_of_ne_of_ne _ hj hk] using h j k

/-- Reflection along any list preserves the crystallographic condition. -/
theorem IsCrystallographic.reflectList (h : G.IsCrystallographic) (l : List V) :
    (G.reflectList l).IsCrystallographic := by
  induction l generalizing G with
  | nil => exact h
  | cons i _ ih => exact ih (h.reflectAt i)

variable (G) in
/-- The **Cartan matrix** of a labeled graph. An arrow from `j` to `i` with label `[a, b, …]`
contributes `-a` to the entry `(i, j)` and `-b` to the entry `(j, i)`, and the diagonal entries are
`2`. Row `i` holds the coefficients of the reflection at `i`, so the entry `(i, j)` plays the role
of `⟨αⱼ, αᵢ^∨⟩`. Loops are ignored. -/
def cartanMatrix : Matrix V V ℤ :=
  .of fun i j ↦ if i = j then 2 else
    -(((G.label j i).headD 0 : ℤ) + (((G.label i j).rotate 1).headD 0 : ℤ))

/-- The diagonal entries of the Cartan matrix are `2`. -/
@[simp] theorem cartanMatrix_apply_self (i : V) : G.cartanMatrix i i = 2 := by
  simp [cartanMatrix]

/-- An off-diagonal entry adds the first entry of the incoming label to the second entry of the
outgoing one. At most one of the two labels is nontrivial in an oriented graph. -/
theorem cartanMatrix_apply_of_ne {i j : V} (hij : i ≠ j) :
    G.cartanMatrix i j =
      -(((G.label j i).headD 0 : ℤ) + (((G.label i j).rotate 1).headD 0 : ℤ)) := by
  simp [cartanMatrix, hij]

/-- Without an arrow from `i` to `j`, the entry `(i, j)` is the negative of the first entry of the
label from `j` to `i`. -/
theorem cartanMatrix_apply_of_label_eq {i j : V} (hij : i ≠ j) (h : G.label i j = [0, 0]) :
    G.cartanMatrix i j = -((G.label j i).headD 0 : ℤ) := by
  rw [cartanMatrix_apply_of_ne hij, h]
  simp

/-- Reflection at any vertex preserves the Cartan matrix of a crystallographic graph. -/
theorem IsCrystallographic.cartanMatrix_reflectAt (h : G.IsCrystallographic) (i : V) :
    (G.reflectAt i).cartanMatrix = G.cartanMatrix := by
  ext j k
  rcases eq_or_ne j k with rfl | hjk
  · simp
  rw [cartanMatrix_apply_of_ne hjk, cartanMatrix_apply_of_ne hjk]
  by_cases hj : j = i
  · subst j
    rw [label_reflectAt_left, label_reflectAt_right, List.rotate_rotate, h k i, add_comm]
  by_cases hk : k = i
  · subst k
    rw [label_reflectAt_left, label_reflectAt_right, List.rotate_rotate, h i j, add_comm]
  rw [label_reflectAt_of_ne_of_ne _ hj hk, label_reflectAt_of_ne_of_ne _ hk hj]

/-- Reflection along any list preserves the Cartan matrix of a crystallographic graph. -/
theorem IsCrystallographic.cartanMatrix_reflectList (h : G.IsCrystallographic)
    (l : List V) : (G.reflectList l).cartanMatrix = G.cartanMatrix := by
  induction l generalizing G with
  | nil => rfl
  | cons i l ih => rw [reflectList_cons, ih (h.reflectAt i), h.cartanMatrix_reflectAt]

omit [DecidableEq V] in
/-- Every rotation of a nontrivial label starts with a positive entry. -/
private theorem headD_rotate_pos {i j : V} (h : G.label i j ≠ [0, 0]) (n : ℕ) :
    0 < ((G.label i j).rotate n).headD 0 := by
  have hpos := (G.isDimensionSequence i j).length_pos
  refine (G.isDimensionSequence i j).pos_of_mem h ?_
  rw [← List.mem_rotate (n := n)]
  cases hl : (G.label i j).rotate n with
  | nil => simp [List.rotate_eq_nil_iff] at hl; simp [hl] at hpos
  | cons a l => simp

/-- An off-diagonal entry vanishes exactly when there is no arrow in either direction. -/
theorem cartanMatrix_apply_eq_zero_iff {i j : V} (hij : i ≠ j) :
    G.cartanMatrix i j = 0 ↔ G.label i j = [0, 0] ∧ G.label j i = [0, 0] := by
  rw [cartanMatrix_apply_of_ne hij]
  refine ⟨fun h ↦ ?_, fun ⟨h₁, h₂⟩ ↦ by simp [h₁, h₂]⟩
  by_contra hne
  rcases not_and_or.mp hne with hne | hne
  · have := headD_rotate_pos hne 1
    omega
  · have := headD_rotate_pos hne 0
    rw [List.rotate_zero] at this
    omega

variable (G) in
/-- The Cartan matrix of any labeled graph is a generalized Cartan matrix. -/
theorem isGeneralizedCartan_cartanMatrix : G.cartanMatrix.IsGeneralizedCartan where
  diag := cartanMatrix_apply_self
  offDiag_nonpos i j hij := by rw [cartanMatrix_apply_of_ne hij]; omega
  zero_comm i j := by
    rcases eq_or_ne i j with rfl | hij
    · rfl
    · rw [cartanMatrix_apply_eq_zero_iff hij, cartanMatrix_apply_eq_zero_iff hij.symm, and_comm]

variable (G) in
/-- The diagram of the Cartan matrix is the graph obtained by forgetting labels, directions and
loops. -/
theorem diagramGraph_cartanMatrix :
    diagramGraph G.cartanMatrix = @Quiver.underlyingGraph V G.toQuiver := by
  ext i j
  let _ := G.toQuiver
  rw [diagramGraph_adj, Quiver.underlyingGraph_adj]
  refine and_congr_right fun hij ↦ ?_
  rw [← not_iff_not]
  simp [not_or, G.cartanMatrix_apply_eq_zero_iff hij, G.cartanMatrix_apply_eq_zero_iff hij.symm]
  tauto

/-- If the Cartan matrix is of finite type, then no edge carries nontrivial labels in both
directions. -/
theorem label_eq_or_label_eq_of_isFiniteType (hA : IsFiniteType G.cartanMatrix) {i j : V}
    (hij : i ≠ j) : G.label i j = [0, 0] ∨ G.label j i = [0, 0] := by
  by_contra! h
  have h₁ := headD_rotate_pos h.1 0
  have h₂ := headD_rotate_pos h.1 1
  have h₃ := headD_rotate_pos h.2 0
  have h₄ := headD_rotate_pos h.2 1
  rw [List.rotate_zero] at h₁ h₃
  have hi : G.cartanMatrix i j ≤ -2 := by rw [cartanMatrix_apply_of_ne hij]; omega
  have hj : G.cartanMatrix j i ≤ -2 := by rw [cartanMatrix_apply_of_ne hij.symm]; omega
  have hmem := hA.apply_mul_apply_mem_of_ne hij
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
  have : 4 ≤ G.cartanMatrix i j * G.cartanMatrix j i := by nlinarith
  omega

/-- **A loopless labeled graph with Cartan matrix of finite type is acyclic.** -/
theorem isAcyclic_toQuiver_of_isFiniteType (hloop : ∀ i, G.label i i = [0, 0])
    (hA : IsFiniteType G.cartanMatrix) : @Quiver.IsAcyclic V G.toQuiver := by
  let _ := G.toQuiver
  refine Quiver.isAcyclic_of_isAcyclic_underlyingGraph (fun i j f ↦ ?_) ?_
  · rw [isEmpty_hom_iff]
    have hf : G.label i j ≠ [0, 0] := fun h ↦ ((G.isEmpty_hom_iff i j).mpr h).elim f
    rcases eq_or_ne i j with rfl | hij
    · exact hloop i
    · exact (label_eq_or_label_eq_of_isFiniteType hA hij).resolve_left hf
  · rw [← G.diagramGraph_cartanMatrix]
    exact hA.isAcyclic_diagramGraph

/-- **At a sink the labeled reflection is the simple reflection of the Cartan matrix.** -/
theorem reflection_eq_sub_single_mulVec [Fintype V] {i : V}
    (hi : @Quiver.IsSink V G.toQuiver i) (x : V → ℤ) :
    G.reflection i x = x - Pi.single i ((G.cartanMatrix *ᵥ x) i) := by
  rw [isSink_iff] at hi
  funext j
  by_cases hj : j = i
  · subst j
    have hsum : ∑ k ∈ Finset.univ.erase i, G.cartanMatrix i k * x k =
        -∑ k ∈ Finset.univ.erase i, ((G.label k i).headD 0 : ℤ) * x k := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [cartanMatrix_apply_of_label_eq (Finset.ne_of_mem_erase hk).symm (hi k), neg_mul]
    rw [reflection_apply_self, Pi.sub_apply, Pi.single_eq_same, mulVec_apply_eq_sum,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ i), cartanMatrix_apply_self, hsum]
    ring
  · simp [hj]

end TauCeti.DimensionSequence.LabeledGraph
