/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.GDelta.Basic
public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Topology.Bases
public import Mathlib.Topology.Separation.GDelta
public import Mathlib.Topology.GDelta.MetrizableSpace
public import Mathlib.Order.Disjointed
public import Mathlib.Data.Nat.Pairing
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-!
# Disjoint Fσ partitions with points close together

In a separable pseudometric space a set `F` whose complement is `Gδ` splits into countably many
pairwise disjoint pieces, each again with `Gδ` complement, each with closure inside `F`, with union
`F`, and with any two points of a piece at distance less than a prescribed `ε`. Writing `F` as a
countable union of closed sets, disjointifying it, and intersecting with a disjointified cover by
balls of radius `ε / 3` produces the pieces.

## Main results

* `TauCeti.exists_pairwise_disjoint_partition_dist_lt_of_isGδ_compl`: the splitting step
  described above.

## References

* A. Tserunyan, *Introduction to Descriptive Set Theory*, Theorem 5.7, p. 19. This is the
  splitting step used in the proof of that theorem; the argument here follows it, writing the
  set as a countable union of closed sets, disjointifying it, and intersecting with a
  disjointified cover by balls of radius `ε / 3`.
-/

public section

open Set Function Filter Topology TopologicalSpace

namespace TauCeti

section Metric

variable {X : Type*} [PseudoMetricSpace X] [SeparableSpace X]

/-- A separable nonempty pseudometric space has a countable cover by small open balls. -/
private theorem exists_ball_cover [Nonempty X] {ε : ℝ} (hε : 0 < ε) :
    ∃ u : ℕ → X, ⋃ i, Metric.ball (u i) (ε / 3) = univ := by
  obtain ⟨u, hu⟩ := exists_dense_seq X
  refine ⟨u, iUnion_eq_univ_iff.2 fun x ↦ ?_⟩
  obtain ⟨i, hi⟩ := hu.exists_dist_lt x (by positivity : 0 < ε / 3)
  exact ⟨i, hi⟩

/-- The construction behind `exists_pairwise_disjoint_partition_dist_lt_of_isGδ_compl` when
`X` has a point: disjointify a countable closed cover of the set and intersect it with a
disjointified cover by balls of radius `ε / 3`. -/
private theorem exists_pairwise_disjoint_partition_dist_lt_of_isGδ_compl_of_nonempty
    [Nonempty X] {F : Set X} (hF : IsGδ Fᶜ) {ε : ℝ} (hε : 0 < ε) :
    ∃ V : ℕ → Set X, (∀ i, IsGδ (V i)ᶜ) ∧ (∀ i, closure (V i) ⊆ F) ∧
      Pairwise (fun i j ↦ Disjoint (V i) (V j)) ∧ (⋃ i, V i) = F ∧
      ∀ i x y, x ∈ V i → y ∈ V i → dist x y < ε := by
  classical
  obtain ⟨K, hK, hKF⟩ := exists_isClosed_iUnion_eq_of_isGδ_compl hF
  obtain ⟨u, hu⟩ := exists_ball_cover (X := X) hε
  let B : ℕ → Set X := fun i ↦ Metric.ball (u i) (ε / 3)
  let V : ℕ → Set X := fun i ↦ disjointed K (Nat.unpair i).1 ∩
    disjointed B (Nat.unpair i).2
  have hVK i : IsGδ (disjointed K i)ᶜ := isGδ_compl_disjointed
    (fun j ↦ (hK j).isGδ) (fun j ↦ (hK j).isOpen_compl.isGδ) i
  have hVB i : IsGδ (disjointed B i)ᶜ := isGδ_compl_disjointed
    (fun j ↦ Metric.isOpen_ball.isGδ)
    (fun j ↦ Metric.isOpen_ball.isClosed_compl.isGδ) i
  have hKsub i : K i ⊆ F := by
    rw [← hKF]
    exact subset_iUnion K i
  refine ⟨V, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    simpa only [V, compl_inter] using (hVK (Nat.unpair i).1).union
      (hVB (Nat.unpair i).2)
  · intro i
    exact (closure_minimal (inter_subset_left.trans
      (disjointed_subset K (Nat.unpair i).1)) (hK _)).trans (hKsub _)
  · intro i j hij
    by_cases h₁ : (Nat.unpair i).1 = (Nat.unpair j).1
    · have h₂ : (Nat.unpair i).2 ≠ (Nat.unpair j).2 := by
        intro h₂
        apply hij
        simpa using congrArg (fun p : ℕ × ℕ ↦ Nat.pair p.1 p.2) (Prod.ext h₁ h₂)
      exact (disjoint_disjointed B h₂).mono inter_subset_right inter_subset_right
    · exact (disjoint_disjointed K h₁).mono inter_subset_left inter_subset_left
  · ext x
    refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
    · obtain ⟨i, hi⟩ := mem_iUnion.1 hx
      exact hKsub _ (disjointed_subset K _ hi.1)
    · have hxK : x ∈ ⋃ k, disjointed K k := by rwa [iUnion_disjointed, hKF]
      have hxB : x ∈ ⋃ m, disjointed B m := by rw [iUnion_disjointed, hu]; trivial
      obtain ⟨k, hk⟩ := mem_iUnion.1 hxK
      obtain ⟨m, hm⟩ := mem_iUnion.1 hxB
      exact mem_iUnion.2 ⟨Nat.pair k m, by simpa [V] using And.intro hk hm⟩
  · intro i x y hx hy
    have hxB : dist x (u (Nat.unpair i).2) < ε / 3 :=
      Metric.mem_ball.1 (disjointed_subset B _ hx.2)
    have hyB : dist (u (Nat.unpair i).2) y < ε / 3 := by
      simpa only [dist_comm] using Metric.mem_ball.1 (disjointed_subset B _ hy.2)
    linarith [dist_triangle x (u (Nat.unpair i).2) y]

/-- A set whose complement is `Gδ` has a partition into countably many pairwise disjoint pieces,
each again with `Gδ` complement, each with closure inside the set, and each with any two of its
points at distance less than `ε`. -/
theorem exists_pairwise_disjoint_partition_dist_lt_of_isGδ_compl {F : Set X}
    (hF : IsGδ Fᶜ) {ε : ℝ} (hε : 0 < ε) :
    ∃ V : ℕ → Set X, (∀ i, IsGδ (V i)ᶜ) ∧ (∀ i, closure (V i) ⊆ F) ∧
      Pairwise (fun i j ↦ Disjoint (V i) (V j)) ∧ (⋃ i, V i) = F ∧
      ∀ i x y, x ∈ V i → y ∈ V i → dist x y < ε := by
  cases isEmpty_or_nonempty X with
  | inl hX =>
    -- With no points at all the empty family already meets every requirement.
    have hF0 : F = ∅ := by ext x; exact isEmptyElim x
    refine ⟨fun _ ↦ ∅, fun i ↦ ?_, fun i ↦ ?_, fun i j _ ↦ ?_, ?_, fun i x ↦ isEmptyElim x⟩
    · simp
    · simp
    · simp
    · simp [hF0]
  | inr hX => exact exists_pairwise_disjoint_partition_dist_lt_of_isGδ_compl_of_nonempty hF hε

end Metric

end TauCeti
