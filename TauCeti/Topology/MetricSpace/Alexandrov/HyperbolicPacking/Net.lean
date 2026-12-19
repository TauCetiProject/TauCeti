/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Topology.MetricSpace.Alexandrov.HyperbolicPacking.Basic
public import TauCeti.Topology.MetricSpace.Alexandrov.HyperbolicComparison.Collinear
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Order.Preorder.Finite

/-!
# Finite comparison-angle covers

A uniform finite packing bound gives a maximal finite family of separated
comparison directions. Every further point either belongs to that family or
makes a comparison angle at most the threshold with one of its members.
-/

open Set

public noncomputable section

namespace TauCeti

variable {X : Type*} [MetricSpace X] {α : ℝ} {N : ℕ}

/-- A separated finite subset has cardinality bounded by the uniform angular packing bound. -/
theorem HyperbolicAnglePackingBound.card_le
    (h : HyperbolicAnglePackingBound X α N) (p : X) (s : Finset X)
    (hp : p ∉ s)
    (hs : ∀ x ∈ s, ∀ y ∈ s, x ≠ y →
      α < hyperbolicComparisonAngle (dist p x) (dist p y) (dist x y)) : s.card ≤ N := by
  classical
  let e := (Fintype.equivFin s).symm
  have hcard := h.card_fin_le (p := p) (q := fun i => (e i : X))
    (fun i heq => hp (heq ▸ (e i).property)) (fun i j hij =>
      hs _ (e i).property _ (e j).property (fun heq =>
        hij (e.injective (Subtype.ext heq))))
  simpa only [Fintype.card_coe] using hcard

/-- A maximal separated family covers every point away from the center,
with the family itself retained explicitly in the covering alternative. -/
theorem HyperbolicAnglePackingBound.exists_finite_cover
    (h : HyperbolicAnglePackingBound X α N) (p : X) :
    ∃ s : Finset X, s.card ≤ N ∧ p ∉ s ∧
      (∀ x ∈ s, ∀ y ∈ s, x ≠ y →
        α < hyperbolicComparisonAngle (dist p x) (dist p y) (dist x y)) ∧
      ∀ y : X, y ≠ p → y ∈ s ∨
        ∃ q ∈ s, hyperbolicComparisonAngle (dist p y) (dist p q) (dist y q) ≤ α := by
  classical
  let S : Set (Finset X) := {s | p ∉ s ∧ ∀ x ∈ s, ∀ y ∈ s, x ≠ y →
    α < hyperbolicComparisonAngle (dist p x) (dist p y) (dist x y)}
  have hfinite : (Finset.card '' S).Finite := by
    apply (Finset.range (N + 1)).finite_toSet.subset
    rintro _ ⟨s, hs, rfl⟩
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (h.card_le p s hs.1 hs.2))
  have hempty : (∅ : Finset X) ∈ S := by simp [S]
  obtain ⟨s, hs, hmax⟩ := hfinite.exists_maximalFor' Finset.card S ⟨∅, hempty⟩
  refine ⟨s, h.card_le p s hs.1 hs.2, hs.1, hs.2, ?_⟩
  intro y hyp
  by_cases hys : y ∈ s
  · exact Or.inl hys
  right
  by_contra hnone
  have hsep (q : X) (hq : q ∈ s) :
      α < hyperbolicComparisonAngle (dist p y) (dist p q) (dist y q) := by
    exact lt_of_not_ge (fun hle => hnone ⟨q, hq, hle⟩)
  have hinsert : insert y s ∈ S := by
    refine ⟨?_, ?_⟩
    · simpa only [Finset.mem_insert, not_or] using And.intro hyp.symm hs.1
    · intro a ha b hb hab
      rcases Finset.mem_insert.mp ha with rfl | ha'
      · rcases Finset.mem_insert.mp hb with rfl | hb'
        · exact (hab rfl).elim
        · exact hsep b hb'
      · rcases Finset.mem_insert.mp hb with rfl | hb'
        · simpa only [hyperbolicComparisonAngle_comm, dist_comm] using hsep a ha'
        · exact hs.2 a ha' b hb' hab
  have hle := hmax hinsert (Finset.card_le_card (Finset.subset_insert y s))
  rw [Finset.card_insert_of_notMem hys] at hle
  omega

/-- At a nonnegative threshold, the maximal family is an actual angular
cover, including its own points. -/
theorem HyperbolicAnglePackingBound.exists_angle_net
    (h : HyperbolicAnglePackingBound X α N) (hα : 0 ≤ α) (p : X) :
    ∃ s : Finset X, s.card ≤ N ∧ p ∉ s ∧
      ∀ y : X, y ≠ p →
        ∃ q ∈ s, hyperbolicComparisonAngle (dist p y) (dist p q) (dist y q) ≤ α := by
  obtain ⟨s, hcard, hp, _, hcover⟩ := h.exists_finite_cover p
  refine ⟨s, hcard, hp, ?_⟩
  intro y hyp
  rcases hcover y hyp with hy | hy
  · refine ⟨y, hy, ?_⟩
    simpa only [dist_self, hyperbolicComparisonAngle_self_zero (dist_pos.mpr hyp.symm)] using hα
  · exact hy

end TauCeti
