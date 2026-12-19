/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.List.Chain
public import Mathlib.Topology.MetricSpace.Defs
import Mathlib.Data.Set.Card
import Mathlib.Topology.MetricSpace.Pseudo.Defs

/-!
# Subdividing pairs of points at points between them

A point `z` of a metric space lies *between* `x` and `y`, in the sense of Menger, when
`dist x z + dist z y = dist x y`.

Let `E` be a relation on a finite metric space such that every pair of distinct points either
satisfies `E` or has a point between them distinct from both. Splitting a pair at such a point
strictly shrinks the set of points between the two ends, so repeated splitting terminates. Hence
every pair of points is joined by a chain of `E`-pairs along which the distances add up to the
distance of the pair. In induction form: a relation that holds on the diagonal and on `E`, and
that passes from `(x, z)` and `(z, y)` to `(x, y)` for every point `z` between `x` and `y`, holds
for all pairs.

This is the combinatorial input of path coupling for Markov chains: a bound on the distance between
the transitions from the pairs of `E`, linear in the distance of the pair, extends to all pairs by
the triangle inequality. The typical `E` is the set of edges of a connected graph with the path
metric, where a pair that is not an edge has an interior vertex on a shortest path between them.

## Main statements

* `TauCeti.induction_on_dist_add_dist_eq`: the induction principle above.
* `TauCeti.exists_isChain_sum_zipWith_dist_eq`: every pair `x`, `y` is joined by a chain of
  `E`-pairs whose distances add up to `dist x y`.

## References

* D. A. Levin and Y. Peres, with contributions by E. L. Wilmer, *Markov Chains and Mixing Times*,
  second edition, American Mathematical Society, 2017, Section 14.2.
* R. Bubley and M. Dyer, *Path coupling: a technique for proving rapid mixing in Markov chains*,
  Proceedings of the 38th Annual Symposium on Foundations of Computer Science, 1997, 223–231.
-/

public section

namespace TauCeti

variable {S : Type*} [MetricSpace S]

/-- **Induction along points between.** In a finite metric space, let `E` be a relation such that
every pair of distinct points satisfies `E` or has a point between them distinct from both. Then a
relation `motive` holds for all pairs if it holds on the diagonal and on `E`, and passes from
`(x, z)` and `(z, y)` to `(x, y)` for every point `z ≠ x, y` with
`dist x z + dist z y = dist x y`. -/
theorem induction_on_dist_add_dist_eq [Finite S] {E motive : S → S → Prop} (x y : S)
    (hE : ∀ x y, x ≠ y → E x y ∨ ∃ z, z ≠ x ∧ z ≠ y ∧ dist x z + dist z y = dist x y)
    (refl : ∀ x, motive x x) (base : ∀ x y, E x y → motive x y)
    (trans : ∀ x y z, z ≠ x → z ≠ y → dist x z + dist z y = dist x y → motive x z →
      motive z y → motive x y) :
    motive x y := by
  -- Induct on the number of points between `x` and `y`, which drops when the pair is split.
  induction hn : {w | dist x w + dist w y = dist x y}.ncard using Nat.strong_induction_on
    generalizing x y with
  | _ n ih =>
  rcases eq_or_ne x y with rfl | hxy
  · exact refl x
  rcases hE x y hxy with h | ⟨z, hzx, hzy, hz⟩
  · exact base x y h
  refine trans x y z hzx hzy hz (ih _ ?_ x z rfl) (ih _ ?_ z y rfl) <;> rw [← hn] <;>
    refine Set.ncard_lt_ncard (Set.ssubset_iff_subset_ne.2 ⟨fun w hw ↦ ?_, fun h ↦ ?_⟩)
  · rw [Set.mem_ofPred_eq] at hw ⊢
    linarith [dist_triangle w z y, dist_triangle x w y]
  · -- `y` is between `x` and `y`, but not between `x` and `z`.
    have hy : y ∈ {w | dist x w + dist w y = dist x y} := by simp
    rw [← h, Set.mem_ofPred_eq] at hy
    exact hzy (dist_eq_zero.1 (by linarith [dist_comm y z, dist_nonneg (x := z) (y := y)]))
  · rw [Set.mem_ofPred_eq] at hw ⊢
    linarith [dist_triangle x z w, dist_triangle x w y]
  · -- `x` is between `x` and `y`, but not between `z` and `y`.
    have hx : x ∈ {w | dist x w + dist w y = dist x y} := by simp
    rw [← h, Set.mem_ofPred_eq] at hx
    exact hzx (dist_eq_zero.1 (by linarith [dist_comm z x, dist_nonneg (x := z) (y := x)]))

/-- Joining two chains of `E`-pairs at a common point adds their sums of consecutive distances. -/
private theorem isChain_append_and_sum_zipWith_dist {E : S → S → Prop} {z : S} {l₂ : List S}
    (h₂ : (z :: l₂).IsChain E) :
    ∀ {x : S} {l₁ : List S}, (x :: l₁).IsChain E → (x :: l₁).getLast (List.cons_ne_nil x l₁) = z →
      (x :: (l₁ ++ l₂)).IsChain E ∧
        (x :: (l₁ ++ l₂)).getLast (List.cons_ne_nil _ _) =
          (z :: l₂).getLast (List.cons_ne_nil z l₂) ∧
        ((x :: (l₁ ++ l₂)).zipWith dist (l₁ ++ l₂)).sum =
          ((x :: l₁).zipWith dist l₁).sum + ((z :: l₂).zipWith dist l₂).sum
  | x, [], _, hz => by
    rw [List.getLast_singleton] at hz
    subst hz
    simpa using h₂
  | x, a :: l₁, h₁, hz => by
    rw [List.isChain_cons_cons] at h₁
    rw [List.getLast_cons_cons] at hz
    obtain ⟨hc, hl, hs⟩ := isChain_append_and_sum_zipWith_dist h₂ h₁.2 hz
    refine ⟨List.isChain_cons_cons.2 ⟨h₁.1, hc⟩, ?_, ?_⟩
    · rw [List.cons_append, List.getLast_cons_cons, hl]
    · simp only [List.cons_append, List.zipWith_cons_cons, List.sum_cons] at hs ⊢
      rw [hs, add_assoc]

/-- **Chains along points between.** In a finite metric space, let `E` be a relation such that
every pair of distinct points satisfies `E` or has a point between them distinct from both. Then
every pair `x`, `y` is joined by a chain `x = z₀, z₁, …, zₙ = y` of `E`-pairs whose distances add up
to `dist x y`; for `x = y` the chain is `[x]`. -/
theorem exists_isChain_sum_zipWith_dist_eq [Finite S] {E : S → S → Prop}
    (hE : ∀ x y, x ≠ y → E x y ∨ ∃ z, z ≠ x ∧ z ≠ y ∧ dist x z + dist z y = dist x y)
    (x y : S) :
    ∃ l : List S, (x :: l).IsChain E ∧ (x :: l).getLast (List.cons_ne_nil x l) = y ∧
      ((x :: l).zipWith dist l).sum = dist x y := by
  refine induction_on_dist_add_dist_eq (motive := fun x y ↦ ∃ l : List S, (x :: l).IsChain E ∧
      (x :: l).getLast (List.cons_ne_nil x l) = y ∧ ((x :: l).zipWith dist l).sum = dist x y)
    x y hE (fun x ↦ ⟨[], by simp⟩) (fun x y h ↦ ⟨[y], by simpa using h⟩) (fun x y z _ _ hz ↦ ?_)
  rintro ⟨l₁, h₁, hl₁, hs₁⟩ ⟨l₂, h₂, hl₂, hs₂⟩
  obtain ⟨hc, hl, hs⟩ := isChain_append_and_sum_zipWith_dist h₂ h₁ hl₁
  exact ⟨l₁ ++ l₂, hc, hl.trans hl₂, by rw [hs, hs₁, hs₂, hz]⟩

end TauCeti
