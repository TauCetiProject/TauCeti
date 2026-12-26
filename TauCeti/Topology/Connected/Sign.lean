/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Ring.Defs
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Topology.Connected.Clopen
import Mathlib.Algebra.Order.Ring.Unbundled.Basic

/-!
# Connected components detected by a sign

If two points of a space lie in the same connected component exactly when a function to a linearly
ordered ring takes values of the same strict sign at them, and the function takes both signs, then
the space has exactly two connected components
(`TauCeti.natCard_connectedComponents_eq_two_of_mem_connectedComponent_iff_mul_pos`). This is how
the two components of `GL(n, ℝ)`, separated by the sign of the determinant, are counted.
-/

public section

namespace TauCeti

variable {X : Type*} [TopologicalSpace X]

/-- **A sign criterion for components gives exactly two components.** If two points of `X` lie
in the same connected component exactly when a function `f` to a linearly ordered ring takes values
of the same strict sign at them, and `f` takes both a positive and a negative value, then `X` has
exactly two connected components. -/
theorem natCard_connectedComponents_eq_two_of_mem_connectedComponent_iff_mul_pos {R : Type*}
    [Ring R] [LinearOrder R] [IsStrictOrderedRing R] {f : X → R}
    (hf : ∀ x y, y ∈ connectedComponent x ↔ 0 < f x * f y) {a b : X} (ha : 0 < f a)
    (hb : f b < 0) :
    Nat.card (ConnectedComponents X) = 2 := by
  refine Nat.card_eq_two_iff.2 ⟨a, b, ?_, Set.eq_univ_of_forall fun c ↦ ?_⟩
  · rw [Ne, ConnectedComponents.coe_eq_coe', hf]
    exact (mul_neg_of_neg_of_pos hb ha).not_gt
  obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
  rw [Set.mem_insert_iff, Set.mem_singleton_iff, ConnectedComponents.coe_eq_coe',
    ConnectedComponents.coe_eq_coe', hf, hf]
  -- `x` lies in its own component, so `f x * f x > 0` and `f x` has a strict sign.
  rcases (mul_self_pos.1 ((hf x x).1 mem_connectedComponent)).lt_or_gt with h | h
  · exact Or.inr (mul_pos_of_neg_of_neg hb h)
  · exact Or.inl (mul_pos ha h)

end TauCeti
