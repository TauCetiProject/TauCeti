/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Defs
public import Mathlib.RingTheory.Ideal.Lattice

/-!
# Constants modulo an ideal

Let `A` be an algebra over a field `k` and `I` a proper left ideal of `A`. The images in `A` of
distinct elements of `k` differ by a unit, so they are not congruent modulo `I`. For a prime ideal
of a commutative algebra, that is, a point of its spectrum, this says that a function on the
spectrum has at most one value in `k` at the point.

## Main results

* `Ideal.subsingleton_setOf_sub_algebraMap_mem`: an element of `A` is congruent to at most one
  constant `ε : k` modulo `I`.
-/

public section

namespace Ideal

/-- Modulo a proper left ideal of an algebra over a field `k`, an element `t` is congruent to at
most one constant `ε : k`. For a prime ideal of a commutative algebra: a function has at most one
value in `k` at a point. -/
theorem subsingleton_setOf_sub_algebraMap_mem {k A : Type*} [Field k] [Ring A] [Algebra k A]
    {p : Ideal A} (hp : p ≠ ⊤) (t : A) : {ε : k | t - algebraMap k A ε ∈ p}.Subsingleton := by
  refine fun ε hε ε' hε' ↦ by_contra fun hne ↦ hp ?_
  -- the difference of two such constants is a unit of `A` in `p`
  refine p.eq_top_of_isUnit_mem ?_ ((sub_ne_zero.mpr hne).isUnit.map (algebraMap k A))
  rw [map_sub, ← sub_sub_sub_cancel_left _ _ t]
  exact p.sub_mem (Set.mem_ofPred.mp hε') (Set.mem_ofPred.mp hε)

end Ideal
