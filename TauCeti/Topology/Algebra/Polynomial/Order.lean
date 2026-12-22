/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Polynomial

/-!
# Sign of polynomial evaluation over an ordered topological semiring

Over a linearly ordered topological semiring, if `q.eval x * s.eval x` is nonnegative for every `x`
and `q` is positive on a dense set, then `s` is nonnegative everywhere.

## Main results

* `Polynomial.eval_nonneg_of_eval_mul_nonneg`: nonnegativity of a cofactor.
-/

public section

open Set

namespace Polynomial

/-- If `q.eval x * s.eval x` is nonnegative for every `x` and `q` is positive on a dense set, then
`s` is nonnegative everywhere. -/
theorem eval_nonneg_of_eval_mul_nonneg {R : Type*} [Semiring R] [LinearOrder R]
    [IsStrictOrderedRing R] [TopologicalSpace R] [OrderClosedTopology R] [IsTopologicalSemiring R]
    {q s : R[X]} (hqs : ∀ x, 0 ≤ q.eval x * s.eval x) (hq : Dense {x | 0 < q.eval x}) (x : R) :
    0 ≤ s.eval x := by
  have hS : IsClosed {x | 0 ≤ s.eval x} := isClosed_le continuous_const s.continuous
  have hsub : {x | 0 < q.eval x} ⊆ {x | 0 ≤ s.eval x} := fun y hy ↦
    mem_ofPred.2 ((mul_nonneg_iff_of_pos_left (mem_ofPred.1 hy)).1 (hqs y))
  have hx : x ∈ closure {x | 0 < q.eval x} := by
    rw [hq.closure_eq]
    exact mem_univ x
  exact mem_ofPred.1 (hS.closure_subset_iff.2 hsub hx)

end Polynomial
