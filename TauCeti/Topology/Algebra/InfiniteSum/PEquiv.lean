/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.PEquiv
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Sums over the matched pairs of a partial equivalence

For a partial equivalence `f : α ≃. β` and a family `g a b` in `ℝ≥0∞`, the sum of `g a b` over
the pairs `(a, b)` with `f a = some b` can be read from either side: summing over `a` the value
at its image, or over `b` the value at its preimage.

## Main results

* `PEquiv.tsum_elim_zero_comm`: `∑' a, (f a).elim 0 (g a) = ∑' b, (f.symm b).elim 0 (g · b)`.
-/

public section

open scoped ENNReal

namespace PEquiv

variable {α β : Type*}

/-- The sum of `g a b` over the matched pairs `(a, b)` of a partial equivalence `f`, read from
either side. -/
theorem tsum_elim_zero_comm (f : α ≃. β) (g : α → β → ℝ≥0∞) :
    ∑' a, (f a).elim 0 (g a) = ∑' b, (f.symm b).elim 0 fun a ↦ g a b := by
  classical
  have h1 (a : α) : (f a).elim 0 (g a) = ∑' b, if f a = some b then g a b else 0 := by
    rcases f a with _ | b <;> simp
  have h2 (b : β) :
      (f.symm b).elim 0 (fun a ↦ g a b) = ∑' a, if f a = some b then g a b else 0 := by
    rcases hb : f.symm b with _ | a
    · refine (tsum_eq_zero_iff.2 fun a ↦ ite_eq_right_iff.2 fun h ↦ ?_).symm
      simp [(eq_some_iff f).2 h] at hb
    · have ha : f a = some b := (eq_some_iff f).1 hb
      rw [Option.elim_some, tsum_eq_single a fun a' ha' ↦ ite_eq_right_iff.2 fun h ↦ ?_]
      · simp [ha]
      · exact absurd (f.inj h ha) ha'
  simp only [h1, h2]
  exact tsum_comm

end PEquiv
