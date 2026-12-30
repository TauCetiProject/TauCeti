/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Real families with a finite sum of positive parts

For a real family `g : α → ℝ`, the sum `∑' x, ENNReal.ofReal (g x)` in `ℝ≥0∞` is the sum of the
positive parts of the entries. When it is finite, `g` is bounded above by it, and only finitely
many entries of `g` exceed any given positive threshold. The entries may be negative, and the
family need not be summable in `ℝ`.

## Main results

* `ENNReal.bddAbove_range_of_tsum_ofReal_ne_top`: the family is bounded above.
* `ENNReal.finite_setOf_lt_of_tsum_ofReal_ne_top`: its strict superlevel sets at positive
  thresholds are finite.
-/

public section

open scoped ENNReal

namespace ENNReal

variable {α : Type*} {g : α → ℝ}

/-- A real family whose positive parts have finite sum is bounded above. -/
theorem bddAbove_range_of_tsum_ofReal_ne_top (h : ∑' x, ENNReal.ofReal (g x) ≠ ∞) :
    BddAbove (Set.range g) :=
  ⟨(∑' x, ENNReal.ofReal (g x)).toReal, by
    rintro _ ⟨x, rfl⟩
    exact (ofReal_le_iff_le_toReal h).1 (le_tsum (fun y ↦ ENNReal.ofReal (g y)) x)⟩

/-- If the positive parts of a real family have finite sum, then only finitely many entries exceed
a positive threshold. -/
theorem finite_setOf_lt_of_tsum_ofReal_ne_top (h : ∑' x, ENNReal.ofReal (g x) ≠ ∞) {t : ℝ}
    (ht : 0 < t) : {x | t < g x}.Finite :=
  (finite_const_le_of_tsum_ne_top h (ofReal_pos.2 ht).ne').subset
    fun _ hx ↦ ofReal_le_ofReal (le_of_lt hx)

end ENNReal
