/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Derivation.Basic

/-!
# Opposite shifts of a derivation

If a derivation `D` has a coordinate with `D x = 1`, the fixed points of `c D` meet
the image of `1 + c D` nontrivially as soon as there is a nonzero fixed point. This
holds for commutative semirings, including rings of characteristic two.
-/

public section

namespace Derivation

variable {R B : Type*} [CommSemiring R] [CommSemiring B] [Algebra R B]

/-- If `D x = 1` and `c D` has a nonzero fixed point, then a nonzero fixed point
of `c D` lies in the image of `1 + c D`. -/
theorem exists_ne_zero_mem_range_add_smul (D : Derivation R B B)
    {x : B} (hx : D x = 1) {c : R} {q : B} (hq : q = c • D q) (hne : q ≠ 0) :
    ∃ p : B, p ≠ 0 ∧ p = c • D p ∧ p ∈ Set.range (fun u ↦ u + c • D u) := by
  -- The opposite shift sends `q` to `2q`. When this vanishes it sends `x * D q` to `q`.
  by_cases h : q + q = 0
  · refine ⟨q, hne, hq, x * D q, ?_⟩
    have hd := congrArg D hq
    rw [map_smul] at hd
    have hz := congrArg D h
    rw [map_add, map_zero] at hz
    calc
      x * D q + c • D (x * D q) =
          x * D q + (x * (c • D (D q)) + c • D q) := by
        rw [leibniz, hx, smul_eq_mul, smul_eq_mul, mul_one, smul_add, ← mul_smul_comm]
      _ = x * (D q + D q) + q := by rw [← hd, ← hq, ← add_assoc, mul_add]
      _ = q := by rw [hz, mul_zero, zero_add]
  · refine ⟨q + q, h, ?_, q, ?_⟩
    · rw [map_add, smul_add, ← hq]
    · dsimp only
      rw [← hq]

end Derivation
