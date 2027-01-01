/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Ideal.Maximal

/-!
# Division modulo a maximal ideal

Modulo a maximal (left) ideal `P`, every residue class is a multiple of the class of any element
outside `P` (`Ideal.IsMaximal.exists_sub_mul_mem`). This is the division step in the residue
field, derived from Mathlib's `Ideal.IsMaximal.exists_inv`.
-/

public section

namespace Ideal.IsMaximal

variable {R : Type*} [Ring R] {P : Ideal R}

/-- Modulo a maximal (left) ideal `P`, every residue class is a multiple of the class of any
`s ∉ P`. -/
theorem exists_sub_mul_mem (hP : P.IsMaximal) {s : R} (hs : s ∉ P) (t : R) :
    ∃ a, t - a * s ∈ P := by
  obtain ⟨c, m, hm, hcm⟩ := hP.exists_inv hs
  refine ⟨t * c, ?_⟩
  rw [show t - t * c * s = t * m by rw [eq_sub_of_add_eq' hcm, mul_sub, mul_one, mul_assoc]]
  exact P.mul_mem_left t hm

end Ideal.IsMaximal
