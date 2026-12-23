/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Ideal.Quotient.Defs

/-!
# Units of quotient rings

Two facts about a unit `a` of `R ⧸ I` whose value is the class of an element `α : R`, for a ring
`R` and two-sided ideals.

## Main results

* `Ideal.Quotient.units_eq_one_iff_sub_one_mem`: such a unit is trivial exactly when
  `α - 1 ∈ I`.
* `Ideal.Quotient.units_map_factor_eq_mk`: reducing such a unit along `R ⧸ J → R ⧸ I` for
  `J ≤ I` gives the class of `α`.
-/

@[expose] public section

namespace Ideal.Quotient

variable {R : Type*} [Ring R]

/-- A unit of `R ⧸ I` whose value is the class of `α` is trivial exactly when `α - 1 ∈ I`. -/
theorem units_eq_one_iff_sub_one_mem {I : Ideal R} [I.IsTwoSided] {a : (R ⧸ I)ˣ} {α : R}
    (ha : (a : R ⧸ I) = mk I α) : a = 1 ↔ α - 1 ∈ I := by
  simp [Units.ext_iff, ha, mk_eq_one_iff_sub_mem]

/-- Reducing a unit of `R ⧸ J` whose value is the class of `α` along `R ⧸ J → R ⧸ I`, for
`J ≤ I`, gives the class of `α` in `R ⧸ I`. -/
theorem units_map_factor_eq_mk {I J : Ideal R} [I.IsTwoSided] [J.IsTwoSided] (hle : J ≤ I)
    {a : (R ⧸ J)ˣ} {α : R} (ha : (a : R ⧸ J) = mk J α) :
    ((Units.map (factor hle).toMonoidHom a : (R ⧸ I)ˣ) : R ⧸ I) = mk I α := by
  rw [Units.coe_map, ha]
  exact factor_mk _ α

end Ideal.Quotient
