/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Algebraic.Cardinality

import Mathlib.SetTheory.Ordinal.Univ

/-!
# Algebraic extensions of small rings are small

A domain `L` that is torsion-free and algebraic over a domain `R` has cardinality at most
`max #R ℵ₀` (`Algebra.IsAlgebraic.lift_cardinalMk_le_max`). Consequently, if `R` is `w`-small then
so is `L`. This lets one replace an algebraic extension, such as an algebraic closure living in an
arbitrary universe, by an isomorphic copy `Shrink.{w} L` in the universe of the base ring.
-/

public section

open Cardinal

namespace Algebra.IsAlgebraic

universe u v w

variable (R : Type u) (L : Type v) [CommRing R] [IsDomain R] [CommRing L] [IsDomain L]
  [Algebra R L] [Module.IsTorsionFree R L] [Algebra.IsAlgebraic R L]

/-- An algebraic extension of a `w`-small domain is `w`-small. -/
theorem small [Small.{w} R] : Small.{w} L := by
  obtain ⟨c, hc⟩ := small_iff_exists_lift_mk_le_lift.{u, w}.mp ‹Small.{w} R›
  refine small_of_lift_mk_le_lift (c := max c ℵ₀) (lift_le.{u}.mp ?_)
  calc lift.{u} (lift.{w} #L) = lift.{w} (lift.{u} #L) := by simp only [lift_lift]
    _ ≤ lift.{w} (max (lift.{v} #R) ℵ₀) := lift_le.mpr (lift_cardinalMk_le_max R L)
    _ = max (lift.{v} (lift.{w} #R)) ℵ₀ := by simp only [lift_max, lift_aleph0, lift_lift]
    _ ≤ max (lift.{v} (lift.{u} c)) ℵ₀ := max_le_max (lift_le.mpr hc) le_rfl
    _ = lift.{u} (lift.{v} (max c ℵ₀)) := by simp only [lift_max, lift_aleph0, lift_lift]

end Algebra.IsAlgebraic
