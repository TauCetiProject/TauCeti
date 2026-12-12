/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Idempotents
public import Mathlib.RingTheory.Ideal.Maximal

/-!
# Idempotent divisibility-comparability in commutative rings

In a commutative ring `O` where any two elements `a, b` become comparable for divisibility after
partitioning by an idempotent (`∃ e, IsIdempotentElem e ∧ a ∣ e * b ∧ b ∣ (1 - e) * a`), every
element outside a maximal ideal `m` divides an idempotent outside `m`
(`TauCeti.exists_dvd_idempotent_of_notMem`).

## Provenance

Adapted from `grh-lean` (https://github.com/lsernau/grh-lean at commit
`72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC), file
`src/Lib/General/Geometry/PointsOfProperSchemes.lean`.
-/

public section

open Ideal

namespace TauCeti

/-- In a commutative ring `O` where any two elements `a, b` admit an idempotent `e` with
`a ∣ e * b` and `b ∣ (1 - e) * a`, every element `g` outside a maximal ideal `m` divides an
idempotent `e ∉ m`. -/
theorem exists_dvd_idempotent_of_notMem {O : Type*} [CommRing O]
    (hcomp : ∀ a b : O, ∃ e : O, IsIdempotentElem e ∧ a ∣ e * b ∧ b ∣ (1 - e) * a)
    {m : Ideal O} (hm : m.IsMaximal) {g : O} (hg : g ∉ m) :
    ∃ e : O, e ∉ m ∧ IsIdempotentElem e ∧ g ∣ e := by
  obtain ⟨r, a, ha, hxa⟩ := hm.exists_inv hg
  obtain ⟨e, he, hge, hae⟩ := hcomp g a
  refine ⟨e, fun hem ↦ ?_, he, ?_⟩
  · have h1e : 1 - e ∈ m :=
      (hm.isPrime.mem_or_mem (m.mem_of_dvd hae ha)).resolve_right hg
    have h1 : (1 : O) ∈ m := by simpa using m.add_mem hem h1e
    exact hm.ne_top (eq_top_of_isUnit_mem m h1 isUnit_one)
  · have heq : e = g * (r * e) + e * a := by
      calc e = e * 1 := (mul_one e).symm
        _ = e * (r * g + a) := by rw [hxa]
        _ = g * (r * e) + e * a := by ring
    rw [heq]
    exact dvd_add (dvd_mul_right g _) hge

end TauCeti
