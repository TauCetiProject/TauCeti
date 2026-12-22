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
(`TauCeti.exists_dvd_idempotent_of_notMem`). More generally, if the idempotents come from a ring
`S` along `f : S →+* T`, every element of `T` outside a maximal ideal `m` divides the image of an
idempotent of `S` outside `m` (`TauCeti.exists_dvd_map_idempotent_of_notMem`).

## Provenance

Adapted from `grh-lean` (https://github.com/lsernau/grh-lean at commit
`72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC), file
`src/Lib/General/Geometry/PointsOfProperSchemes.lean`.
-/

public section

open Ideal

namespace TauCeti

/-- Let `f : S →+* T` be a map of commutative rings such that any two elements `a, b` of `T`
have an idempotent `e` of `S` with `a ∣ f e * b` and `b ∣ (1 - f e) * a`. Then every element `g`
outside a maximal ideal `m` of `T` divides `f e ∉ m` for an idempotent `e` of `S`. -/
theorem exists_dvd_map_idempotent_of_notMem {S T : Type*} [CommRing S] [CommRing T]
    (f : S →+* T)
    (hcomp : ∀ a b : T, ∃ e : S, IsIdempotentElem e ∧ a ∣ f e * b ∧ b ∣ (1 - f e) * a)
    {m : Ideal T} (hm : m.IsMaximal) {g : T} (hg : g ∉ m) :
    ∃ e : S, f e ∉ m ∧ IsIdempotentElem e ∧ g ∣ f e := by
  obtain ⟨r, a, ha, hxa⟩ := hm.exists_inv hg
  obtain ⟨e, he, hge, hae⟩ := hcomp g a
  refine ⟨e, fun hem ↦ ?_, he, ?_⟩
  · have h1e : 1 - f e ∈ m :=
      (hm.isPrime.mem_or_mem (m.mem_of_dvd hae ha)).resolve_right hg
    have h1 : (1 : T) ∈ m := by simpa using m.add_mem hem h1e
    exact hm.ne_top (eq_top_of_isUnit_mem m h1 isUnit_one)
  · have heq : f e = g * (r * f e) + f e * a := by
      calc f e = f e * 1 := (mul_one _).symm
        _ = f e * (r * g + a) := by rw [hxa]
        _ = g * (r * f e) + f e * a := by ring
    rw [heq]
    exact dvd_add (dvd_mul_right g _) hge

/-- In a commutative ring `O` where any two elements `a, b` have an idempotent `e` with
`a ∣ e * b` and `b ∣ (1 - e) * a`, every element `g` outside a maximal ideal `m` divides an
idempotent `e ∉ m`. This is `TauCeti.exists_dvd_map_idempotent_of_notMem` for the identity. -/
theorem exists_dvd_idempotent_of_notMem {O : Type*} [CommRing O]
    (hcomp : ∀ a b : O, ∃ e : O, IsIdempotentElem e ∧ a ∣ e * b ∧ b ∣ (1 - e) * a)
    {m : Ideal O} (hm : m.IsMaximal) {g : O} (hg : g ∉ m) :
    ∃ e : O, e ∉ m ∧ IsIdempotentElem e ∧ g ∣ e :=
  exists_dvd_map_idempotent_of_notMem (RingHom.id O) hcomp hm hg

end TauCeti
