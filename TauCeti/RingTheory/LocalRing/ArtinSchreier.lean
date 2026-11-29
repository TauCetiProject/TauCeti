/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import TauCeti.FieldTheory.ArtinSchreier.Basic

/-!
# Artin–Schreier roots in a local ring

The roots in the residue field lift to the prime field. The difference between a root and
such a lift lies in the maximal ideal and is annihilated by a unit.
-/

public section

namespace IsLocalRing

variable {p : ℕ} [Fact p.Prime]
variable {R : Type*} [CommRing R] [IsLocalRing R]

/-- In a local ring the roots of `X ^ p - X` are the images of the prime-field elements. -/
theorem exists_zmod_eq_of_pow_eq_self (f : ZMod p →+* R) (r : R) (hr : r ^ p = r) :
    ∃ c : ZMod p, f c = r := by
  let g := IsLocalRing.residue R
  obtain ⟨c, hc⟩ := TauCeti.ArtinSchreier.exists_zmod_eq_of_pow_eq_self (g.comp f) (g r)
    (by rw [← map_pow, hr])
  let d := r - f c
  have hc' : g (f c) = g r := hc
  have hg : g d = 0 := by simp [d, hc']
  have : CharP R p := (CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)).2
    (by simpa only [map_natCast, map_zero] using congrArg f (ZMod.natCast_self p))
  have hd : d ^ p = d := by
    dsimp only [d]
    rw [sub_pow_char, hr, ← map_pow, ZMod.pow_card]
  -- The difference is in the maximal ideal and is killed by a unit.
  let e := d ^ (p - 1)
  have he : g e = 0 := by
    dsimp only [e]
    rw [map_pow, hg, zero_pow]
    exact Nat.sub_ne_zero_of_lt (Fact.out : p.Prime).one_lt
  have hu : IsUnit (1 - e) := by
    apply IsLocalRing.isUnit_one_sub_self_of_mem_nonunits
    intro h
    exact (h.map g).ne_zero he
  have hpow : d * e = d ^ p := by
    dsimp only [e]
    rw [← pow_succ', Nat.sub_add_cancel (Fact.out : p.Prime).pos]
  have hmul : d * (1 - e) = 0 := by
    rw [mul_sub, mul_one, hpow, hd, sub_self]
  have : d = 0 := hu.mul_right_cancel (hmul.trans (zero_mul _).symm)
  exact ⟨c, (sub_eq_zero.mp this).symm⟩

end IsLocalRing
