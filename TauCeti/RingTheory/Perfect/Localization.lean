/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Perfect
public import Mathlib.RingTheory.Localization.Defs
import TauCeti.RingTheory.Perfect.Basic

/-!
# Localizations of perfect rings

A localization `S` of a perfect ring `R` of exponential characteristic `p` is perfect. The `p`-th
power map of `S` is injective because an element of `R` killing a `p`-th power `b ^ p` kills `b`,
and it is surjective because, for `x ∈ R` and a denominator `s`, the fraction
`x / s = x s ^ (p - 1) / s ^ p` is the `p`-th power of `(x s ^ (p - 1)) ^ (1 / p) / s`. No
saturation of the submonoid is needed, and `S` may be the zero ring.

## Main results

* `IsLocalization.perfectRing`: a localization of a perfect ring is perfect, and
  `Localization.perfectRing`, the instance for `Localization M`.
-/

public section

/-- A localization of a perfect ring of exponential characteristic `p` is perfect. -/
theorem IsLocalization.perfectRing {R : Type*} [CommRing R] (p : ℕ) [ExpChar R p]
    [PerfectRing R p] (M : Submonoid R) (S : Type*) [CommRing S] [Algebra R S]
    [IsLocalization M S] : PerfectRing S p := by
  refine ⟨⟨fun z w h ↦ ?_, fun z ↦ ?_⟩⟩
  · -- If `(x / s) ^ p = (y / t) ^ p`, some `m ∈ M` kills `(t x - s y) ^ p`, hence `t x - s y`.
    obtain ⟨x, s, rfl⟩ := IsLocalization.exists_mk'_eq M z
    obtain ⟨y, t, rfl⟩ := IsLocalization.exists_mk'_eq M w
    simp only [← IsLocalization.mk'_pow, IsLocalization.mk'_eq_iff_eq] at h
    obtain ⟨m, hm⟩ := (IsLocalization.eq_iff_exists M S).mp h
    rw [IsLocalization.mk'_eq_iff_eq, IsLocalization.eq_iff_exists M S]
    refine ⟨m, ?_⟩
    rw [← sub_eq_zero, ← mul_sub] at hm ⊢
    refine TauCeti.mul_eq_zero_of_mul_pow_eq_zero_of_perfectRing (p := p) ?_
    rwa [sub_pow_expChar, mul_pow, mul_pow, ← SubmonoidClass.coe_pow, ← SubmonoidClass.coe_pow]
  · -- `x / s = x s ^ (p - 1) / s ^ p` is the `p`-th power of `(x s ^ (p - 1)) ^ (1 / p) / s`.
    obtain ⟨x, s, rfl⟩ := IsLocalization.exists_mk'_eq M z
    have hs : (s : R) * (x * s ^ (p - 1)) = s ^ p * x := by
      rw [mul_left_comm, ← pow_succ', Nat.sub_add_cancel (expChar_pos R p), mul_comm]
    refine ⟨IsLocalization.mk' S ((frobeniusEquiv R p).symm (x * s ^ (p - 1))) s, ?_⟩
    -- `PerfectRing` states bijectivity of `fun x ↦ x ^ p`; `beta_reduce` applies it to the witness.
    beta_reduce
    rw [← IsLocalization.mk'_pow, frobeniusEquiv_symm_pow_p, IsLocalization.mk'_eq_iff_eq,
      SubmonoidClass.coe_pow, hs]

/-- The localization of a perfect ring of exponential characteristic `p` at a submonoid is
perfect. -/
instance Localization.perfectRing {R : Type*} [CommRing R] (p : ℕ) [ExpChar R p] [PerfectRing R p]
    (M : Submonoid R) : PerfectRing (Localization M) p :=
  IsLocalization.perfectRing p M _
