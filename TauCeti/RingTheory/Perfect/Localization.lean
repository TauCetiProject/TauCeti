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

A localization `S` of a perfect commutative semiring `R` is perfect, that is, if `x ↦ x ^ p` is
bijective on `R`, then it is bijective on `S`. This only uses the multiplication, so nothing is
assumed about the characteristic. The `p`-th power map of `S` is injective because two elements
`a` and `b` of `R` with `m a ^ p = m b ^ p` satisfy `(m a) ^ p = (m b) ^ p`, hence `m a = m b`. It
is surjective because, for `x ∈ R` and a denominator `s`, the fraction
`x / s = x s ^ (p - 1) / s ^ p` is the `p`-th power of `(x s ^ (p - 1)) ^ (1 / p) / s`. No
saturation of the submonoid is needed, and `S` may be the zero ring.

## Main results

* `IsLocalization.perfectRing`: a localization of a perfect ring is perfect, and
  `Localization.perfectRing`, the instance for `Localization M`.
-/

public section

/-- A localization of a perfect commutative semiring is perfect. -/
theorem IsLocalization.perfectRing {R : Type*} [CommSemiring R] (p : ℕ) [PerfectRing R p]
    (M : Submonoid R) (S : Type*) [CommSemiring S] [Algebra R S] [IsLocalization M S] :
    PerfectRing S p := by
  have hR := PerfectRing.bijective_frobenius (R := R) (p := p)
  obtain rfl | hp := eq_or_ne p 0
  · -- The map `x ↦ x ^ 0` is constant, so `R` is trivial.
    have : Subsingleton R := ⟨fun a b ↦ hR.1 (by simp)⟩
    have := IsLocalization.subsingleton (S := S) (M := M) (Subsingleton.elim (1 : R) 0 ▸ M.one_mem)
    exact PerfectRing.of_subsingleton S 0
  refine ⟨⟨fun z w h ↦ ?_, fun z ↦ ?_⟩⟩
  · -- If `(x / s) ^ p = (y / t) ^ p`, then `m (t x) ^ p = m (s y) ^ p` for some `m ∈ M`.
    obtain ⟨x, s, rfl⟩ := IsLocalization.exists_mk'_eq M z
    obtain ⟨y, t, rfl⟩ := IsLocalization.exists_mk'_eq M w
    simp only [← IsLocalization.mk'_pow, IsLocalization.mk'_eq_iff_eq] at h
    obtain ⟨m, hm⟩ := (IsLocalization.eq_iff_exists M S).mp h
    rw [IsLocalization.mk'_eq_iff_eq, IsLocalization.eq_iff_exists M S]
    refine ⟨m, hR.1 ?_⟩
    beta_reduce
    rw [SubmonoidClass.coe_pow, SubmonoidClass.coe_pow, ← mul_pow, ← mul_pow] at hm
    rw [mul_pow (m : R), mul_pow (m : R), ← pow_sub_one_mul hp, mul_assoc, hm, mul_assoc]
  · -- `x / s = x s ^ (p - 1) / s ^ p` is the `p`-th power of `(x s ^ (p - 1)) ^ (1 / p) / s`.
    obtain ⟨x, s, rfl⟩ := IsLocalization.exists_mk'_eq M z
    have hs : (s : R) * (x * s ^ (p - 1)) = s ^ p * x := by
      rw [mul_left_comm, mul_pow_sub_one hp, mul_comm]
    refine ⟨IsLocalization.mk' S ((powMulEquiv R p).symm (x * s ^ (p - 1))) s, ?_⟩
    -- `PerfectRing` states bijectivity of `fun x ↦ x ^ p`; `beta_reduce` applies it to the witness.
    beta_reduce
    rw [← IsLocalization.mk'_pow, powMulEquiv_symm_pow_p, IsLocalization.mk'_eq_iff_eq,
      SubmonoidClass.coe_pow, hs]

/-- The localization of a perfect commutative semiring at a submonoid is perfect. -/
instance Localization.perfectRing {R : Type*} [CommSemiring R] (p : ℕ) [PerfectRing R p]
    (M : Submonoid R) : PerfectRing (Localization M) p :=
  IsLocalization.perfectRing p M _
