/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Multiplicity

/-!
# Multiplicity and common power-divisibility factorization

The multiplicity of a prime `p` in `x ^ n` is `n` times its multiplicity in `x`
(`emultiplicity_pow`), giving a divisibility bound on `x` from a bound on `x ^ n`. In addition,
in any monoid, if not every power `z ^ n` divides both `x` and `y`, one can extract the maximal
common power `z ^ n` dividing `(x, y)` so that the remaining factors are not both divisible by `z`
(used for coprime-to-`z` reduction). Finally, multiplicities can be compared along a monoid map
that detects divisibility by `b` through a prime `p` dividing the image of `b` exactly once.

## Main results

* `Prime.pow_succ_dvd_of_pow_mul_add_one_dvd_pow`: for a prime `p`, if `p ^ (n * k + 1)` divides
  `x ^ n` then `p ^ (k + 1)` divides `x`.
* `Prime.emultiplicity_map_eq_of_emultiplicity_map_eq_one`: along a monoid map `f` for which
  `p ∣ f x` forces `b ∣ x`, if `p` divides `f b` exactly once then the multiplicity of `p` in
  `f c` is that of `b` in `c`.
* `TauCeti.exists_eq_pow_mul_and_eq_pow_mul_and_not_and_dvd`: in any monoid, if not every power
  `z ^ n` divides both `x` and `y`, then `(x, y)` factors as `(z ^ n * γ₀, z ^ n * γ₁)` with
  `γ₀` and `γ₁` not both divisible by `z`.
-/

public section

section Prime

variable {α : Type*} [CommMonoidWithZero α] [IsCancelMulZero α]

/-- For a prime `p`, if `p ^ (n * k + 1)` divides `x ^ n` then `p ^ (k + 1)` divides `x`: the
multiplicity of `p` in `x ^ n` is `n` times that in `x`. -/
theorem Prime.pow_succ_dvd_of_pow_mul_add_one_dvd_pow {p x : α} (hp : Prime p) {n k : ℕ}
    (h : p ^ (n * k + 1) ∣ x ^ n) : p ^ (k + 1) ∣ x := by
  rw [pow_dvd_iff_le_emultiplicity, emultiplicity_pow hp, Nat.cast_add_one,
    ENat.natCast_add_one_le_iff, Nat.cast_mul] at h
  rw [pow_dvd_iff_le_emultiplicity, Nat.cast_add_one, ENat.natCast_add_one_le_iff]
  exact lt_of_mul_lt_mul_left' h

/-- **Comparing multiplicities along a monoid map.** Let `f : β →* α` be a monoid map and `p` a
prime of `α` such that `p ∣ f x` implies `b ∣ x`. If `p` divides `f b` exactly once, then `p`
divides `f c` exactly as often as `b` divides `c`. This is the case `emultiplicity p (f b) = 1`
of `multiplicity_map_eq_mul`, without assuming that `b` has finite multiplicity in `c`. -/
theorem Prime.emultiplicity_map_eq_of_emultiplicity_map_eq_one {β : Type*} [Monoid β] {p : α}
    (hp : Prime p) {b : β} (f : β →* α) (hf : ∀ x, p ∣ f x → b ∣ x)
    (hb : emultiplicity p (f b) = 1) (c : β) :
    emultiplicity p (f c) = emultiplicity b c := by
  by_cases hbc : FiniteMultiplicity b c
  · obtain ⟨x, hc, hx⟩ := hbc.exists_eq_pow_mul_and_not_dvd
    conv_lhs => rw [hc]
    rw [hbc.emultiplicity_eq_multiplicity, map_mul, map_pow, emultiplicity_mul hp,
      emultiplicity_pow hp, hb, mul_one, emultiplicity_eq_zero.mpr (mt (hf x) hx), add_zero]
  · rw [emultiplicity_eq_top.mpr hbc, emultiplicity_eq_top, FiniteMultiplicity.not_iff_forall]
    have hpb : p ∣ f b := dvd_of_emultiplicity_pos (by simp [hb])
    exact fun n ↦ (pow_dvd_pow_of_dvd hpb n).trans
      (map_pow f b n ▸ map_dvd f (FiniteMultiplicity.not_iff_forall.mp hbc n))

end Prime

/-- If not every power `z ^ n` divides both `x` and `y` in a monoid `M`, then `(x, y)` factors
as `(z ^ n * γ₀, z ^ n * γ₁)` with `γ₀` and `γ₁` not both divisible by `z`. -/
theorem TauCeti.exists_eq_pow_mul_and_eq_pow_mul_and_not_and_dvd {M : Type*} [Monoid M]
    {z x y : M} (h : ¬ ∀ n : ℕ, z ^ n ∣ x ∧ z ^ n ∣ y) :
    ∃ (n : ℕ) (γ₀ γ₁ : M), x = z ^ n * γ₀ ∧ y = z ^ n * γ₁ ∧ ¬ (z ∣ γ₀ ∧ z ∣ γ₁) := by
  classical
  have hex : ∃ n : ℕ, ¬ (z ^ n ∣ x ∧ z ^ n ∣ y) := not_forall.mp h
  have hm_pos : 0 < Nat.find hex := Nat.pos_of_ne_zero fun h0 ↦
    (h0 ▸ Nat.find_spec hex) ⟨by simp, by simp⟩
  obtain ⟨⟨γ₀, hγ₀⟩, ⟨γ₁, hγ₁⟩⟩ :=
    not_not.mp (Nat.find_min hex (Nat.sub_lt hm_pos Nat.zero_lt_one))
  refine ⟨Nat.find hex - 1, γ₀, γ₁, hγ₀, hγ₁, ?_⟩
  rintro ⟨⟨r₀, rfl⟩, ⟨r₁, rfl⟩⟩
  have hpow : z ^ (Nat.find hex - 1) * z = z ^ Nat.find hex := by
    rw [← pow_succ, Nat.sub_add_cancel hm_pos]
  exact Nat.find_spec hex
    ⟨⟨r₀, hγ₀.trans (by rw [← mul_assoc, hpow])⟩, ⟨r₁, hγ₁.trans (by rw [← mul_assoc, hpow])⟩⟩
