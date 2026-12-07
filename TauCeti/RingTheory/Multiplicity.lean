/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Multiplicity

/-!
# Divisibility of a power by a power of a prime

The multiplicity of a prime `p` in `x ^ n` is `n` times its multiplicity in `x`
(`emultiplicity_pow`). This file records the resulting divisibility statement: a bound on the
power of `p` dividing `x ^ n` gives a bound on the power of `p` dividing `x`.

## Main results

* `Prime.pow_succ_dvd_of_pow_mul_add_one_dvd_pow`: for a prime `p`, if `p ^ (n * k + 1)` divides
  `x ^ n` then `p ^ (k + 1)` divides `x`.
* `exists_eq_pow_mul_pair_of_not_forall_pow_dvd`: in any commutative monoid, if not every power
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

end Prime

/-- If not every power `z ^ n` divides both `x` and `y`, then `(x, y)` factors as
`(z ^ n * γ₀, z ^ n * γ₁)` with `γ₀` and `γ₁` not both divisible by `z`. -/
theorem exists_eq_pow_mul_pair_of_not_forall_pow_dvd {M : Type*} [CommMonoid M] {z x y : M}
    (h : ¬ ∀ n : ℕ, z ^ n ∣ x ∧ z ^ n ∣ y) :
    ∃ (n : ℕ) (γ₀ γ₁ : M), x = z ^ n * γ₀ ∧ y = z ^ n * γ₁ ∧ ¬ (z ∣ γ₀ ∧ z ∣ γ₁) := by
  classical
  have hex : ∃ n : ℕ, ¬ (z ^ n ∣ x ∧ z ^ n ∣ y) := not_forall.mp h
  have hm_pos : 0 < Nat.find hex := Nat.pos_of_ne_zero fun h0 ↦
    (h0 ▸ Nat.find_spec hex) ⟨by simp, by simp⟩
  obtain ⟨⟨γ₀, hγ₀⟩, ⟨γ₁, hγ₁⟩⟩ :=
    not_not.mp (Nat.find_min hex (Nat.sub_lt hm_pos Nat.zero_lt_one))
  refine ⟨Nat.find hex - 1, γ₀, γ₁, hγ₀, hγ₁, ?_⟩
  rintro ⟨⟨r₀, rfl⟩, ⟨r₁, rfl⟩⟩
  exact Nat.find_spec hex
    ⟨⟨r₀, hγ₀.trans (by rw [← mul_assoc, ← pow_succ, Nat.sub_add_cancel hm_pos])⟩,
     ⟨r₁, hγ₁.trans (by rw [← mul_assoc, ← pow_succ, Nat.sub_add_cancel hm_pos])⟩⟩
