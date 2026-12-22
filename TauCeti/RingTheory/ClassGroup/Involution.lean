/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.ClassGroup.Basic

/-!
# Generators of ideal powers with a prescribed conjugate product

Let `R` be a Dedekind domain whose class group is a torsion group, let `σ` be an involutive ring
endomorphism of `R`, and let `a` be fixed by `σ`. If an ideal `I` satisfies `I * σ I = (a)`, then
some power `I ^ N` has a generator `π` with `π * σ π = a ^ N`, and not only with
`π * σ π = u * a ^ N` for a unit `u`.

The unit is removed by a square. Some power `I ^ n` has a generator `x`, and
`x * σ x = a ^ n * u` for a unit `u`. Both `x * σ x` and `a ^ n` are fixed by `σ`, so `u` is fixed
by `σ`. Then `π = x ^ 2 * u⁻¹` generates `I ^ (2 * n)`, and `π * σ π = a ^ (2 * n)`.

For the ring of integers of a CM field with its complex conjugation, this constructs Weil numbers
with a prescribed ideal.

## Main results

* `TauCeti.exists_span_singleton_eq_pow_and_mul_map_eq_pow_iff`: `I * σ I = (a)` exactly when some
  `I ^ N` with `N ≠ 0` has a generator `π` with `π * σ π = a ^ N`.
-/

public section

namespace TauCeti

variable {R F : Type*} [CommRing R] [IsDedekindDomain R] [FunLike F R R] [RingHomClass F R R]

/-- Let `R` be a Dedekind domain with torsion class group, `σ` an involutive ring endomorphism of
`R`, and `a` an element fixed by `σ`. An ideal `I` satisfies `I * σ I = (a)` if and only if some
power `I ^ N` with `N ≠ 0` has a generator `π` with `π * σ π = a ^ N`. -/
theorem exists_span_singleton_eq_pow_and_mul_map_eq_pow_iff (hR : IsMulTorsion (ClassGroup R))
    {σ : F} (hσ : Function.Involutive σ) {a : R} (ha : σ a = a) {I : Ideal R} :
    (∃ N ≠ 0, ∃ π : R, Ideal.span {π} = I ^ N ∧ π * σ π = a ^ N) ↔
      I * I.map σ = Ideal.span {a} := by
  constructor
  · rintro ⟨N, hN, π, hπ, h⟩
    have key : (I * I.map σ) ^ N = Ideal.span {a} ^ N := by
      rw [mul_pow, ← Ideal.map_pow, ← hπ, Ideal.map_span, Set.image_singleton, RingHom.coe_coe,
        Ideal.span_singleton_mul_span_singleton, h, Ideal.span_singleton_pow]
    exact dvd_antisymm ((UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd hN).1 key.dvd)
      ((UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd hN).1 key.symm.dvd)
  · intro h
    obtain ⟨n, hn, x, hx⟩ := ClassGroup.exists_pow_isPrincipal hR I
    rw [← Ideal.span] at hx
    rcases eq_or_ne a 0 with rfl | ha0
    · refine ⟨1, one_ne_zero, 0, ?_, by simp⟩
      have hI : I * I.map σ = ⊥ := by simpa using h
      rcases Ideal.mul_eq_bot.1 hI with hI | hI
      · simp [hI]
      · simp [(Ideal.map_eq_bot_iff_of_injective hσ.injective).1 hI]
    -- The element `x * σ x` generates `(a ^ n)`, so it is `a ^ n` times a unit `u`.
    have hassoc : Associated (a ^ n) (x * σ x) := by
      rw [← Ideal.span_singleton_eq_span_singleton, ← Ideal.span_singleton_pow, ← h, mul_pow,
        ← Ideal.map_pow, hx, Ideal.map_span, Set.image_singleton, RingHom.coe_coe,
        Ideal.span_singleton_mul_span_singleton]
    obtain ⟨u, hu⟩ := hassoc
    have hσu : σ (u : R) = u := by
      refine mul_left_cancel₀ (pow_ne_zero n ha0) ?_
      calc a ^ n * σ u = σ (a ^ n * u) := by rw [map_mul, map_pow, ha]
        _ = a ^ n * u := by rw [hu, map_mul, hσ x, mul_comm]
    have hσv : σ ((u⁻¹ : Rˣ) : R) = (u⁻¹ : Rˣ) := by
      refine u.isUnit.mul_left_cancel ?_
      calc (u : R) * σ (u⁻¹ : Rˣ) = σ (u * (u⁻¹ : Rˣ)) := by rw [map_mul, hσu]
        _ = u * (u⁻¹ : Rˣ) := by rw [Units.mul_inv, map_one]
    refine ⟨2 * n, by simpa using hn, x ^ 2 * (u⁻¹ : Rˣ), ?_, ?_⟩
    · rw [Ideal.span_singleton_mul_right_unit (Units.isUnit _), ← Ideal.span_singleton_pow, ← hx,
        ← pow_mul, mul_comm]
    · calc x ^ 2 * (u⁻¹ : Rˣ) * σ (x ^ 2 * (u⁻¹ : Rˣ))
          = (x * σ x) ^ 2 * ((u⁻¹ : Rˣ) : R) ^ 2 := by rw [map_mul, map_pow, hσv]; ring
        _ = (a ^ n) ^ 2 * ((u : R) * (u⁻¹ : Rˣ)) ^ 2 := by rw [← hu]; ring
        _ = a ^ (2 * n) := by rw [Units.mul_inv]; ring

end TauCeti
