/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.Tactic.Ring

/-!
# Eigenvectors of a ring map on a localization away from an eigenvector

Let `σ` be a ring endomorphism of `R`, let `f : R` satisfy `σ f = u * f`, and let
`A` be the localization of `R` away from `f`. Let `τ` be an endomorphism of `A` that lifts `σ`.
For `v : R`, the elements `y` of `A` with `τ y = v * y` are the fractions `x / f ^ k` with
`σ x = u ^ k * v * x`. In particular the elements fixed by `τ` are the fractions `x / f ^ k` with
`σ x = u ^ k * x`. This applies to the fixed points of a power of an automorphism on `B[1/f]`,
where `f` lies in an eigenspace of that power.

The eigenvalue `u` need not be a unit of `R`, nor `f` a nonzerodivisor: `τ` sends the image of `f`
to a unit, so `u` becomes a unit in `A`.

## Main results

* `TauCeti.ringHom_apply_eq_mul_iff_of_away`: an element `y` of `A` satisfies `τ y = v * y` if and
  only if `y * f ^ k = x` in `A` for some `k` and some `x` with `σ x = u ^ k * v * x`.
* `TauCeti.ringHom_apply_eq_self_iff_of_away`: an element `y` of `A` is fixed by `τ` if and only
  if `y * f ^ k = x` in `A` for some `k` and some `x` with `σ x = u ^ k * x`.
* `TauCeti.exists_mul_algebraMap_pow_eq_iff_of_pow`: for `a ≠ 0`, this description for `f ^ a`
  and `u ^ a` gives the same elements as the description for `f` and `u`.

## References

* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*,
  arXiv:2102.13459 (2021), Proposition II.2.7 and its proof.
-/

public section

namespace TauCeti

variable {R A : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A]

/-- Let `A` be the localization of `R` away from an element `f` with `σ f = u * f`, and let `τ`
lift `σ` to `A`. Then `τ y = v * y` if and only if `y * f ^ k = x` for some `k` and some `x : R`
with `σ x = u ^ k * v * x`. -/
theorem ringHom_apply_eq_mul_iff_of_away (f : R) [IsLocalization.Away f A] (σ : R →+* R)
    (τ : A →+* A) (hτ : ∀ r, τ (algebraMap R A r) = algebraMap R A (σ r)) {u : R}
    (hσ : σ f = u * f) (v : R) (y : A) :
    τ y = algebraMap R A v * y ↔ ∃ (k : ℕ) (x : R), σ x = u ^ k * v * x ∧
      y * algebraMap R A f ^ k = algebraMap R A x := by
  -- `τ` multiplies the `k`-th power of the image of `f` by the image of `u ^ k`
  have key : ∀ k : ℕ, τ (algebraMap R A f ^ k) =
      algebraMap R A (u ^ k) * algebraMap R A f ^ k := by
    intro k
    simp only [map_pow, map_mul, hτ, hσ, mul_pow]
  constructor
  · intro h
    obtain ⟨k, x, hx⟩ := IsLocalization.Away.surj f y
    have h1 := congrArg τ hx
    rw [map_mul, h, key, hτ] at h1
    have h2 : algebraMap R A (σ x) = algebraMap R A (u ^ k * v * x) := by
      rw [map_mul, ← hx, ← h1, map_mul]
      ring
    -- The two numerators agree after multiplication by a power of `f`.
    obtain ⟨⟨_, n, rfl⟩, hn⟩ := (IsLocalization.eq_iff_exists (Submonoid.powers f) A).1 h2
    refine ⟨n + k, f ^ n * x, ?_, ?_⟩
    · calc σ (f ^ n * x) = u ^ n * (f ^ n * σ x) := by rw [map_mul, map_pow, hσ]; ring
        _ = u ^ n * (f ^ n * (u ^ k * v * x)) := by rw [hn]
        _ = u ^ (n + k) * v * (f ^ n * x) := by ring
    · rw [map_mul, ← hx, map_pow]
      ring
  · rintro ⟨k, x, hx, hy⟩
    have h1 := congrArg τ hy
    rw [map_mul, hτ, hx, map_mul, map_mul, ← hy] at h1
    -- `τ` sends the unit `f ^ k` of `A` to a unit
    refine ((IsLocalization.Away.algebraMap_pow_isUnit (S := A) f k).map τ).mul_left_inj.1 ?_
    rw [h1, key]
    ring

/-- Let `A` be the localization of `R` away from an element `f` with `σ f = u * f`, and let `τ`
lift `σ` to `A`. Then `τ y = y` if and only if `y * f ^ k = x` for some `k` and some `x : R` with
`σ x = u ^ k * x`. -/
theorem ringHom_apply_eq_self_iff_of_away (f : R) [IsLocalization.Away f A] (σ : R →+* R)
    (τ : A →+* A) (hτ : ∀ r, τ (algebraMap R A r) = algebraMap R A (σ r)) {u : R}
    (hσ : σ f = u * f) (y : A) :
    τ y = y ↔ ∃ (k : ℕ) (x : R), σ x = u ^ k * x ∧ y * algebraMap R A f ^ k =
      algebraMap R A x := by
  simpa using ringHom_apply_eq_mul_iff_of_away f σ τ hτ hσ 1 y

/-- **Replacing `(f, u)` by `(f ^ a, u ^ a)`.** Let `σ f = u * f` and `a ≠ 0`.
The elements `y` of an `R`-algebra with `y * f ^ k = x` for some `k` and some `x` with
`σ x = u ^ k * x` are the same for `f ^ a` and `u ^ a` as for `f` and `u`. -/
theorem exists_mul_algebraMap_pow_eq_iff_of_pow
    (σ : R →+* R) {f u : R} (hσ : σ f = u * f) {a : ℕ} (ha : a ≠ 0) (y : A) :
    (∃ (k : ℕ) (x : R), σ x = (u ^ a) ^ k * x ∧
      y * algebraMap R A (f ^ a) ^ k = algebraMap R A x) ↔
    ∃ (k : ℕ) (x : R), σ x = u ^ k * x ∧ y * algebraMap R A f ^ k = algebraMap R A x := by
  constructor
  · rintro ⟨k, x, hx, hy⟩
    exact ⟨a * k, x, by rw [hx, pow_mul], by rw [← hy, map_pow, pow_mul]⟩
  · rintro ⟨k, x, hx, hy⟩
    obtain ⟨b, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero ha
    -- The fraction `x / f ^ k` is also `f ^ (b * k) * x / f ^ ((b + 1) * k)`.
    refine ⟨k, f ^ (b * k) * x, ?_, ?_⟩
    · rw [map_mul, map_pow, hσ, hx]
      ring
    · rw [map_mul, ← hy, map_pow, map_pow]
      ring

end TauCeti
