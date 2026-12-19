/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Localization.Away.Basic

/-!
# Fixed points of a ring map on a localization away from an eigenvector

Let `σ` be a ring endomorphism of `R`, let `f : R` satisfy `σ f = u * f` for a unit `u`, and let
`A` be the localization of `R` away from `f`. Let `τ` be an endomorphism of `A` that lifts `σ`.
The elements of `A` fixed by `τ` are the fractions `x / f ^ k` with `σ x = u ^ k * x`.
This applies to the fixed points of a power of an automorphism on `B[1/f]`, where `B` is a domain
and `f` lies in an eigenspace of that power for a unit scalar.

## Main results

* `TauCeti.ringHom_apply_eq_self_iff_of_away`: an element `y` of `A` is fixed by `τ` if and only
  if `y * f ^ k = x` in `A` for some `k` and some `x` with `σ x = u ^ k * x`.
* `TauCeti.exists_eigen_pow_iff_of_away`: this description for `f ^ a` and the unit `u ^ a`
  gives the same elements as the description for `f` and `u`.

## References

* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*,
  arXiv:2102.13459 (2021), Proposition II.2.7 and its proof.
-/

public section

namespace TauCeti

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]

/-- Let `A` be the localization of `R` away from a non-zero-divisor `f` with `σ f = u * f` for a
unit `u`, and let `τ` lift `σ` to `A`. Then `τ y = y` if and only if `y * f ^ k = x` for some `k`
and some `x : R` with `σ x = u ^ k * x`. -/
theorem ringHom_apply_eq_self_iff_of_away (f : R) [IsLocalization.Away f A] (σ : R →+* R)
    (τ : A →+* A) (hτ : ∀ r, τ (algebraMap R A r) = algebraMap R A (σ r)) {u : Rˣ}
    (hσ : σ f = u * f) (hf : f ∈ nonZeroDivisors R) (y : A) :
    τ y = y ↔ ∃ (k : ℕ) (x : R), σ x = (u : R) ^ k * x ∧ y * algebraMap R A f ^ k =
      algebraMap R A x := by
  -- `τ` multiplies the `k`-th power of the image of `f` by the image of `u ^ k`
  have key : ∀ k : ℕ, τ (algebraMap R A f ^ k) =
      algebraMap R A ((u : R) ^ k) * algebraMap R A f ^ k := by
    intro k
    simp only [map_pow, map_mul, hτ, hσ, mul_pow]
  have hu : ∀ k : ℕ, IsUnit (algebraMap R A ((u : R) ^ k)) :=
    fun k => (u.isUnit.pow k).map (algebraMap R A)
  have hab : ∀ k : ℕ, IsUnit (algebraMap R A ((u : R) ^ k) * algebraMap R A f ^ k) :=
    fun k => (hu k).mul (IsLocalization.Away.algebraMap_pow_isUnit f k)
  constructor
  · intro h
    obtain ⟨k, x, hx⟩ := IsLocalization.Away.surj f y
    refine ⟨k, x, ?_, hx⟩
    have hM : Submonoid.powers f ≤ nonZeroDivisors R := Submonoid.powers_le.2 hf
    apply IsLocalization.injective A hM
    have h1 := congrArg τ hx
    rw [map_mul, h, key, hτ] at h1
    rw [map_mul, ← hx, ← h1]
    ring
  · rintro ⟨k, x, hx, hy⟩
    have h1 := congrArg τ hy
    rw [map_mul, key, hτ, hx, map_mul] at h1
    apply (hab k).mul_left_inj.1
    rw [h1, ← hy]
    ring

/-- For `a : ℕ`, the description of the `τ`-fixed elements of `A` through `f ^ a` and `u ^ a`
agrees with the description through `f` and `u`, when `A` is the localization away from both
`f` and `f ^ a`. -/
theorem exists_eigen_pow_iff_of_away (f : R) (a : ℕ) [IsLocalization.Away f A]
    [IsLocalization.Away (f ^ a) A] (σ : R →+* R) (τ : A →+* A)
    (hτ : ∀ r, τ (algebraMap R A r) = algebraMap R A (σ r)) {u : Rˣ}
    (hσ : σ f = u * f) (hf : f ∈ nonZeroDivisors R) (y : A) :
    (∃ (k : ℕ) (x : R), σ x = ((u ^ a : Rˣ) : R) ^ k * x ∧
      y * algebraMap R A (f ^ a) ^ k = algebraMap R A x) ↔
    ∃ (k : ℕ) (x : R), σ x = (u : R) ^ k * x ∧
      y * algebraMap R A f ^ k = algebraMap R A x := by
  have hσa : σ (f ^ a) = ((u ^ a : Rˣ) : R) * f ^ a := by
    rw [map_pow, hσ, mul_pow, Units.val_pow_eq_pow_val]
  have hfa : f ^ a ∈ nonZeroDivisors R := pow_mem hf a
  exact (ringHom_apply_eq_self_iff_of_away (f ^ a) σ τ hτ hσa hfa y).symm.trans
    (ringHom_apply_eq_self_iff_of_away f σ τ hτ hσ hf y)

end TauCeti
