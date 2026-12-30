/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Perfect
public import Mathlib.RingTheory.Localization.Defs

/-!
# Localizations of perfect rings

If the `n`-th power map `x ↦ x ^ n` of a commutative ring `R` is injective or surjective, then so is
that of every localization `S` of `R`. In particular, a localization of a
perfect ring is perfect. No saturation of the submonoid is needed, and `S` may be the zero ring.

The power map of `S` is injective because it is multiplicative: if `m a ^ n = m b ^ n` for a
denominator `m`, then `(m a) ^ n = (m b) ^ n`. It is surjective because, for `x ∈ R` and a
denominator `s`, the fraction `x / s = x s ^ (n - 1) / s ^ n` is the `n`-th power of `y / s`, where
`y ^ n = x s ^ (n - 1)`.

## Main results

* `IsLocalization.injective_pow`, `IsLocalization.surjective_pow`: injectivity and surjectivity of
  the `n`-th power map pass to localizations.
* `IsLocalization.perfectRing`: a localization of a perfect ring is perfect.
-/

public section

namespace IsLocalization

variable {R : Type*} [CommRing R] (M : Submonoid R) (S : Type*) [CommRing S] [Algebra R S]
  [IsLocalization M S] {n : ℕ}

include M

/-- If the `n`-th power map of `R` is injective, so is that of a localization of `R`. -/
theorem injective_pow (h : Function.Injective fun a : R ↦ a ^ n) :
    Function.Injective fun a : S ↦ a ^ n := by
  rcases eq_or_ne n 0 with rfl | hn
  · -- a ring with injective `0`-th power map is trivial
    have : Subsingleton R := ⟨fun a b ↦ h (by simp)⟩
    have := (algebraMap R S).codomain_trivial
    exact Function.injective_of_subsingleton _
  intro z w hzw
  obtain ⟨x, s, rfl⟩ := exists_mk'_eq M z
  obtain ⟨y, t, rfl⟩ := exists_mk'_eq M w
  simp only [← mk'_pow, mk'_eq_iff_eq] at hzw
  obtain ⟨m, hm⟩ := (eq_iff_exists M S).mp hzw
  rw [mk'_eq_iff_eq, eq_iff_exists M S]
  refine ⟨m, h ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hn
  simp only [SubmonoidClass.coe_pow] at hm ⊢
  linear_combination (m : R) ^ k * hm

/-- If every element of `R` is an `n`-th power, so is every element of a localization of `R`. -/
theorem surjective_pow (h : Function.Surjective fun a : R ↦ a ^ n) :
    Function.Surjective fun a : S ↦ a ^ n := by
  rcases eq_or_ne n 0 with rfl | hn
  · -- a ring with surjective `0`-th power map is trivial
    have : Subsingleton R := subsingleton_of_forall_eq 1 fun a ↦ by
      simpa using (h a).choose_spec.symm
    have := (algebraMap R S).codomain_trivial
    exact Function.surjective_to_subsingleton _
  intro z
  obtain ⟨x, s, rfl⟩ := exists_mk'_eq M z
  obtain ⟨y, hy⟩ := h (x * s ^ (n - 1))
  refine ⟨mk' S y s, ?_⟩
  -- `h` is about `fun a ↦ a ^ n`; `beta_reduce` applies this function to the roots.
  beta_reduce at hy ⊢
  rw [← mk'_pow, mk'_eq_iff_eq, hy, SubmonoidClass.coe_pow, mul_left_comm, ← pow_succ',
    Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 hn), mul_comm]

end IsLocalization

/-- A localization of a perfect ring is perfect. Here `PerfectRing R p` says that the `p`-th power
map of `R` is bijective; `p` need not be the exponential characteristic of `R`. -/
theorem IsLocalization.perfectRing {R : Type*} [CommRing R] (p : ℕ) [PerfectRing R p]
    (M : Submonoid R) (S : Type*) [CommRing S] [Algebra R S] [IsLocalization M S] :
    PerfectRing S p :=
  ⟨injective_pow M S PerfectRing.bijective_frobenius.injective,
    surjective_pow M S PerfectRing.bijective_frobenius.surjective⟩
