/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.IntegralClosure.PRootClosure

import TauCeti.RingTheory.Localization.Defs

/-!
# Roots of multiples of `ϖ` in the localization away from `ϖ`

Let `R` be a commutative ring, `ϖ ∈ R` and `A = R[1/ϖ]`. This file gives conditions under which the
image of `R` in `A` contains every `x ∈ A` with a positive power in the image of `ϖ R`. This holds
if the image of `R` is integrally closed in `A`; here it is shown if the image of `R` is closed
under `q`-th roots for a single `q > 1`, for instance if `R` is perfect. The element `ϖ` may be a
zero divisor.

If `A` has the topology in which the `ϖ ^ n R` are the neighbourhoods of `0`, these `x` are the
topologically nilpotent elements, and `TauCeti.Huber.exists_isAwayGauge_iff` shows that the
condition is equivalent to the existence of a power-multiplicative gauge on `A` relative to `R`.

## Main results

* `IsLocalization.Away.mem_range_of_pow_eq_algebraMap_mul_of_isPRootClosed`: the case in which the
  image of `R` is closed under `q`-th roots.
* `IsLocalization.Away.mem_range_of_pow_eq_algebraMap_mul`: the case in which the `q`-th power map
  is surjective on `R` and injective on `A`;
  `IsLocalization.Away.mem_range_of_pow_eq_algebraMap_mul_of_bijective`: in particular, the case in
  which it is bijective on `R`.
-/

public section

namespace IsLocalization.Away

variable {R : Type*} [CommRing R] {ϖ : R} {A : Type*} [CommRing A] [Algebra R A]
  [IsLocalization.Away ϖ A]

/-- If the image of `R` in `R[1/ϖ]` is closed under `q`-th roots, for some `q > 1`, then it contains
every element with a positive power in the image of `ϖ R`. -/
theorem mem_range_of_pow_eq_algebraMap_mul_of_isPRootClosed {q : ℕ} (hq : 1 < q)
    (hA : (⊥ : Subalgebra R A).IsPRootClosed q)
    (x : A) (n : ℕ) (a : R) (hx : x ^ (n + 1) = algebraMap R A (ϖ * a)) :
    x ∈ (algebraMap R A).range := by
  obtain ⟨m, b, hb⟩ := IsLocalization.Away.surj ϖ x
  -- write `q ^ k = (n + 1) i + j` with `j ≤ n` and `m j ≤ i`; then `x ^ ((n + 1) i)` is a multiple
  -- of `ϖ ^ (m j)`, which clears the denominator of `x ^ j`
  set k := m * n * (n + 1)
  have hi : m * (q ^ k % (n + 1)) ≤ q ^ k / (n + 1) :=
    (Nat.mul_le_mul_left m (Nat.lt_succ_iff.1 (Nat.mod_lt _ n.succ_pos))).trans
      ((Nat.le_div_iff_mul_le n.succ_pos).2 (Nat.lt_pow_self hq).le)
  obtain ⟨l, hl⟩ := Nat.exists_eq_add_of_le hi
  refine Algebra.mem_bot.1 (hA.mem_of_pow_pow_mem (n := k) (Algebra.mem_bot.2
    ⟨ϖ ^ l * a ^ (q ^ k / (n + 1)) * b ^ (q ^ k % (n + 1)), ?_⟩))
  calc _ = algebraMap R A (ϖ * a) ^ (q ^ k / (n + 1)) * x ^ (q ^ k % (n + 1)) := by
        simp only [map_mul, map_pow, ← hb]
        rw [mul_pow (algebraMap R A ϖ), hl]
        ring
    _ = x ^ q ^ k := by rw [← hx, ← pow_mul, ← pow_add, Nat.div_add_mod]

/-- If the `q`-th power map is surjective on `R` and injective on `R[1/ϖ]`, for some `q > 1`, then
the image of `R` contains every element of `R[1/ϖ]` with a positive power in the image of `ϖ R`. -/
theorem mem_range_of_pow_eq_algebraMap_mul {q : ℕ} (hq : 1 < q)
    (hR : Function.Surjective fun a : R ↦ a ^ q) (hA : Function.Injective fun x : A ↦ x ^ q)
    (x : A) (n : ℕ) (a : R) (hx : x ^ (n + 1) = algebraMap R A (ϖ * a)) :
    x ∈ (algebraMap R A).range := by
  refine mem_range_of_pow_eq_algebraMap_mul_of_isPRootClosed hq
    (Subalgebra.isPRootClosed_iff.2 fun y hy ↦ ?_) x n a hx
  obtain ⟨b, hb⟩ := Algebra.mem_bot.1 hy
  obtain ⟨c, rfl⟩ := hR b
  exact Algebra.mem_bot.2 ⟨c, hA (by simpa using hb)⟩

/-- If the `q`-th power map is bijective on `R`, for some `q > 1`, then the image of `R` contains
every element of `R[1/ϖ]` with a positive power in the image of `ϖ R`. -/
theorem mem_range_of_pow_eq_algebraMap_mul_of_bijective {q : ℕ} (hq : 1 < q)
    (hR : Function.Bijective fun a : R ↦ a ^ q)
    (x : A) (n : ℕ) (a : R) (hx : x ^ (n + 1) = algebraMap R A (ϖ * a)) :
    x ∈ (algebraMap R A).range :=
  mem_range_of_pow_eq_algebraMap_mul hq hR.surjective
    (IsLocalization.injective_pow (.powers ϖ) A hR.injective) x n a hx

end IsLocalization.Away
