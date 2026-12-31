/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Localization.Away.Basic

import Mathlib.Tactic.Ring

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

* `IsLocalization.Away.mem_range_of_pow_eq_algebraMap_mul_of_root_closed`: the case in which the
  image of `R` is closed under `q`-th roots.
* `IsLocalization.Away.mem_range_of_pow_eq_algebraMap_mul`: the case in which the `q`-th power map
  is surjective on `R` and injective on `A`.
-/

public section

namespace IsLocalization.Away

variable {R : Type*} [CommRing R] {ϖ : R} {A : Type*} [CommRing A] [Algebra R A]
  [IsLocalization.Away ϖ A]

/-- If the image of `R` in `R[1/ϖ]` is closed under `q`-th roots, for some `q > 1`, then it contains
every element with a positive power in the image of `ϖ R`. -/
theorem mem_range_of_pow_eq_algebraMap_mul_of_root_closed {q : ℕ} (hq : 1 < q)
    (hA : ∀ y : A, y ^ q ∈ (algebraMap R A).range → y ∈ (algebraMap R A).range)
    (x : A) (n : ℕ) (a : R) (hx : x ^ (n + 1) = algebraMap R A (ϖ * a)) :
    x ∈ (algebraMap R A).range := by
  have hroot (k : ℕ) {y : A} (hy : y ^ q ^ k ∈ (algebraMap R A).range) :
      y ∈ (algebraMap R A).range := by
    induction k with
    | zero => simpa using hy
    | succ k ih => exact ih (hA _ (by rwa [← pow_mul, ← pow_succ]))
  obtain ⟨m, b, hb⟩ := IsLocalization.Away.surj ϖ x
  -- write `q ^ k = (n + 1) i + j` with `j ≤ n` and `m j ≤ i`; then `x ^ ((n + 1) i)` is a multiple
  -- of `ϖ ^ (m j)`, which clears the denominator of `x ^ j`
  set k := m * n * (n + 1)
  have hi : m * (q ^ k % (n + 1)) ≤ q ^ k / (n + 1) :=
    (Nat.mul_le_mul_left m (Nat.lt_succ_iff.1 (Nat.mod_lt _ n.succ_pos))).trans
      ((Nat.le_div_iff_mul_le n.succ_pos).2 (Nat.lt_pow_self hq).le)
  obtain ⟨l, hl⟩ := Nat.exists_eq_add_of_le hi
  refine hroot k ⟨ϖ ^ l * a ^ (q ^ k / (n + 1)) * b ^ (q ^ k % (n + 1)), ?_⟩
  calc _ = algebraMap R A (ϖ * a) ^ (q ^ k / (n + 1)) * x ^ (q ^ k % (n + 1)) := by
        simp only [map_mul, map_pow, ← hb]
        rw [mul_pow (algebraMap R A ϖ), hl]
        ring
    _ = x ^ q ^ k := by rw [← hx, ← pow_mul, ← pow_add, Nat.div_add_mod]

/-- If the `q`-th power map is surjective on `R` and injective on `R[1/ϖ]`, for some `q > 1`, then
the image of `R` contains every element of `R[1/ϖ]` with a positive power in the image of `ϖ R`. If
the `q`-th power map is injective on `R`, then it is injective on `R[1/ϖ]` by
`IsLocalization.injective_pow`. -/
theorem mem_range_of_pow_eq_algebraMap_mul {q : ℕ} (hq : 1 < q)
    (hR : Function.Surjective fun a : R ↦ a ^ q) (hA : Function.Injective fun x : A ↦ x ^ q)
    (x : A) (n : ℕ) (a : R) (hx : x ^ (n + 1) = algebraMap R A (ϖ * a)) :
    x ∈ (algebraMap R A).range := by
  refine mem_range_of_pow_eq_algebraMap_mul_of_root_closed hq (fun y ⟨b, hb⟩ ↦ ?_) x n a hx
  obtain ⟨c, rfl⟩ := hR b
  exact ⟨c, hA (by simpa using hb)⟩

end IsLocalization.Away
