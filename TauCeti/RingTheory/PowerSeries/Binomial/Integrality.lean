/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.PowerSeries.Binomial.Basic
public import Mathlib.Algebra.Ring.Subring.Basic
import TauCeti.RingTheory.PowerSeries.SubringCoeff

/-!
# Integrality of binomial roots of principal units

Let `S` be a commutative `ℚ`-algebra and `R` a subring of `S`, for instance `ℤ ⊆ ℚ`. The binomial
`n`-th root `(1 + Y) ^ (1 / n)` of a principal unit with `Y ∈ X R⟦X⟧` need not have coefficients in
`R`: `(1 + X) ^ (1 / 2) = 1 + X / 2 - X² / 8 + ⋯`. It does when `Y` is divisible by a high enough
power of `n`. If `g ∈ X R⟦X⟧`, then for all `a, j : ℕ`

  `(1 + n ^ (a + j + 1) g) ^ (1 / n ^ a) = 1 + n ^ (j + 1) Y`

for some `Y ∈ X R⟦X⟧` (`PowerSeries.exists_binomialPow_eq_one_add_pow_mul`). In particular the
root `(1 + n ^ (a + 1) g) ^ (1 / n ^ a)` has coefficients in `R`
(`PowerSeries.coeff_binomialPow_inv_pow_mem`). For instance `(1 - 16 X) ^ (1 / 8)`, the case
`n = 2`, `a = 3`, has integer coefficients, while `(1 - 16 X) ^ (1 / 16)` has coefficient `-15/2` at
`X²`.

The case `a = 1` is the heart of the matter. Writing the root as `1 + n ^ (j + 1) Y` and expanding
its `n`-th power by the binomial theorem, the equation `(1 + n ^ (j + 1) Y) ^ n = 1 + n ^ (j + 2) g`
becomes, after division by `n ^ (j + 2)`,

  `Y + ∑_{i < n - 1} C(n, i + 2) n ^ (i (j + 1) + j) Y ^ (i + 2) = g`,

whose coefficients determine those of `Y` recursively without any division
(`PowerSeries.coeff_mem_of_coeff_add_sum_C_mul_pow_mem`). The general case follows by taking `n`-th
roots `a` times.

## Main results

* `PowerSeries.exists_binomialPow_eq_one_add_pow_mul`: `(1 + n ^ (a + j + 1) g) ^ (1 / n ^ a)`
  is `1 + n ^ (j + 1) Y` for some `Y ∈ X R⟦X⟧`.
* `PowerSeries.coeff_binomialPow_inv_pow_mem`: `(1 + n ^ (a + 1) g) ^ (1 / n ^ a)` has
  coefficients in `R`.
-/

public section

open Finset

namespace PowerSeries

variable {S : Type*} [CommRing S] [Algebra ℚ S] {R : Subring S}

omit [Algebra ℚ S] in
/-- The binomial expansion of `(1 + n ^ (j + 1) Y) ^ n` with the factor `n ^ (j + 2)` of every
nonconstant term pulled out. -/
private theorem one_add_pow_mul_pow_eq (n j : ℕ) (Y : S⟦X⟧) :
    (1 + (n : S⟦X⟧) ^ (j + 1) * Y) ^ n = 1 + (n : S⟦X⟧) ^ (j + 2) * (Y + ∑ i ∈ range (n - 1),
      C ((n.choose (i + 2) * n ^ (i * (j + 1) + j) : ℕ) : S) * Y ^ (i + 2)) := by
  rcases n with _ | k
  · simp
  rw [add_comm, add_pow, sum_range_succ', sum_range_succ', Nat.add_sub_cancel, mul_add, mul_sum]
  have hterm : ∀ i ∈ range k, (((k + 1 : ℕ) : S⟦X⟧) ^ (j + 1) * Y) ^ (i + 1 + 1) *
      1 ^ (k + 1 - (i + 1 + 1)) * ((k + 1).choose (i + 1 + 1) : S⟦X⟧) =
      ((k + 1 : ℕ) : S⟦X⟧) ^ (j + 2) *
        (C (((k + 1).choose (i + 2) * (k + 1) ^ (i * (j + 1) + j) : ℕ) : S) * Y ^ (i + 2)) := by
    intro i _
    rw [map_natCast, Nat.cast_mul, Nat.cast_pow, one_pow, mul_one]
    generalize ((k + 1 : ℕ) : S⟦X⟧) = m
    ring
  rw [sum_congr rfl hterm]
  simp only [one_pow, mul_one, pow_zero, Nat.choose_zero_right, Nat.choose_one_right, zero_add,
    pow_one, Nat.cast_one]
  ring

/-- **One root.** If `g ∈ X R⟦X⟧`, the binomial `n`-th root of `1 + n ^ (j + 2) g` is
`1 + n ^ (j + 1) Y` for some `Y ∈ X R⟦X⟧`. -/
private theorem exists_binomialPow_inv_eq_one_add_pow_mul {g : S⟦X⟧} (hg₀ : constantCoeff g = 0)
    (hg : ∀ k, coeff k g ∈ R) (n j : ℕ) :
    ∃ Y : S⟦X⟧, constantCoeff Y = 0 ∧ (∀ k, coeff k Y ∈ R) ∧
      (1 + (n : S⟦X⟧) ^ (j + 2) * g).binomialPow (n : ℚ)⁻¹ = 1 + (n : S⟦X⟧) ^ (j + 1) * Y := by
  rcases eq_or_ne n 0 with rfl | hn
  · exact ⟨0, map_zero _, fun k ↦ by simp, by simp⟩
  -- multiplication by a natural number `m` is the scalar action of `(m : ℚ)`
  have hcast : ∀ (e : ℕ) (A : S⟦X⟧), (n : S⟦X⟧) ^ e * A = ((n : ℚ) ^ e) • A := fun e A ↦ by
    rw [← Nat.cast_pow, ← Nat.cast_pow, Nat.cast_smul_eq_nsmul, nsmul_eq_mul]
  have hne : ∀ e : ℕ, (n : ℚ) ^ e ≠ 0 := fun e ↦ pow_ne_zero e (Nat.cast_ne_zero.mpr hn)
  have hf : constantCoeff (1 + (n : S⟦X⟧) ^ (j + 2) * g) = 1 := by simp [hg₀]
  set w := (1 + (n : S⟦X⟧) ^ (j + 2) * g).binomialPow (n : ℚ)⁻¹
  set Y : S⟦X⟧ := ((n : ℚ) ^ (j + 1))⁻¹ • (w - 1)
  have hwY : w = 1 + (n : S⟦X⟧) ^ (j + 1) * Y := by
    rw [hcast, smul_smul, mul_inv_cancel₀ (hne _), one_smul, add_sub_cancel]
  have hY₀ : constantCoeff Y = 0 := by
    simp [Y, w, constantCoeff_binomialPow hf]
  -- the `n`-th power of the root, expanded binomially, recovers `1 + n ^ (j + 2) g`
  have hpow : w ^ n = 1 + (n : S⟦X⟧) ^ (j + 2) * g := by
    rw [pow_binomialPow hf, nsmul_eq_mul, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hn),
      binomialPow_one hf]
  rw [hwY, one_add_pow_mul_pow_eq, hcast, hcast] at hpow
  have hsum := smul_right_injective _ (hne (j + 2)) (add_left_cancel hpow)
  refine ⟨Y, hY₀, coeff_mem_of_coeff_add_sum_C_mul_pow_mem hY₀ (s := range (n - 1))
    (a := fun i ↦ ((n.choose (i + 2) * n ^ (i * (j + 1) + j) : ℕ) : S))
    (fun i _ ↦ natCast_mem R _) (hsum ▸ hg), hwY⟩

/-- **Integrality of iterated binomial roots.** If `g ∈ X R⟦X⟧`, then for all `a, j : ℕ` the
binomial root `(1 + n ^ (a + j + 1) g) ^ (1 / n ^ a)` is `1 + n ^ (j + 1) Y` for some
`Y ∈ X R⟦X⟧`. -/
theorem exists_binomialPow_eq_one_add_pow_mul {g : S⟦X⟧} (hg₀ : constantCoeff g = 0)
    (hg : ∀ k, coeff k g ∈ R) (n a j : ℕ) :
    ∃ Y : S⟦X⟧, constantCoeff Y = 0 ∧ (∀ k, coeff k Y ∈ R) ∧
      (1 + (n : S⟦X⟧) ^ (a + j + 1) * g).binomialPow ((n : ℚ) ^ a)⁻¹ =
        1 + (n : S⟦X⟧) ^ (j + 1) * Y := by
  induction a generalizing j g with
  | zero =>
    refine ⟨g, hg₀, hg, ?_⟩
    rw [pow_zero, inv_one, zero_add, binomialPow_one (by simp [hg₀])]
  | succ a ih =>
    -- take one `n`-th root, then `a` more
    obtain ⟨Y₁, hY₁₀, hY₁, hroot⟩ := exists_binomialPow_inv_eq_one_add_pow_mul hg₀ hg n (a + j)
    obtain ⟨Y, hY₀, hY, hY'⟩ := ih hY₁₀ hY₁ j
    refine ⟨Y, hY₀, hY, ?_⟩
    rw [show a + 1 + j + 1 = a + j + 2 by omega, pow_succ' (n : ℚ), mul_inv,
      ← binomialPow_binomialPow (by simp [hg₀]), hroot, hY']

/-- If `g ∈ X R⟦X⟧`, the binomial root `(1 + n ^ (a + 1) g) ^ (1 / n ^ a)` has coefficients
in `R`. For instance `(1 - 16 X) ^ (1 / 8)` has integer coefficients. -/
theorem coeff_binomialPow_inv_pow_mem {g : S⟦X⟧} (hg₀ : constantCoeff g = 0)
    (hg : ∀ k, coeff k g ∈ R) (n a k : ℕ) :
    coeff k ((1 + (n : S⟦X⟧) ^ (a + 1) * g).binomialPow ((n : ℚ) ^ a)⁻¹) ∈ R := by
  obtain ⟨Y, -, hY, h⟩ := exists_binomialPow_eq_one_add_pow_mul hg₀ hg n a 0
  rw [h, map_add, ← map_natCast C, ← map_pow, coeff_C_mul]
  refine add_mem ?_ (mul_mem (pow_mem (natCast_mem R n) _) (hY k))
  rw [coeff_one]
  split_ifs
  exacts [R.one_mem, R.zero_mem]

end PowerSeries
