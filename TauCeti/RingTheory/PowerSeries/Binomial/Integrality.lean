/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.PowerSeries.Binomial.Basic
public import Mathlib.Algebra.Ring.Subring.Basic
import TauCeti.RingTheory.PowerSeries.Basic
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
(`PowerSeries.coeff_mem_of_one_add_pow_mul_pow_eq`). The general case follows by taking `n`-th
roots `a` times.

The `n`-th root of a perfect power `g ^ m`, with `g` integral, is integral when `n ∣ m`
(`PowerSeries.coeff_binomialPow_inv_mem_of_dvd`). Over `ℤ ⊆ ℚ` this is the only case if the linear
coefficient `c` of `g` is prime to `n`, since the root has linear coefficient `m c / n`
(`PowerSeries.forall_coeff_binomialPow_inv_mem_range_iff_dvd`).

## Main results

* `PowerSeries.exists_binomialPow_eq_one_add_pow_mul`: `(1 + n ^ (a + j + 1) g) ^ (1 / n ^ a)`
  is `1 + n ^ (j + 1) Y` for some `Y ∈ X R⟦X⟧`.
* `PowerSeries.coeff_binomialPow_inv_pow_mem`: `(1 + n ^ (a + 1) g) ^ (1 / n ^ a)` has
  coefficients in `R`.
* `PowerSeries.coeff_binomialPow_inv_mem_of_dvd`: if `g` has coefficients in `R` and `n ∣ m`, then
  `(g ^ m) ^ (1 / n)` has coefficients in `R`.
* `PowerSeries.forall_coeff_binomialPow_inv_mem_range_iff_dvd`: if `g` is integral with linear
  coefficient prime to `n`, then `(g ^ m) ^ (1 / n)` is integral exactly when `n ∣ m`.
-/

public section

namespace PowerSeries

variable {S : Type*} [CommRing S] [Algebra ℚ S] {R : Subring S}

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
  -- `w` is an `n`-th root of `1 + n ^ (j + 2) g`, so `Y` is integral
  have hpow : w ^ n = 1 + (n : S⟦X⟧) ^ (j + 2) * g :=
    pow_binomialPow_of_nsmul_eq_one hf <| by
      rw [nsmul_eq_mul, mul_inv_cancel₀ (by simpa using hn)]
  have hreg : IsLeftRegular (n : S⟦X⟧) := fun A B h ↦ by
    have h' : (n : S⟦X⟧) ^ 1 * A = (n : S⟦X⟧) ^ 1 * B := by simpa using h
    rw [hcast, hcast] at h'
    exact smul_right_injective _ (hne 1) h'
  exact ⟨Y, hY₀, coeff_mem_of_one_add_pow_mul_pow_eq hreg hY₀ (hwY ▸ hpow) hg, hwY⟩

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

/-- If `g` has constant coefficient `1` and coefficients in `R`, and `n ∣ m`, then the binomial root
`(g ^ m) ^ (1 / n) = g ^ (m / n)` has coefficients in `R`. -/
theorem coeff_binomialPow_inv_mem_of_dvd {g : S⟦X⟧} (hg₀ : constantCoeff g = 1)
    (hg : ∀ k, coeff k g ∈ R) {m n : ℕ} (h : n ∣ m) (k : ℕ) :
    coeff k ((g ^ m).binomialPow (n : ℚ)⁻¹) ∈ R := by
  rcases eq_or_ne n 0 with rfl | hn
  · rw [zero_dvd_iff.mp h, pow_zero, binomialPow_one_left, coeff_one]
    split_ifs
    exacts [R.one_mem, R.zero_mem]
  obtain ⟨d, rfl⟩ := h
  have hd : (n * d) • (n : ℚ)⁻¹ = d := by
    rw [nsmul_eq_mul, Nat.cast_mul, mul_right_comm,
      mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hn), one_mul]
  rw [binomialPow_pow hg₀, hd, binomialPow_natCast hg₀]
  exact coeff_pow_mem_of_forall_lt (n := k + 1) (fun j _ ↦ hg j) d (Nat.lt_succ_self k)

/-- **Integrality of roots of a perfect power.** Let `g` be an integral series with constant
coefficient `1` whose linear coefficient `c` is prime to `n`. The binomial root `(g ^ m) ^ (1 / n)`
has integral coefficients exactly when `n ∣ m`: its linear coefficient is `m c / n`. -/
theorem forall_coeff_binomialPow_inv_mem_range_iff_dvd {g : ℤ⟦X⟧} (hg₀ : constantCoeff g = 1)
    {n : ℕ} (hg₁ : IsCoprime (n : ℤ) (coeff 1 g)) (hn : n ≠ 0) (m : ℕ) :
    (∀ k, coeff k ((map (Int.castRingHom ℚ) (g ^ m)).binomialPow (n : ℚ)⁻¹) ∈
      (Int.castRingHom ℚ).range) ↔ n ∣ m := by
  have hg₀' : constantCoeff (map (Int.castRingHom ℚ) g) = 1 := by
    rw [constantCoeff_map, hg₀, map_one]
  have hgm : constantCoeff (map (Int.castRingHom ℚ) g ^ m) = 1 := by
    rw [map_pow, hg₀', one_pow]
  rw [map_pow]
  refine ⟨fun h ↦ ?_, coeff_binomialPow_inv_mem_of_dvd hg₀'
    (fun k ↦ by rw [coeff_map]; exact RingHom.mem_range_self _ _)⟩
  obtain ⟨a, ha⟩ := h 1
  -- the linear coefficient `m c / n` is the integer `a`
  have hma : (m : ℤ) * coeff 1 g = a * n := by
    have hn' : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    simp only [coeff_one_binomialPow hgm, coeff_one_pow, hg₀', coeff_map, eq_intCast, one_pow,
      mul_one, smul_eq_mul] at ha
    field_simp at ha
    exact_mod_cast ha.symm
  exact Int.natCast_dvd_natCast.mp (hg₁.dvd_of_dvd_mul_right (hma ▸ dvd_mul_left _ _))

end PowerSeries
