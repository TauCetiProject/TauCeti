/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.PowerSeries.Basic
public import TauCeti.RingTheory.PowerSeries.PiTopology
import TauCeti.RingTheory.PowerSeries.CoeffProd

/-!
# Formal shifted `q`-Pochhammer power series

`TauCeti.shiftedQPochhammerSeries N c x` is defined unconditionally as the power series in `R⟦X⟧`
whose `m`-th coefficient is the `m`-th coefficient of the partial product
`∏ n ∈ Finset.range (m + 1), (1 - C x * X ^ (N * n + c))`. When `0 < N` (for every `c : ℕ`,
including `c = 0`), all factors with `n ≥ m + 1` have degree at least `m + 1`, so the partial
products converge in the coefficientwise topology (`hasProd_shiftedQPochhammerSeries`) and
stabilize in each degree (`coeff_shiftedQPochhammerSeries_eq_coeff_prod_range`), and
`shiftedQPochhammerSeries N c x` represents the formal infinite product
`∏_{n ≥ 0} (1 - x X^{N n + c})` satisfying `shiftedQPochhammerSeries_eq_one_sub_mul` and
`shiftedQPochhammerSeries_eq_prod_range_mul`. When `N = 0`, it is only a finite truncation
(`∏_{n ≤ m} (1 - x X^c)`) rather than an infinite product.
-/

public noncomputable section

namespace TauCeti

variable {R S : Type*} [CommRing R] [CommRing S]

/-- The formal shifted `q`-Pochhammer power series over a commutative ring `R`, defined
unconditionally so that its `m`-th coefficient is that of the partial product
`∏ n ∈ Finset.range (m + 1), (1 - C x * X ^ (N * n + c))`. For `0 < N`, the partial products
stabilize in each degree and model the infinite product `∏_{n ≥ 0} (1 - x X^{N n + c})`; for
`N = 0`, this is a formal degree-indexed truncation. -/
def shiftedQPochhammerSeries (N c : ℕ) (x : R) : PowerSeries R :=
  PowerSeries.mk fun m ↦ PowerSeries.coeff m
    (∏ n ∈ Finset.range (m + 1), (1 - PowerSeries.C x * PowerSeries.X ^ (N * n + c)))

/-- The `m`-th coefficient of `shiftedQPochhammerSeries N c x` is that of the partial product over
`n < m + 1`. -/
theorem coeff_shiftedQPochhammerSeries (N c : ℕ) (x : R) (m : ℕ) :
    (shiftedQPochhammerSeries N c x).coeff m = PowerSeries.coeff m
      (∏ n ∈ Finset.range (m + 1), (1 - PowerSeries.C x * PowerSeries.X ^ (N * n + c))) :=
  PowerSeries.coeff_mk m _

/-- For `0 < c`, the constant coefficient of `shiftedQPochhammerSeries N c x` is `1`. -/
@[simp]
theorem constantCoeff_shiftedQPochhammerSeries {N c : ℕ} (hc : 0 < c) (x : R) :
    PowerSeries.constantCoeff (shiftedQPochhammerSeries N c x) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_shiftedQPochhammerSeries]
  simp [hc.ne']

/-- At `c = 0`, the constant coefficient of `shiftedQPochhammerSeries N 0 x` is `1 - x`. -/
@[simp]
theorem constantCoeff_shiftedQPochhammerSeries_zero (N : ℕ) (x : R) :
    PowerSeries.constantCoeff (shiftedQPochhammerSeries N 0 x) = 1 - x := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_shiftedQPochhammerSeries]
  simp

/-- Mapping coefficients along a ring homomorphism commutes with `shiftedQPochhammerSeries`. -/
@[simp]
theorem map_shiftedQPochhammerSeries (f : R →+* S) (N c : ℕ) (x : R) :
    (shiftedQPochhammerSeries N c x).map f = shiftedQPochhammerSeries N c (f x) := by
  ext m
  rw [PowerSeries.coeff_map, coeff_shiftedQPochhammerSeries, coeff_shiftedQPochhammerSeries,
    ← PowerSeries.coeff_map]
  simp

/-- At `x = 0`, `shiftedQPochhammerSeries N c 0 = 1`. -/
@[simp]
theorem shiftedQPochhammerSeries_zero (N c : ℕ) :
    shiftedQPochhammerSeries N c (0 : R) = 1 := by
  ext m
  simp [coeff_shiftedQPochhammerSeries]

private theorem X_pow_dvd_one_sub_C_mul_X_pow_sub_one {N : ℕ} (hN : 0 < N) (c : ℕ) (x : R)
    {m n : ℕ} (hn : m + 1 ≤ n) :
    PowerSeries.X ^ (m + 1) ∣ (1 - PowerSeries.C x * PowerSeries.X ^ (N * n + c)) - 1 := by
  have hm : m + 1 ≤ N * n + c := by
    have := Nat.mul_le_mul hN hn
    omega
  simpa using dvd_mul_of_dvd_right (pow_dvd_pow PowerSeries.X hm) (-PowerSeries.C x)

open scoped PowerSeries.WithPiTopology in
/-- For `0 < N` and any topology on `R`, `shiftedQPochhammerSeries N c x` is the infinite product
`∏_{n ≥ 0} (1 - C x * X ^ (N * n + c))` in the coefficientwise topology. -/
theorem hasProd_shiftedQPochhammerSeries [TopologicalSpace R] {N : ℕ} (hN : 0 < N)
    (c : ℕ) (x : R) :
    HasProd (fun n : ℕ ↦ 1 - PowerSeries.C x * PowerSeries.X ^ (N * n + c))
      (shiftedQPochhammerSeries N c x) :=
  PowerSeries.WithPiTopology.hasProd_of_X_pow_dvd_sub_one (fun m ↦ Finset.range (m + 1))
    fun _ _ hn ↦ X_pow_dvd_one_sub_C_mul_X_pow_sub_one hN c x
      (by simpa [Finset.mem_range, not_lt] using hn)

/-- For `0 < N`, the `m`-th coefficient of `shiftedQPochhammerSeries N c x` agrees with that of
the partial product of any length `K ≥ m + 1`. -/
theorem coeff_shiftedQPochhammerSeries_eq_coeff_prod_range {N : ℕ} (hN : 0 < N) (c : ℕ) (x : R)
    {m K : ℕ} (hmK : m + 1 ≤ K) :
    (shiftedQPochhammerSeries N c x).coeff m = PowerSeries.coeff m
      (∏ n ∈ Finset.range K, (1 - PowerSeries.C x * PowerSeries.X ^ (N * n + c))) := by
  rw [coeff_shiftedQPochhammerSeries]
  exact (PowerSeries.coeff_prod_eq_coeff_prod_of_X_pow_dvd_sub_one
    (Finset.range_subset_range.2 hmK) fun n hn ↦
      X_pow_dvd_one_sub_C_mul_X_pow_sub_one hN c x
        (by rcases Finset.mem_sdiff.mp hn with ⟨_, hn⟩
            simpa [Finset.mem_range, not_lt] using hn)).symm

/-- Splitting off the first `k` factors of `shiftedQPochhammerSeries N c x` for `0 < N`. -/
theorem shiftedQPochhammerSeries_eq_prod_range_mul {N : ℕ} (hN : 0 < N) (c k : ℕ) (x : R) :
    shiftedQPochhammerSeries N c x =
      (∏ n ∈ Finset.range k, (1 - PowerSeries.C x * PowerSeries.X ^ (N * n + c))) *
        shiftedQPochhammerSeries N (N * k + c) x := by
  let : TopologicalSpace R := ⊥
  have : DiscreteTopology R := ⟨rfl⟩
  open scoped PowerSeries.WithPiTopology in
  have hshift : HasProd (fun n : ℕ ↦ 1 - PowerSeries.C x * PowerSeries.X ^ (N * (n + k) + c))
      (shiftedQPochhammerSeries N (N * k + c) x) := by
    convert hasProd_shiftedQPochhammerSeries hN (N * k + c) x using 2 with n
    ring_nf
  exact (hasProd_shiftedQPochhammerSeries hN c x).unique hshift.prod_range_mul

/-- **Shift recurrence for `shiftedQPochhammerSeries`.** For `0 < N`, splitting off the `n = 0`
factor gives
`shiftedQPochhammerSeries N c x = (1 - C x * X ^ c) * shiftedQPochhammerSeries N (N + c) x`. -/
theorem shiftedQPochhammerSeries_eq_one_sub_mul {N : ℕ} (hN : 0 < N) (c : ℕ) (x : R) :
    shiftedQPochhammerSeries N c x =
      (1 - PowerSeries.C x * PowerSeries.X ^ c) * shiftedQPochhammerSeries N (N + c) x := by
  simpa using shiftedQPochhammerSeries_eq_prod_range_mul hN c 1 x

end TauCeti
