/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.LaurentSeries.Convergence
import TauCeti.RingTheory.LaurentSeries.Basic
import TauCeti.RingTheory.PowerSeries.Hensel

/-!
# Automatic continuity of homomorphisms between Laurent series fields

Let `K` and `L` be fields. Every ring homomorphism `φ : K⸨X⸩ → L⸨X⸩` maps `K⟦X⟧` to `L⟦X⟧`, without
any condition on the images of `K` and of `X`. For a power series `g` with constant coefficient `1`
is an `n`-th power for every `n` which is invertible in `K`, by Hensel's lemma, so the order of
`φ g` is divisible by all these `n` and is therefore `0`. If some `φ f`, with `f` a power series,
had negative order, then `φ (1 + X f ^ j)` would have negative order for large `j`.

If moreover `φ X` has positive order, then `φ` maps `X ^ n K⟦X⟧` to `X ^ n L⟦X⟧`, so it is
continuous.

## Main results

* `TauCeti.LaurentSeries.zero_le_orderTop_map_coe`: a homomorphism maps power series to power
  series.
* `TauCeti.LaurentSeries.continuous_of_zero_lt_orderTop_map_X`: a homomorphism for which `φ X` has
  positive order is continuous.
-/

public section

open Filter
open scoped LaurentSeries PowerSeries Topology

namespace TauCeti.LaurentSeries

variable {K L : Type*} [Field K]

/-- Every homomorphism from the Laurent series over a field to those over a domain maps power series
to series without negative powers of `X`. -/
theorem zero_le_orderTop_map_coe [CommRing L] [IsDomain L] (φ : K⸨X⸩ →+* L⸨X⸩) (g : K⟦X⟧) :
    0 ≤ (φ (g : K⸨X⸩)).orderTop := by
  by_contra! hneg
  have hg0 : φ (g : K⸨X⸩) ≠ 0 := fun h ↦ by simp [h] at hneg
  have hX0 : φ (HahnSeries.single 1 1) ≠ 0 := by simp
  rw [← HahnSeries.order_eq_orderTop_of_ne_zero hg0] at hneg
  norm_cast at hneg
  set a := (φ (g : K⸨X⸩)).order
  set m := (φ (HahnSeries.single 1 1)).order
  -- the order of the image of `1 + y`, for `y = X g ^ j`, is negative
  obtain ⟨j, hj⟩ : ∃ j : ℕ, m + j * a < 0 := ⟨m.toNat + 1, by
    push_cast
    nlinarith [m.self_le_toNat, Int.natCast_nonneg m.toNat]⟩
  let y : K⟦X⟧ := PowerSeries.X * g ^ j
  have hy : φ (y : K⸨X⸩) = φ (HahnSeries.single 1 1) * φ g ^ j := by simp [y]
  have hord : (1 + φ (y : K⸨X⸩)).order = m + j * a := by
    have hy0 : φ (y : K⸨X⸩) ≠ 0 := hy ▸ mul_ne_zero hX0 (pow_ne_zero _ hg0)
    have hyo : (φ (y : K⸨X⸩)).order = m + j * a := by
      rw [hy, HahnSeries.order_mul hX0 (pow_ne_zero _ hg0), HahnSeries.order_pow, nsmul_eq_mul]
    have h : (1 + φ (y : K⸨X⸩)).orderTop = (m + j * a : ℤ) := by
      rw [HahnSeries.orderTop_add_eq_right, ← HahnSeries.order_eq_orderTop_of_ne_zero hy0, hyo]
      rw [← HahnSeries.order_eq_orderTop_of_ne_zero hy0, hyo, HahnSeries.orderTop_one]
      exact_mod_cast hj
    exact WithTop.coe_injective ((HahnSeries.order_eq_orderTop_of_ne_zero fun h0 ↦ by
      rw [h0, HahnSeries.orderTop_zero] at h
      exact WithTop.top_ne_coe h).trans h)
  -- but `1 + y` is an `n`-th power for some `n` larger than its absolute value
  obtain ⟨n, hn, hnK⟩ : ∃ n : ℕ, (m + j * a).natAbs < n ∧ (n : K) ≠ 0 := by
    by_cases h : (((m + j * a).natAbs + 1 : ℕ) : K) = 0
    · refine ⟨(m + j * a).natAbs + 1 + 1, by omega, ?_⟩
      rw [Nat.cast_succ, h, zero_add]
      exact one_ne_zero
    · exact ⟨_, Nat.lt_succ_self _, h⟩
  obtain ⟨v, hv, -⟩ := PowerSeries.exists_pow_eq_of_constantCoeff_eq_pow hnK (u := 1 + y) (c := 1)
    one_ne_zero (by simp [y])
  have hvy : φ (v : K⸨X⸩) ^ n = 1 + φ (y : K⸨X⸩) := by
    rw [← map_pow, ← map_pow, hv]
    simp only [map_add, map_one]
  have hdvd : (n : ℤ) ∣ m + j * a := ⟨(φ (v : K⸨X⸩)).order, by
    rw [← hord, ← hvy, HahnSeries.order_pow, nsmul_eq_mul]⟩
  exact hj.ne (Int.eq_zero_of_abs_lt_dvd hdvd (by rw [Int.abs_eq_natAbs]; exact_mod_cast hn))

/-- **Automatic continuity.** A homomorphism of Laurent series fields for which `φ X` has positive
order is continuous. -/
theorem continuous_of_zero_lt_orderTop_map_X [Field L] {φ : K⸨X⸩ →+* L⸨X⸩}
    (hX : 0 < (φ (HahnSeries.single 1 1)).orderTop) : Continuous φ := by
  refine continuous_iff_continuousAt.mpr fun f ↦ ?_
  refine (tendsto_laurentSeries_iff_orderTop_sub _ _).mpr fun D ↦ ?_
  filter_upwards [(tendsto_laurentSeries_iff_orderTop_sub id f).mp tendsto_id D.toNat] with g hg
  -- `g - f` is the product of `X ^ D` with a power series `h`
  obtain ⟨h, hh⟩ : ∃ h : K⟦X⟧, (HahnSeries.single 1 1 : K⸨X⸩) ^ D.toNat * h = g - f := by
    obtain ⟨h, hh⟩ := (mem_range_ofPowerSeries_iff (f := HahnSeries.single (-(D.toNat : ℤ)) 1 *
      (g - f))).mpr fun n hn ↦ by
        rw [HahnSeries.coeff_single_mul, one_mul]
        exact HahnSeries.coeff_eq_zero_of_lt_orderTop (hg.trans_lt' (by norm_cast; omega))
    exact ⟨h, by simp [hh, ← mul_assoc]⟩
  have h1 : ((D.toNat : ℤ) : WithTop ℤ) ≤ (φ (HahnSeries.single 1 1) ^ D.toNat).orderTop := by
    have hX0 : φ (HahnSeries.single 1 1) ≠ 0 := by simp
    rw [← HahnSeries.order_eq_orderTop_of_ne_zero hX0] at hX
    rw [← HahnSeries.order_eq_orderTop_of_ne_zero (pow_ne_zero _ hX0), HahnSeries.order_pow]
    norm_cast at hX ⊢
    exact le_mul_of_one_le_right (Int.natCast_nonneg _) hX
  rw [← map_sub, ← hh, map_mul, map_pow]
  calc ((D : ℤ) : WithTop ℤ) ≤ ((D.toNat : ℤ) : WithTop ℤ) := by exact_mod_cast D.self_le_toNat
    _ ≤ (φ (HahnSeries.single 1 1) ^ D.toNat).orderTop + (φ (h : K⸨X⸩)).orderTop :=
      le_add_of_le_of_nonneg h1 (zero_le_orderTop_map_coe φ h)
    _ ≤ _ := HahnSeries.orderTop_add_le_mul

end TauCeti.LaurentSeries
