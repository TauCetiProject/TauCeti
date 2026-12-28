/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.LaurentSeries.Convergence
import Mathlib.RingTheory.AdicCompletion.Completeness
import TauCeti.RingTheory.Henselian.Basic
import TauCeti.RingTheory.LaurentSeries.Basic

/-!
# Automatic continuity of homomorphisms between Laurent series fields

Let `K` be a commutative ring and `L` a domain. Every ring homomorphism `φ : K⸨X⸩ → L⸨X⸩` maps
`K⟦X⟧` to `L⟦X⟧`, without any condition on the images of `K` and of `X`. For let `f` and `y` be
power series, where `y` has no constant term. By Hensel's lemma `1 + n ^ 2 y` is an `n`-th power for
every `n`, so the order of its image is divisible by `n`. If the order `b` of `φ y` were negative,
then the image of `1 + n ^ 2 y` would have this order for all `n` which are not `0` in `L`, a
contradiction for large `n`. If `φ f` had negative order, then so would `φ (X f ^ j)` for large `j`.

If `K` and `L` are fields and `φ X` has positive order, then `φ` maps `X ^ n K⟦X⟧` to `X ^ n L⟦X⟧`,
so it is continuous.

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

variable {K L : Type*}

/-- Every homomorphism from the Laurent series over a commutative ring to those over a domain maps
power series to series without negative powers of `X`. -/
theorem zero_le_orderTop_map_coe [CommRing K] [CommRing L] [IsDomain L] (φ : K⸨X⸩ →+* L⸨X⸩)
    (g : K⟦X⟧) : 0 ≤ (φ (g : K⸨X⸩)).orderTop := by
  by_contra! hneg
  have hg0 : φ (g : K⸨X⸩) ≠ 0 := fun h ↦ by simp [h] at hneg
  have hX0 : φ (HahnSeries.single 1 1) ≠ 0 := by
    simpa using ((unitX : K⸨X⸩ˣ).isUnit.map φ).ne_zero
  rw [← HahnSeries.order_eq_orderTop_of_ne_zero hg0] at hneg
  norm_cast at hneg
  -- the image of `y = X g ^ j` has negative order `b` for large `j`
  obtain ⟨j, hj⟩ : ∃ j : ℕ, (φ (HahnSeries.single 1 1)).order + j * (φ g).order < 0 :=
    ⟨(φ (HahnSeries.single 1 1)).order.toNat + 1, by
      push_cast
      nlinarith [(φ (HahnSeries.single 1 1)).order.self_le_toNat,
        Int.natCast_nonneg (φ (HahnSeries.single 1 1)).order.toNat]⟩
  let y : K⟦X⟧ := PowerSeries.X * g ^ j
  have hy : φ (y : K⸨X⸩) = φ (HahnSeries.single 1 1) * φ g ^ j := by simp [y]
  have hy0 : φ (y : K⸨X⸩) ≠ 0 := hy ▸ mul_ne_zero hX0 (pow_ne_zero _ hg0)
  have hb : (φ (y : K⸨X⸩)).order < 0 := by
    rwa [hy, HahnSeries.order_mul hX0 (pow_ne_zero _ hg0), HahnSeries.order_pow, nsmul_eq_mul]
  set b := (φ (y : K⸨X⸩)).order with hbdef
  -- take `n` larger than the absolute value of `b`, and not zero in `L`
  obtain ⟨n, hn, hnL⟩ : ∃ n : ℕ, b.natAbs < n ∧ (n : L) ≠ 0 := by
    by_cases h : ((b.natAbs + 1 : ℕ) : L) = 0
    · refine ⟨b.natAbs + 1 + 1, by omega, ?_⟩
      rw [Nat.cast_succ, h, zero_add]
      exact one_ne_zero
    · exact ⟨_, Nat.lt_succ_self _, h⟩
  -- then `1 + n ^ 2 y` is an `n`-th power, but the order `b` of its image is not divisible by `n`
  obtain ⟨t, -, ht⟩ := HenselianRing.exists_pow_eq_one_add_sq_mul_of_mem
    (J := Ideal.span {(PowerSeries.X : K⟦X⟧)}) n (c := y)
    (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _))
  have hpow : φ ((1 + n * t : K⟦X⟧) : K⸨X⸩) ^ n = 1 + HahnSeries.C (n ^ 2 : L) * φ y := by
    rw [← map_pow, ← map_pow, ht]
    simp only [map_add, map_one, map_mul, map_pow, map_natCast]
  have hord : (1 + HahnSeries.C (n ^ 2 : L) * φ y).orderTop = (b : WithTop ℤ) := by
    have h : (HahnSeries.C (n ^ 2 : L) * φ y).orderTop = (b : WithTop ℤ) := by
      rw [HahnSeries.orderTop_mul, HahnSeries.C_apply,
        HahnSeries.orderTop_single (pow_ne_zero 2 hnL),
        ← HahnSeries.order_eq_orderTop_of_ne_zero hy0, ← hbdef]
      simp
    rw [HahnSeries.orderTop_add_eq_right, h]
    rw [h, HahnSeries.orderTop_one]
    exact_mod_cast hb
  have hdvd : (n : ℤ) ∣ b := ⟨(φ ((1 + n * t : K⟦X⟧) : K⸨X⸩)).order, by
    rw [← nsmul_eq_mul, ← HahnSeries.order_pow, hpow]
    refine (WithTop.coe_injective ((HahnSeries.order_eq_orderTop_of_ne_zero fun h0 ↦ ?_).trans
      hord)).symm
    rw [h0, HahnSeries.orderTop_zero] at hord
    exact WithTop.top_ne_coe hord⟩
  exact hb.ne (Int.eq_zero_of_abs_lt_dvd hdvd (by rw [Int.abs_eq_natAbs]; exact_mod_cast hn))

/-- **Automatic continuity.** A homomorphism of Laurent series fields for which `φ X` has positive
order is continuous. -/
theorem continuous_of_zero_lt_orderTop_map_X [Field K] [Field L] {φ : K⸨X⸩ →+* L⸨X⸩}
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
