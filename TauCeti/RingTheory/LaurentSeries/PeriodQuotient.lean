/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.RingTheory.Coprime.Basic
public import Mathlib.RingTheory.LaurentSeries
public import Mathlib.RingTheory.RootsOfUnity.Basic
import TauCeti.RingTheory.HahnSeries.Inverse
import TauCeti.RingTheory.LaurentSeries.IntegrallyClosed

/-!
# Torsion in the multiplicative period quotient of a Laurent series field

Let `q` be a unit of `K⸨X⸩`. If its order is relatively prime to `n`, every class killed by `n` in
`K⸨X⸩ˣ / q^ℤ` is represented by a unique `n`-th root of unity in the coefficient field. In
particular this holds at every positive index for a uniformizer.

The equality `u^n = q^a` implies `n ∣ a` by taking orders. Dividing `u` by the appropriate power
of `q` gives a Laurent series whose `n`-th power is one. We use
`TauCeti.LaurentSeries.exists_rootsOfUnity_algebraMap_eq` to descend it to `K`.
-/

public section

open scoped LaurentSeries

namespace TauCeti.LaurentSeries

variable {K : Type*} [Field K]

/-- Map a constant unit to its class modulo the integral powers of the period. -/
noncomputable def periodQuotientConstants (q : K⸨X⸩ˣ) : Kˣ →* K⸨X⸩ˣ ⧸ Subgroup.zpowers q :=
  (QuotientGroup.mk' _).comp (Units.map (algebraMap K K⸨X⸩ : K →* K⸨X⸩))

/-- Constants inject into the period quotient when the period has nonzero order. -/
theorem periodQuotientConstants_injective (q : K⸨X⸩ˣ) (hq : (q : K⸨X⸩).order ≠ 0) :
    Function.Injective (periodQuotientConstants q) := by
  apply (injective_iff_map_eq_one _).mpr
  intro c hc
  obtain ⟨a, ha⟩ := Subgroup.mem_zpowers_iff.mp ((QuotientGroup.eq_one_iff _).mp hc)
  have hpow := congrArg (fun w : K⸨X⸩ˣ ↦ (w : K⸨X⸩)) ha
  change (↑(q ^ a) : K⸨X⸩) = algebraMap K K⸨X⸩ (c : K) at hpow
  rw [Units.val_zpow_eq_zpow_val] at hpow
  have hord := congrArg HahnSeries.order hpow
  rw [_root_.LaurentSeries.algebraMap_apply, HahnSeries.order_zpow, HahnSeries.order_C,
    zsmul_eq_mul, Int.cast_id] at hord
  obtain rfl := (mul_eq_zero.mp hord).resolve_right hq
  exact Units.ext ((algebraMap K K⸨X⸩).injective (by simpa using hpow.symm))

private theorem exists_const_mul_zpow_of_mk_pow_eq_one (q u : K⸨X⸩ˣ) (n : ℕ+)
    (hq : IsCoprime (n : ℤ) (q : K⸨X⸩).order)
    (hx : (QuotientGroup.mk u : K⸨X⸩ˣ ⧸ Subgroup.zpowers q) ^ (n : ℕ) = 1) :
    ∃ (ζ : rootsOfUnity n K) (b : ℤ),
      (u : K⸨X⸩) = algebraMap K K⸨X⸩ (ζ : Kˣ) * (q : K⸨X⸩) ^ b := by
  rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff, Subgroup.mem_zpowers_iff] at hx
  obtain ⟨a, ha⟩ := hx
  have hpow := congrArg (fun w : K⸨X⸩ˣ ↦ (w : K⸨X⸩)) ha
  simp only [Units.val_zpow_eq_zpow_val, Units.val_pow_eq_pow_val] at hpow
  have hord := congrArg HahnSeries.order hpow
  simp only [HahnSeries.order_zpow, HahnSeries.order_pow, zsmul_eq_mul, nsmul_eq_mul,
    Int.cast_id] at hord
  -- Comparing orders shows that the exponent of the period is divisible by the torsion index.
  obtain ⟨b, rfl⟩ := hq.dvd_of_dvd_mul_right ⟨_, hord⟩
  have hn : ((u : K⸨X⸩) / (q : K⸨X⸩) ^ b) ^ (n : ℕ) = 1 := by
    rw [div_pow, ← zpow_natCast ((q : K⸨X⸩) ^ b), ← zpow_mul, mul_comm b, hpow]
    exact div_self (pow_ne_zero _ u.ne_zero)
  -- Dividing out that power of the period leaves a root of unity in the Laurent series field.
  obtain ⟨ζ, hζ⟩ := exists_rootsOfUnity_algebraMap_eq hn
  exact ⟨ζ, b, ((eq_div_iff (zpow_ne_zero _ q.ne_zero)).mp hζ).symm⟩

/-- If the order of the period is relatively prime to the torsion index, every torsion class has
a unique representative that is a constant root of unity. -/
theorem pow_eq_one_iff_existsUnique_periodQuotientConstants
    (q : K⸨X⸩ˣ) (n : ℕ+) (hq : IsCoprime (n : ℤ) (q : K⸨X⸩).order)
    (x : K⸨X⸩ˣ ⧸ Subgroup.zpowers q) : x ^ (n : ℕ) = 1 ↔
      ∃! ζ : rootsOfUnity n K, periodQuotientConstants q (ζ : Kˣ) = x := by
  constructor
  · obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective x
    intro hx
    obtain ⟨ζ, b, hζ⟩ := exists_const_mul_zpow_of_mk_pow_eq_one q u n hq hx
    let c := Units.map (algebraMap K K⸨X⸩ : K →* K⸨X⸩) (ζ : Kˣ)
    have hu : c * q ^ b = u := Units.ext (by simpa [c] using hζ.symm)
    have hc : periodQuotientConstants q (ζ : Kˣ) = QuotientGroup.mk u :=
      (QuotientGroup.mk'_eq_mk' (Subgroup.zpowers q)).mpr
        ⟨_, Subgroup.zpow_mem _ (Subgroup.mem_zpowers q) _, hu⟩
    refine ⟨ζ, hc, fun η hη ↦ Subtype.ext ?_⟩
    by_cases h : (q : K⸨X⸩).order = 0
    · have hone : (n : ℕ) = 1 := by
        simpa [h, isCoprime_zero_right, Int.isUnit_iff_natAbs_eq] using hq
      have hz (r : rootsOfUnity n K) : (r : Kˣ) = 1 := by
        simpa [hone] using (mem_rootsOfUnity _ _).mp r.property
      exact (hz η).trans (hz ζ).symm
    · exact periodQuotientConstants_injective q h (hη.trans hc.symm)
  · rintro ⟨ζ, rfl, -⟩
    rw [← map_pow, (mem_rootsOfUnity _ _).mp ζ.property, map_one]

end TauCeti.LaurentSeries
