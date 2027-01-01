/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IsSepClosed
public import TauCeti.Algebra.Group.PowerClassGroup.Int
public import TauCeti.RingTheory.LaurentSeries.Basic
import TauCeti.RingTheory.PowerSeries.Hensel

/-!
# Power classes of Laurent series over a separably closed field

Let `K` be a separably closed field and `n` a natural number that is nonzero in `K`. By Hensel's
lemma every unit of `K⟦X⟧` is an `n`-th power, so a unit of `K⸨X⸩` is an `n`-th power exactly when
its order is divisible by `n`. Hence the order induces an isomorphism `K⸨X⸩ˣ/(K⸨X⸩ˣ)ⁿ ≃* ℤ/n`, and
the class of `X` is a generator.

## Main definitions

* `TauCeti.LaurentSeries.powerClassEquivZMod`: the isomorphism `K⸨X⸩ˣ/(K⸨X⸩ˣ)ⁿ ≃* ℤ/n`.

## Main results

* `TauCeti.LaurentSeries.mem_powerSubgroup_iff_dvd_order`: a unit of `K⸨X⸩` is an `n`-th power
  exactly when `n` divides its order.

## References

* J.-P. Serre, *Local Fields*, Chapter IV, §2, Proposition 8.
-/

public section

open scoped LaurentSeries PowerSeries

namespace TauCeti.LaurentSeries

open RootsOfUnityGroup

variable {K : Type*} [Field K] [IsSepClosed K] {n : ℕ}

/-- **The `n`-th powers in `K⸨X⸩`.** If `K` is separably closed and `n` is nonzero in `K`, a unit
of `K⸨X⸩` is an `n`-th power exactly when `n` divides its order. -/
theorem mem_powerSubgroup_iff_dvd_order (hn : (n : K) ≠ 0) {u : K⸨X⸩ˣ} :
    u ∈ powerSubgroup K⸨X⸩ˣ n ↔ (n : ℤ) ∣ (u : K⸨X⸩).order := by
  rw [mem_powerSubgroup_iff]
  constructor
  · rintro ⟨v, rfl⟩
    have h := congrArg Multiplicative.toAdd (map_pow (unitOrderHom K) v n)
    simp only [unitOrderHom_apply, toAdd_ofAdd, toAdd_pow, nsmul_eq_mul] at h
    exact ⟨_, h⟩
  · rintro ⟨m, hm⟩
    obtain ⟨v, hv⟩ := exists_eq_unitX_zpow_mul u
    obtain ⟨w, hw⟩ := PowerSeries.exists_pow_eq_of_isUnit hn v.isUnit
    have hn0 : n ≠ 0 := by rintro rfl; exact hn Nat.cast_zero
    obtain ⟨w, rfl⟩ := (isUnit_pow_iff hn0).1 (hw ▸ v.isUnit)
    refine ⟨unitX ^ m * Units.map (HahnSeries.ofPowerSeries ℤ K : K⟦X⟧ →* K⸨X⸩) w, ?_⟩
    rw [hv, hm, mul_pow, ← map_pow, Units.ext (by simpa using hw : ((w ^ n : K⟦X⟧ˣ) : K⟦X⟧) = v),
      ← zpow_natCast, ← zpow_mul, mul_comm m]

/-- **The `n`-th power classes of `K⸨X⸩`.** If `K` is separably closed and `n` is nonzero in `K`,
the order modulo `n` is an isomorphism `K⸨X⸩ˣ/(K⸨X⸩ˣ)ⁿ ≃* ℤ/n`. -/
noncomputable def powerClassEquivZMod (hn : (n : K) ≠ 0) :
    powerClassQuotient K⸨X⸩ˣ n ≃* Multiplicative (ZMod n) :=
  QuotientGroup.liftEquiv _ (φ := (toMultiplicativeZMod n).comp (unitOrderHom K))
    ((toMultiplicativeZMod_surjective n).comp fun m ↦
      ⟨unitX ^ m.toAdd, unitOrderHom_unitX_zpow m.toAdd⟩)
    (Subgroup.ext fun _ ↦ (mem_powerSubgroup_iff_dvd_order hn).trans <| by
      simp [toMultiplicativeZMod_ofAdd, ZMod.intCast_zmod_eq_zero_iff_dvd])

/-- The isomorphism `powerClassEquivZMod` sends the class of a unit to its order modulo `n`. -/
@[simp]
theorem powerClassEquivZMod_mk (hn : (n : K) ≠ 0) (u : K⸨X⸩ˣ) :
    powerClassEquivZMod hn (QuotientGroup.mk u) = .ofAdd ((u : K⸨X⸩).order : ZMod n) := by
  rw [powerClassEquivZMod, QuotientGroup.liftEquiv_mk, MonoidHom.comp_apply, unitOrderHom_apply,
    toMultiplicativeZMod_ofAdd]

/-- The class of `m` modulo `n` corresponds to the class of `X ^ m`. In particular the class of `X`
generates the `n`-th power classes. -/
@[simp]
theorem powerClassEquivZMod_symm_ofAdd_intCast (hn : (n : K) ≠ 0) (m : ℤ) :
    (powerClassEquivZMod hn).symm (.ofAdd (m : ZMod n)) = QuotientGroup.mk (unitX ^ m) := by
  rw [MulEquiv.symm_apply_eq, powerClassEquivZMod_mk, val_unitX_zpow,
    HahnSeries.order_single one_ne_zero]

end TauCeti.LaurentSeries
