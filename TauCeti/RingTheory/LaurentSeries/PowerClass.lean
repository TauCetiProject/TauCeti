/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Group.PowerClassGroup.Int
public import TauCeti.RingTheory.LaurentSeries.Basic
import TauCeti.RingTheory.PowerSeries.Hensel

/-!
# Power classes of Laurent series

Let `K` be a field and `n` a natural number that is nonzero in `K`, such that every element of `K`
is an `n`-th power. This holds for every such `n` if `K` is separably closed
(`IsSepClosed.exists_pow_nat_eq`), and for `n` odd if `K = ℝ`. By Hensel's lemma every unit of
`K⟦X⟧` is an `n`-th power, so a unit of `K⸨X⸩` is an `n`-th power exactly when its order is
divisible by `n`. Hence the order induces an isomorphism `K⸨X⸩ˣ/(K⸨X⸩ˣ)ⁿ ≃* ℤ/n`, and
the class of `X` is a generator.

## Main definitions

* `TauCeti.LaurentSeries.powerClassEquivZMod`: the isomorphism `K⸨X⸩ˣ/(K⸨X⸩ˣ)ⁿ ≃* ℤ/n`.

## Main results

* `TauCeti.LaurentSeries.mem_powerSubgroup_iff_dvd_order`: a unit of `K⸨X⸩` is an `n`-th power
  exactly when `n` divides its order.
* `TauCeti.LaurentSeries.powerClassEquivZMod_symm_ofAdd_one`: the class of `X` corresponds to the
  generator `1` of `ℤ/n`.

## References

* J.-P. Serre, *Local Fields*, Chapter IV, §2, Proposition 8.
-/

public section

open scoped LaurentSeries PowerSeries

namespace TauCeti.LaurentSeries

open RootsOfUnityGroup

variable {K : Type*} [Field K] {n : ℕ}

/-- **The `n`-th powers in `K⸨X⸩`.** If `n` is nonzero in `K` and every element of `K` is an `n`-th
power, a unit of `K⸨X⸩` is an `n`-th power exactly when `n` divides its order. -/
theorem mem_powerSubgroup_iff_dvd_order (hpow : Function.Surjective fun a : K ↦ a ^ n)
    (hn : (n : K) ≠ 0) {u : K⸨X⸩ˣ} :
    u ∈ powerSubgroup K⸨X⸩ˣ n ↔ (n : ℤ) ∣ (u : K⸨X⸩).order := by
  rw [← ker_powerClassHom, MonoidHom.mem_ker, Units.powerClassHom_eq_one_iff_exists_pow]
  constructor
  · rintro ⟨z, hz⟩
    exact ⟨z.order, by rw [← hz, HahnSeries.order_pow, nsmul_eq_mul]⟩
  · rintro ⟨m, hm⟩
    obtain ⟨v, hv⟩ := exists_eq_unitX_zpow_mul u
    obtain ⟨c, hc⟩ := hpow (PowerSeries.constantCoeff v)
    have hc0 : c ≠ 0 := by
      rintro rfl
      exact (PowerSeries.isUnit_iff_constantCoeff.1 v.isUnit).ne_zero
        (hc.symm.trans (zero_pow fun h ↦ hn (by rw [h, Nat.cast_zero])))
    obtain ⟨w, hw, -⟩ := PowerSeries.exists_pow_eq_of_constantCoeff_eq_pow hn hc0 hc.symm
    refine ⟨HahnSeries.single m 1 * (w : K⸨X⸩), ?_⟩
    rw [hv, hm, mul_pow, HahnSeries.single_pow, one_pow, ← PowerSeries.coe_pow, hw, nsmul_eq_mul,
      Units.val_mul, val_unitX_zpow, Units.coe_map, MonoidHom.coe_ofClass]

/-- **The `n`-th power classes of `K⸨X⸩`.** If `n` is nonzero in `K` and every element of `K` is
an `n`-th power, the order modulo `n` is an isomorphism `K⸨X⸩ˣ/(K⸨X⸩ˣ)ⁿ ≃* ℤ/n`. -/
noncomputable def powerClassEquivZMod (hpow : Function.Surjective fun a : K ↦ a ^ n)
    (hn : (n : K) ≠ 0) :
    powerClassQuotient K⸨X⸩ˣ n ≃* Multiplicative (ZMod n) :=
  QuotientGroup.liftEquiv _ (φ := (toMultiplicativeZMod n).comp (unitOrderHom K))
    ((toMultiplicativeZMod_surjective n).comp fun m ↦
      ⟨unitX ^ m.toAdd, unitOrderHom_unitX_zpow m.toAdd⟩)
    (Subgroup.ext fun _ ↦ (mem_powerSubgroup_iff_dvd_order hpow hn).trans <| by
      simp [toMultiplicativeZMod_ofAdd, ZMod.intCast_zmod_eq_zero_iff_dvd])

/-- The isomorphism `powerClassEquivZMod` sends the class of a unit to its order modulo `n`. -/
@[simp]
theorem powerClassEquivZMod_mk (hpow : Function.Surjective fun a : K ↦ a ^ n)
    (hn : (n : K) ≠ 0) (u : K⸨X⸩ˣ) :
    powerClassEquivZMod hpow hn (QuotientGroup.mk u) = .ofAdd ((u : K⸨X⸩).order : ZMod n) := by
  rw [powerClassEquivZMod, QuotientGroup.liftEquiv_mk, MonoidHom.comp_apply, unitOrderHom_apply,
    toMultiplicativeZMod_ofAdd]

/-- The class of `m` modulo `n` corresponds to the class of `X ^ m`. -/
@[simp]
theorem powerClassEquivZMod_symm_ofAdd_intCast (hpow : Function.Surjective fun a : K ↦ a ^ n)
    (hn : (n : K) ≠ 0) (m : ℤ) :
    (powerClassEquivZMod hpow hn).symm (.ofAdd (m : ZMod n)) = QuotientGroup.mk (unitX ^ m) := by
  rw [MulEquiv.symm_apply_eq, powerClassEquivZMod_mk, val_unitX_zpow,
    HahnSeries.order_single one_ne_zero]

/-- The class of `X` corresponds to the generator `1` of `ℤ/n`, so it generates the `n`-th power
classes. -/
@[simp]
theorem powerClassEquivZMod_symm_ofAdd_one (hpow : Function.Surjective fun a : K ↦ a ^ n)
    (hn : (n : K) ≠ 0) :
    (powerClassEquivZMod hpow hn).symm (.ofAdd 1) = QuotientGroup.mk unitX := by
  simpa using powerClassEquivZMod_symm_ofAdd_intCast hpow hn 1

end TauCeti.LaurentSeries
