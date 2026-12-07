/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.HahnSeries.Twist
public import TauCeti.RingTheory.LaurentSeries.Ramified

/-!
# Rescaling formal Laurent series

For a unit `a` of a commutative semiring `R`, the substitution `f (X) ↦ f (a X)` is an
`R`-algebra automorphism of `R⸨X⸩`. It multiplies the coefficient of `Xⁿ` by the unit `a ^ n`,
for every integer `n`, and extends `PowerSeries.rescale` on power series. When nonzero
coefficients can be cancelled and `a` has infinite order, a fixed series vanishes outside degree
zero.

The construction is the twist `HahnSeries.twistEquiv` by the character `n ↦ a ^ n`.
This makes rescaling available without a fraction field or a field of coefficients.

Rescaling an expanded series `f (X ^ d)` by `a` is expansion of the series rescaled by
`a ^ d`. Consequently, rescaling by a `d`-th root of unity fixes every expanded series.

## Main definitions

* `TauCeti.LaurentSeries.rescale`: rescaling by units, as a homomorphism to the algebra
  automorphisms of `R⸨X⸩`.

## Main results

* `TauCeti.LaurentSeries.coeff_rescale`: rescaling multiplies coefficients by powers of `a`.
* `TauCeti.LaurentSeries.rescale_eq_self_iff_mem_range_C`: under multiplicative cancellation,
  the fixed series for an infinite-order unit are exactly the constants.
* `TauCeti.LaurentSeries.rescale_single`: rescaling a monomial.
* `TauCeti.LaurentSeries.orderTop_rescale` and `TauCeti.LaurentSeries.leadingCoeff_rescale`:
  rescaling preserves the order and multiplies the leading coefficient by `a` to the power of the
  order.
* `TauCeti.LaurentSeries.rescale_coe`: compatibility with rescaling power series.
* `TauCeti.LaurentSeries.rescale_expand`: compatibility with exponent expansion `X ↦ X ^ d`.
* `TauCeti.LaurentSeries.rescale_expand_of_pow_eq_one`: rescaling by a `d`-th root of unity
  fixes the image of expansion by `d`.
-/

public section

open scoped LaurentSeries PowerSeries WithZero
open HahnSeries LaurentSeries

namespace TauCeti.LaurentSeries

variable {R : Type*} [CommSemiring R]

/-- The rescaling `f (X) ↦ f (a X)` of Laurent series by a unit `a`, as an `R`-algebra
automorphism. It multiplies the coefficient of `Xⁿ` by `a ^ n`, and the automorphisms for `a`
and `b` compose to the one for `a * b`. -/
noncomputable def rescale : Rˣ →* (R⸨X⸩ ≃ₐ[R] R⸨X⸩) where
  toFun a := twistEquiv (zpowersHom Rˣ a)
  map_one' := AlgEquiv.ext fun f ↦ by
    ext n
    simp
  map_mul' a b := AlgEquiv.ext fun f ↦ by
    ext n
    simp [mul_zpow, mul_assoc]

/-- Rescaling by `a` multiplies the coefficient of `Xⁿ` by `a ^ n`. -/
@[simp]
theorem coeff_rescale (a : Rˣ) (f : R⸨X⸩) (n : ℤ) :
    (rescale a f).coeff n = ↑(a ^ n) * f.coeff n := by
  simp [rescale]

/-- Rescaling sends the monomial `c Xⁿ` to `a ^ n c Xⁿ`. -/
@[simp]
theorem rescale_single (a : Rˣ) (n : ℤ) (c : R) :
    rescale a (single n c) = single n (↑(a ^ n) * c) := by
  ext m
  rcases eq_or_ne m n with rfl | h
  · simp
  · simp [coeff_single_of_ne h]

/-- On power series, rescaling Laurent series is `PowerSeries.rescale`. -/
@[simp]
theorem rescale_coe (a : Rˣ) (f : R⟦X⟧) :
    rescale a (f : R⸨X⸩) = ((PowerSeries.rescale (a : R) f : R⟦X⟧) : R⸨X⸩) := by
  ext n
  rw [coeff_rescale, PowerSeries.coeff_coe, PowerSeries.coeff_coe]
  split_ifs with hn
  · simp
  · rw [PowerSeries.coeff_rescale, ← Units.val_pow_eq_pow_val,
      ← zpow_natCast, Int.natAbs_of_nonneg (not_lt.mp hn)]

/-- When nonzero coefficients can be cancelled, the Laurent series fixed by an
infinite-order rescaling are exactly the constants. -/
theorem rescale_eq_self_iff_mem_range_C {A : Type*} [CommSemiring A] [IsCancelMulZero A]
    {q : Aˣ} (hq : ¬ IsOfFinOrder q) (f : A⸨X⸩) :
    rescale q f = f ↔ f ∈ Set.range HahnSeries.C := by
  constructor
  · intro hf
    refine ⟨f.coeff 0, HahnSeries.ext (funext fun n ↦ ?_)⟩
    rw [HahnSeries.C_apply]
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    rw [coeff_single_of_ne hn]
    by_contra! h
    have hc := congrArg (fun g : A⸨X⸩ ↦ g.coeff n) hf
    simp only [coeff_rescale] at hc
    have hpow : q ^ n = 1 := Units.ext ((mul_eq_right₀ (Ne.symm h)).mp hc)
    exact hn (injective_zpow_iff_not_isOfFinOrder.mpr hq (hpow.trans (zpow_zero q).symm))
  · rintro ⟨a, rfl⟩
    simp [HahnSeries.C_apply]

/-- Rescaling by a unit does not change which coefficients vanish. -/
@[simp]
theorem support_rescale (a : Rˣ) (f : R⸨X⸩) : (rescale a f).support = f.support := by
  ext n
  simp [Units.mul_right_eq_zero]

/-- Rescaling by a unit preserves the order. -/
@[simp]
theorem orderTop_rescale (a : Rˣ) (f : R⸨X⸩) : (rescale a f).orderTop = f.orderTop := by
  rcases eq_or_ne f 0 with rfl | hf
  · rw [map_zero]
  rw [orderTop_of_ne_zero hf,
    orderTop_of_ne_zero ((map_ne_zero_iff _ (rescale a).injective).mpr hf)]
  simp only [support_rescale]

/-- Rescaling by a unit preserves the order. -/
@[simp]
theorem order_rescale (a : Rˣ) (f : R⸨X⸩) : (rescale a f).order = f.order := by
  rcases eq_or_ne f 0 with rfl | hf
  · rw [map_zero]
  have hf' : rescale a f ≠ 0 := (map_ne_zero_iff _ (rescale a).injective).mpr hf
  exact WithTop.coe_injective (by
    rw [order_eq_orderTop_of_ne_zero hf', order_eq_orderTop_of_ne_zero hf, orderTop_rescale])

/-- Rescaling by `a` multiplies the leading coefficient by `a` to the power of the order. -/
@[simp]
theorem leadingCoeff_rescale (a : Rˣ) (f : R⸨X⸩) :
    (rescale a f).leadingCoeff = ↑(a ^ f.order) * f.leadingCoeff := by
  rw [leadingCoeff_eq, leadingCoeff_eq, order_rescale, coeff_rescale]

/-- Rescaling an expanded series by `a` is expanding the series rescaled by `a ^ d`:
`f ((a X) ^ d) = (f (a ^ d X)) (X ^ d)`. -/
theorem rescale_expand (a : Rˣ) (d : ℕ+) (f : R⸨X⸩) :
    rescale a (expand R d f) = expand R d (rescale (a ^ (d : ℕ)) f) := by
  ext n
  rw [coeff_rescale]
  by_cases hn : (d : ℤ) ∣ n
  · obtain ⟨k, rfl⟩ := hn
    rw [coeff_expand_mul, coeff_expand_mul, coeff_rescale, zpow_mul, zpow_natCast]
  · rw [coeff_expand_of_not_dvd d f hn, coeff_expand_of_not_dvd d _ hn, mul_zero]

/-- Rescaling by a `d`-th root of unity fixes every series expanded by `X ↦ X ^ d`. -/
theorem rescale_expand_of_pow_eq_one {a : Rˣ} {d : ℕ+} (ha : a ^ (d : ℕ) = 1) (f : R⸨X⸩) :
    rescale a (expand R d f) = expand R d f := by
  rw [rescale_expand, ha, map_one, AlgEquiv.one_apply]

/-- Rescaling by a unit preserves the Laurent valuation: it does not change which coefficients
vanish. -/
@[simp]
theorem valuation_rescale {K : Type*} [Field K] (a : Kˣ) (f : K⸨X⸩) :
    Valued.v (rescale a f) = (Valued.v f : ℤᵐ⁰) := by
  apply eq_of_forall_ge_iff
  intro γ
  rcases eq_or_ne γ 0 with rfl | hγ
  · simp
  · simp [valuation_le_iff_coeff_lt_log_eq_zero K hγ, zpow_ne_zero]

/-- Distinct units give distinct formal rescalings on Laurent series. -/
theorem rescale_injective : Function.Injective (rescale (R := R)) := by
  intro a b h
  have h1 := congrArg (fun e ↦ (e (HahnSeries.single (1 : ℤ) (1 : R))).coeff 1) h
  simp only [coeff_rescale, zpow_one, HahnSeries.coeff_single_same, mul_one] at h1
  exact Units.ext h1

/-- Formal rescaling has finite order as an automorphism iff the parameter unit has finite
order. -/
@[simp]
theorem isOfFinOrder_rescale_iff (a : Rˣ) :
    IsOfFinOrder (rescale (R := R) a) ↔ IsOfFinOrder a :=
  rescale_injective.isOfFinOrder_iff

end TauCeti.LaurentSeries
