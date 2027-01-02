/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.LaurentSeries
public import Mathlib.RingTheory.OrderOfVanishing.Noetherian
public import TauCeti.RingTheory.HahnSeries.Map
public import TauCeti.RingTheory.HahnSeries.Multiplication
public import TauCeti.RingTheory.HahnSeries.PowerSeries
public import TauCeti.RingTheory.PowerSeries.Derivative
public import TauCeti.RingTheory.PowerSeries.HasseDeriv.Basic
public import TauCeti.RingTheory.Valuation.Discrete.Basic

import TauCeti.Algebra.Group.Units.Basic
import Mathlib.RingTheory.Localization.Away.Basic

/-!
# The algebra action, derivatives, and residues of `φⁿ dφ` for Laurent series

For an `R`-algebra `A`, the `R`-algebra structure on `A⸨X⸩` is the one inherited from `A⟦X⟧`
through `HahnSeries.ofPowerSeries`, so its scalar action is multiplication by the image of a
constant power series. This is propositionally, but not definitionally, equal to the coefficientwise
action `HahnSeries.instSMul` found by default.

The scalar tower `S → A⟦X⟧ → A⸨X⸩` for any commutative semiring `S` over which `A⟦X⟧` is an
algebra (in particular `S = R` and `S = A[X]`) is imported from
`TauCeti.RingTheory.HahnSeries.PowerSeries`; the tower over `R` is what
fraction-field constructions such as `IsFractionRing.algEquivOfAlgEquiv` require to extend an
`R`-algebra equivalence with `A⟦X⟧` to one with `A⸨X⸩`. This file shows that the algebra action
of `R` on `A⸨X⸩` agrees with the coefficientwise action, and records that, over a field `K`, a
nonzero Laurent series `f ∈ K⸨X⸩` has valuation `exp (-ord f)`, since its power series part is a
unit of `K⟦X⟧`. Consequently a field embedding `K → L`, applied to every coefficient, preserves
valuations.

When `R` is a semiring without zero divisors, the order is a homomorphism `unitOrderHom` from the
units of `R⸨X⸩` to `ℤ`, written multiplicatively. Its kernel is the group of units of `R⟦X⟧`.

It also packages the variable `X` as a unit of `R⸨X⸩` over any semiring `R`, whose integer
powers are the monomials `Xⁿ`, and records as instances that the coefficientwise action of `R` and
the action of `R⟦X⟧` on `R⸨X⸩` form a scalar tower `R → R⟦X⟧ → R⸨X⸩`, and that `R⟦X⟧` acts
faithfully on `R⸨X⸩`. Over an integral domain every unit of `R⸨X⸩` is `Xⁿ v` with `n` its order
and `v` a unit power series, since the leading coefficient of a unit is a unit.

Over a domain, evaluating a polynomial `Q` at a Laurent series `x` of negative order is dominated
by the leading term: `Q(x)` has order `deg Q` times that of `x`, and leading coefficient that of
`Q` times that of `x` to the power `deg Q`. This reads off the leading coefficient of a polynomial
in a function with a pole, such as a polynomial in the modular invariant `j` at `i∞`.

This file also records the compatibility of Laurent-series differentiation with power-series
differentiation.

Finally, this file computes the residue of the formal one-form `φ ^ n * φ' dX`
for any power series `φ` over a field and every integer `n`:
it is `(φ.order.toNat : k)` for `n = -1` and `0` otherwise. For `n ≠ -1` in characteristic zero,
`φ ^ n * φ'` is the derivative of `φ ^ (n + 1) / (n + 1)`; in characteristic `p` this fails when
`p ∣ n + 1`, and the proof uses
`PowerSeries.nsmul_coeff_mul_succ_pow_succ_eq_coeff_X_mul_pow_mul_derivative` instead. By linearity
this extends to every Laurent series: a substitution `X ↦ φ` multiplies the residue of `f(X) dX`
by `φ.order.toNat`, and in particular preserves the residue when `φ.order = 1`.

## Main results

* `PowerSeries.isUnit_coe_iff_exists_dvd_X_pow` detects Laurent units among power series.
* `PowerSeries.dvd_X_pow_mul_iff_neg_le_order` and
  `PowerSeries.neg_le_order_iff_dvd_X_pow_of_mul_eq_one`
  turn a bound on the pole of a fraction or inverse into divisibility in power series.

* `TauCeti.LaurentSeries.coeff_algebraMap_mul`: multiplication by a constant of the algebra
  structure acts coefficientwise.
* `TauCeti.LaurentSeries.mem_range_ofPowerSeries_iff`: the Laurent series coming from power series
  are those with no negative exponents.
* `LaurentSeries.sub_truncLT_zero_mem_range_ofPowerSeries`: removing the polar part of a
  Laurent series leaves a power series, which is a unit if the constant coefficient is a unit
  (`LaurentSeries.exists_units_ofPowerSeries_eq_sub_truncLT_zero`).
* `TauCeti.LaurentSeries.ringHom_ext` and `TauCeti.LaurentSeries.algHom_ext`: homomorphisms out of
  `R⸨X⸩` are determined by their values on power series.
* `TauCeti.LaurentSeries.unitX` and `TauCeti.LaurentSeries.val_unitX_zpow`: the variable `X` is a
  unit of `R⸨X⸩`, whose integer powers are the monomials `Xⁿ`.
* `TauCeti.LaurentSeries.ker_unitOrderHom`: over a semiring without zero divisors, the units of
  `R⸨X⸩` of order zero are the units of `R⟦X⟧`.
  `TauCeti.LaurentSeries.unitOrderHom_unitX_zpow`: if the semiring is also nontrivial, `Xⁿ` has
  order `n`.
* `TauCeti.LaurentSeries.map_mapRingHom_unitX`, `TauCeti.LaurentSeries.mapRingHom_comp_algebraMap`:
  coefficientwise maps preserve the unit `X` and commute with `R⟦X⟧ → R⸨X⸩`.
* `TauCeti.LaurentSeries.map_mapRingHom_map_algebraMap`: the same compatibility with
  `R⟦X⟧ → R⸨X⸩` for invertible matrices.
* `TauCeti.LaurentSeries.val_unitX_mem_range_ofPowerSeries`: the variable `X` of `R⸨X⸩` is the
  image of a power series.
* `TauCeti.LaurentSeries.isUnit_powerSeriesPart_iff` and
  `TauCeti.LaurentSeries.exists_eq_unitX_zpow_mul`: the power series part of `f` is a unit exactly
  when the coefficient of the order of `f` is, and over an integral domain every unit of `R⸨X⸩`
  is `Xⁿ v` with `n` its order and `v` a unit power series.
* `TauCeti.LaurentSeries.orderTop_eval₂_C` and `TauCeti.LaurentSeries.leadingCoeff_eval₂_C`: the
  order and leading coefficient of a polynomial evaluated at a series of negative order.
* `TauCeti.laurentSeries_algebraMap_mul_eq_smul`: the algebra action agrees with the
  coefficientwise scalar action, and `TauCeti.laurentSeries_isScalarTower_algebra` transfers
  scalar towers from the coefficientwise action to the algebra action.
* `TauCeti.LaurentSeries.valuation_eq_exp_neg_order`: a nonzero Laurent series `f` has valuation
  `exp (-ord f)`; `TauCeti.LaurentSeries.valuation_coe` gives the same for a nonzero power series.
* `TauCeti.LaurentSeries.ordFrac_eq_exp_order`: the order of vanishing of a nonzero Laurent series
  along `K⟦X⟧` is its order.
* `TauCeti.LaurentSeries.valuation_mapRingHom`: applying a field embedding to the coefficients
  preserves the valuation.
* `TauCeti.LaurentSeries.isRankOneDiscrete_valued` and
  `TauCeti.LaurentSeries.isUniformizer_single_one`: the valuation is discrete of rank one, with
  uniformizer `X`.
* `PowerSeries.order_coe`, `PowerSeries.orderTop_coe` and `PowerSeries.orderTop_coe_of_ne_zero`:
  the order of a power series in `R⸨X⸩` agrees with its power series order.
* `PowerSeries.zero_le_orderTop_coe` and `PowerSeries.zero_lt_orderTop_coe_iff`: this order is
  nonnegative, and it is positive exactly when the constant coefficient vanishes.
* `PowerSeries.coe_aeval_polynomial_powerSeries`: bivariate polynomial evaluation commutes with
  coercing `R⟦X⟧` into `R⸨X⸩`.
* `PowerSeries.coe_derivative` and `PowerSeries.coe_hasseDeriv`: the derivative and the Hasse
  derivatives of Laurent series extend those of power series.
* `LaurentSeries.valuation_derivative_sub_zsmul_single_mul_le`: if `f` vanishes to order at least
  `m`, so does `f' - m X⁻¹ f`.
* `LaurentSeries.valuation_le_one_iff`: a Laurent series is integral exactly when it has no
  negative exponents.
* `PowerSeries.coeff_neg_one_coe_zpow_mul_derivative_eq_ite` and
  `PowerSeries.coeff_neg_one_coe_zpow_mul_derivative`: the residue of `φ ^ n * φ'` for a power
  series `φ` is `φ.order.toNat` if `n = -1` and `0` otherwise (in particular `1` vs `0` when
  `φ.order = 1`).
* `LaurentSeries.coeff_neg_one_map_mul_derivative_eq_nsmul` and
  `LaurentSeries.coeff_neg_one_map_mul_derivative`: for a substitution `X ↦ φ`, the residue of
  `f(φ) φ'` is `φ.order.toNat • f.coeff (-1)` (and `f.coeff (-1)` when `φ.order = 1`).

## References

* H. Stichtenoth, *Algebraic Function Fields and Codes*, 2nd ed., GTM 254, Springer, 2009,
  Section IV.2, Proposition 4.2.9.
-/

public section

open scoped LaurentSeries PowerSeries

namespace PowerSeries

open HahnSeries LaurentSeries

/-- The `WithTop ℤ`-valued order of a nonzero power series coerced to `R⸨X⸩` is
`(f.order.toNat : ℤ)`. -/
theorem orderTop_coe_of_ne_zero {R : Type*} [Semiring R] {f : R⟦X⟧} (hf : f ≠ 0) :
    (f : R⸨X⸩).orderTop = (f.order.toNat : ℤ) := by
  have hord : f.order = (f.order.toNat : ℕ∞) :=
    (ENat.natCast_toNat_eq_self.mpr (order_eq_top.not.mpr hf)).symm
  refine orderTop_eq_of_le ?_ fun g hg ↦ ?_
  · rw [mem_support, coeff_coe]
    simpa using coeff_order hf
  · rw [mem_support, coeff_coe] at hg
    split_ifs at hg with hg0
    · exact (hg rfl).elim
    · have hle : f.order.toNat ≤ g.natAbs := by
        rw [← Nat.cast_le (α := ℕ∞), ← hord]
        exact order_le g.natAbs hg
      omega

/-- The `WithTop ℤ`-valued order of a power series coerced to `R⸨X⸩` is its order, read in
`WithTop ℤ`; both are `⊤` exactly for the zero series. -/
@[simp]
theorem orderTop_coe {R : Type*} [Semiring R] (f : R⟦X⟧) :
    (f : R⸨X⸩).orderTop = f.order.map ((↑) : ℕ → ℤ) := by
  rcases eq_or_ne f 0 with rfl | hf
  · simp
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp (order_eq_top.not.mpr hf)
  rw [orderTop_coe_of_ne_zero hf, ← hn, ENat.map_natCast, ENat.toNat_natCast]

/-- The integer order of a power series coerced to `R⸨X⸩` is `(f.order.toNat : ℤ)`. -/
@[simp]
theorem order_coe {R : Type*} [Semiring R] (f : R⟦X⟧) :
    (f : R⸨X⸩).order = f.order.toNat := by
  rcases eq_or_ne f 0 with rfl | hf
  · simp
  · have hf' : (f : R⸨X⸩) ≠ 0 := (map_ne_zero_iff _ ofPowerSeries_injective).mpr hf
    exact WithTop.coe_inj.mp
      ((order_eq_orderTop_of_ne_zero hf').trans (orderTop_coe_of_ne_zero hf))

/-- The leading coefficient of a power series coerced to `R⸨X⸩` is the coefficient at its
order. -/
@[simp]
theorem leadingCoeff_coe {R : Type*} [Semiring R] (f : R⟦X⟧) :
    (f : R⸨X⸩).leadingCoeff = f.coeff f.order.toNat := by
  rw [HahnSeries.leadingCoeff_eq, order_coe, coeff_coe]
  simp

/-- A power series has nonnegative order in `R⸨X⸩`. -/
theorem zero_le_orderTop_coe {R : Type*} [Semiring R] (f : R⟦X⟧) : 0 ≤ (f : R⸨X⸩).orderTop :=
  zero_le_orderTop_iff.mpr (by simp)

/-- A power series has positive order in `R⸨X⸩` exactly when its constant coefficient vanishes. -/
theorem zero_lt_orderTop_coe_iff {R : Type*} [Semiring R] {f : R⟦X⟧} :
    0 < (f : R⸨X⸩).orderTop ↔ constantCoeff f = 0 := by
  have h0 : (f : R⸨X⸩).coeff 0 = constantCoeff f := by simp [coeff_coe]
  rw [← h0]
  exact ⟨fun h ↦ coeff_eq_zero_of_lt_orderTop h,
    fun h ↦ (zero_le_orderTop_coe f).lt_of_ne fun h' ↦ coeff_orderTop_ne h'.symm h⟩

/-- Lifting bivariate evaluation `R[X][Y] → R⟦X⟧` into `R⸨X⸩`. -/
@[simp]
theorem coe_aeval_polynomial_powerSeries {R : Type*} [CommSemiring R] (f : R⟦X⟧)
    (P : Polynomial (Polynomial R)) :
    ((Polynomial.aeval f P : R⟦X⟧) : R⸨X⸩) = Polynomial.aeval (f : R⸨X⸩) P := by
  rw [Polynomial.aeval_def, Polynomial.aeval_def, Polynomial.hom_eval₂,
    HahnSeries.ofPowerSeries_comp_algebraMap]

end PowerSeries

namespace TauCeti.LaurentSeries

variable {R : Type*} [CommSemiring R]

/-- The scalar map into Laurent series is the composite of the coefficient map and the
constant-series embedding. -/
theorem algebraMap_eq_C_comp (R A : Type*) [CommSemiring R] [CommSemiring A] [Algebra R A] :
    algebraMap R A⸨X⸩ = HahnSeries.C.comp (algebraMap R A) := by
  ext r : 1
  rw [RingHom.comp_apply, HahnSeries.algebraMap_apply', PowerSeries.algebraMap_apply,
    HahnSeries.ofPowerSeries_C]

/-- The coefficient field or ring embeds into its Laurent series as constant series. -/
theorem algebraMap_eq_C (R : Type*) [CommSemiring R] :
    algebraMap R R⸨X⸩ = HahnSeries.C := by
  rw [algebraMap_eq_C_comp, Algebra.algebraMap_self, RingHom.comp_id]

/-- Multiplying a Laurent series by a constant of the `R`-algebra structure on `R⸨X⸩` multiplies
each coefficient by that constant. -/
@[simp]
theorem coeff_algebraMap_mul (c : R) (f : R⸨X⸩) (n : ℤ) :
    (algebraMap R R⸨X⸩ c * f).coeff n = c * f.coeff n := by
  simp only [algebraMap_eq_C_comp, RingHom.comp_apply, Algebra.algebraMap_self_apply,
    HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, smul_eq_mul]

/-- A Laurent series is the image of a power series exactly when its coefficients at negative
exponents vanish. -/
theorem mem_range_ofPowerSeries_iff {R : Type*} [Semiring R] {f : R⸨X⸩} :
    f ∈ Set.range (HahnSeries.ofPowerSeries ℤ R) ↔ ∀ n < 0, f.coeff n = 0 := by
  refine ⟨?_, fun hf ↦ ⟨PowerSeries.mk fun n ↦ f.coeff n, ?_⟩⟩
  · rintro ⟨g, rfl⟩ n hn
    simp [PowerSeries.coeff_coe, hn]
  ext n
  rw [PowerSeries.coeff_coe]
  split_ifs with hn
  · exact (hf n hn).symm
  · rw [PowerSeries.coeff_mk, Int.natCast_natAbs, abs_of_nonneg (not_lt.mp hn)]

/-- Removing the polar part, the terms of negative exponent, from a Laurent series leaves a power
series. -/
theorem _root_.LaurentSeries.sub_truncLT_zero_mem_range_ofPowerSeries {R : Type*} [Ring R]
    (f : R⸨X⸩) :
    f - HahnSeries.truncLT 0 f ∈ Set.range (HahnSeries.ofPowerSeries ℤ R) :=
  mem_range_ofPowerSeries_iff.2 fun n hn ↦ by
    rw [HahnSeries.coeff_sub, HahnSeries.coeff_truncLT_of_lt hn, sub_self]

/-- If the constant coefficient of a Laurent series is a unit, then removing the polar part leaves a
unit power series. -/
theorem _root_.LaurentSeries.exists_units_ofPowerSeries_eq_sub_truncLT_zero {R : Type*} [Ring R]
    {f : R⸨X⸩} (h : IsUnit (f.coeff 0)) :
    ∃ q : R⟦X⟧ˣ, HahnSeries.ofPowerSeries ℤ R (q : R⟦X⟧) = f - HahnSeries.truncLT 0 f := by
  obtain ⟨q, hq⟩ := _root_.LaurentSeries.sub_truncLT_zero_mem_range_ofPowerSeries f
  have h0 : PowerSeries.constantCoeff q = f.coeff 0 := by
    simpa [PowerSeries.coeff_coe, HahnSeries.coeff_truncLT_of_le le_rfl] using
      congrArg (HahnSeries.coeff · 0) hq
  exact ⟨(PowerSeries.isUnit_iff_constantCoeff.2 (h0 ▸ h)).unit, hq⟩

/-- The image of the power series consists of the Laurent series of nonnegative order.
The zero series is included because its `order` is zero. -/
theorem mem_range_ofPowerSeries_iff_zero_le_order {R : Type*} [Semiring R] {f : R⸨X⸩} :
    f ∈ Set.range (HahnSeries.ofPowerSeries ℤ R) ↔ 0 ≤ f.order := by
  rw [mem_range_ofPowerSeries_iff, ← HahnSeries.zero_le_orderTop_iff,
    HahnSeries.le_orderTop_iff_forall]
  simp

/-- Ring homomorphisms out of `R⸨X⸩` that agree on power series are equal, since `R⸨X⸩` is the
localization of `R⟦X⟧` at the powers of `X`. -/
theorem ringHom_ext {R A : Type*} [CommRing R] [Semiring A] {f g : R⸨X⸩ →+* A}
    (h : ∀ p : R⟦X⟧, f p = g p) : f = g :=
  IsLocalization.ringHom_ext (Submonoid.powers (PowerSeries.X : R⟦X⟧)) (RingHom.ext h)

/-- `R`-algebra homomorphisms out of `R⸨X⸩` that agree on power series are equal. -/
theorem algHom_ext {R A : Type*} [CommRing R] [Semiring A] [Algebra R A]
    {f g : R⸨X⸩ →ₐ[R] A} (h : ∀ p : R⟦X⟧, f p = g p) : f = g :=
  AlgHom.toRingHom_injective <| ringHom_ext h

/-- Power series act on Laurent series compatibly with the coefficientwise action of `R`. -/
instance : IsScalarTower R R⟦X⟧ R⸨X⸩ where
  smul_assoc r p f := by
    rw [Algebra.smul_def (r • p) f, Algebra.smul_def p f, LaurentSeries.coe_algebraMap,
      PowerSeries.coe_smul, smul_mul_assoc]

/-- Power series embed into Laurent series. -/
instance : FaithfulSMul R⟦X⟧ R⸨X⸩ :=
  (faithfulSMul_iff_algebraMap_injective _ _).mpr HahnSeries.ofPowerSeries_injective

section UnitX

variable {R : Type*} [Semiring R]

/-- The variable `X` as a unit of `R⸨X⸩`, with inverse `X⁻¹`. -/
noncomputable def unitX : R⸨X⸩ˣ :=
  ⟨HahnSeries.single 1 1, HahnSeries.single (-1) 1, by simp [HahnSeries.single_mul_single],
    by simp [HahnSeries.single_mul_single]⟩

@[simp]
theorem val_unitX : ((unitX : R⸨X⸩ˣ) : R⸨X⸩) = HahnSeries.single 1 1 :=
  (rfl)

@[simp]
theorem val_inv_unitX : ((unitX⁻¹ : R⸨X⸩ˣ) : R⸨X⸩) = HahnSeries.single (-1) 1 :=
  (rfl)

/-- The integer powers of the unit `X` are the monomials `Xⁿ`. -/
@[simp]
theorem val_unitX_zpow (n : ℤ) :
    ((unitX ^ n : R⸨X⸩ˣ) : R⸨X⸩) = HahnSeries.single n 1 := by
  rcases n.eq_nat_or_neg with ⟨m, rfl | rfl⟩
  · simp [unitX, HahnSeries.single_pow]
  · simp [unitX, HahnSeries.single_pow, ← inv_pow]

/-- A coefficientwise map of Laurent series sends the unit `X` to the unit `X`. -/
@[simp]
theorem map_mapRingHom_unitX {S : Type*} [Semiring S] (f : R →+* S) :
    Units.map ((HahnSeries.mapRingHom f : R⸨X⸩ →+* S⸨X⸩) : R⸨X⸩ →* S⸨X⸩) unitX = unitX :=
  Units.ext (by simp)

/-- The variable `X` of `R⸨X⸩` is the image of a power series. -/
theorem val_unitX_mem_range_ofPowerSeries {R : Type*} [Ring R] :
    ((unitX : R⸨X⸩ˣ) : R⸨X⸩) ∈ (HahnSeries.ofPowerSeries ℤ R).range :=
  ⟨PowerSeries.X, by rw [HahnSeries.ofPowerSeries_X, val_unitX]⟩

/-- Over a nontrivial semiring, a power `Xⁿ` of the unit `X` is the image of a unit power series
only for `n = 0`, and then the unit power series is `1`: `Xⁿ` has its only nonzero coefficient in
degree `n`, while the image of a unit power series has no pole and a nonzero constant term. -/
theorem unitX_zpow_eq_map_ofPowerSeries_iff [Nontrivial R] {n : ℤ} {v : R⟦X⟧ˣ} :
    unitX ^ n = Units.map (HahnSeries.ofPowerSeries ℤ R : R⟦X⟧ →* R⸨X⸩) v ↔ n = 0 ∧ v = 1 := by
  refine ⟨fun h ↦ ?_, fun ⟨hn, hv⟩ ↦ by rw [hn, hv, zpow_zero, map_one]⟩
  have hc (i : ℤ) : (HahnSeries.single n (1 : R)).coeff i =
      if i < 0 then 0 else PowerSeries.coeff i.natAbs (v : R⟦X⟧) := by
    rw [← val_unitX_zpow, h, Units.coe_map, MonoidHom.coe_ofClass, PowerSeries.coeff_coe]
  have hv0 : PowerSeries.coeff 0 (v : R⟦X⟧) ≠ 0 := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply]
    exact (v.isUnit.map PowerSeries.constantCoeff).ne_zero
  have hn : n = 0 := by
    rcases lt_trichotomy n 0 with hn | hn | hn
    · simpa [hn] using hc n
    · exact hn
    · have h0 := hc 0
      simp only [HahnSeries.coeff_single_of_ne hn.ne, lt_irrefl, ite_false] at h0
      exact absurd h0.symm hv0
  subst hn
  refine ⟨rfl, Units.ext (HahnSeries.ofPowerSeries_injective (Γ := ℤ) ?_)⟩
  simpa using (congrArg Units.val h).symm

/-- Over a nontrivial semiring the integer powers of the unit `X` are distinct. -/
theorem unitX_zpow_injective [Nontrivial R] : Function.Injective (unitX ^ · : ℤ → R⸨X⸩ˣ) := by
  intro a b h
  have := (unitX_zpow_eq_map_ofPowerSeries_iff (R := R) (n := a - b) (v := 1)).1 <| by
    rw [zpow_sub, map_one, mul_inv_eq_one]
    exact h
  omega

open HahnSeries in
/-- If a multiplicative map carries `X` to `X^d v`, it carries each Laurent monomial `X^n`
to `X^(dn) v^n`. The exponents are integers and `v` can be any Laurent-series unit. -/
theorem map_single_of_subst_X_pow_mul {S : Type*} [Semiring S]
    (σ : R⸨X⸩ →* S⸨X⸩) (d : ℤ) (v : S⸨X⸩ˣ)
    (hX : σ (single 1 1) = single d 1 * (v : S⸨X⸩)) (n : ℤ) :
    σ (single n 1) = single (d * n) 1 * ((v ^ n : S⸨X⸩ˣ) : S⸨X⸩) := by
  have hunit : Units.map σ unitX = unitX ^ d * v := Units.ext <| by
    simpa only [Units.val_mul, Units.coe_map, val_unitX, val_unitX_zpow] using hX
  have hc : Commute (unitX ^ d) v := by
    apply Commute.units_val_iff.mp
    rw [val_unitX_zpow]
    exact (HahnSeries.commute_single_one (v : S⸨X⸩) d).symm
  calc
    σ (single n 1) = ↑((Units.map σ unitX) ^ n) := by
      rw [← map_zpow, Units.coe_map, val_unitX_zpow]
    _ = _ := by rw [hunit, hc.mul_zpow, ← zpow_mul, Units.val_mul, val_unitX_zpow]

end UnitX

/-- Order as a homomorphism on Laurent-series units. In particular, it sends integer powers
of units to integer multiples of their orders, even for non-field coefficients. -/
noncomputable def unitOrderHom (R : Type*) [Semiring R] [NoZeroDivisors R] :
    R⸨X⸩ˣ →* Multiplicative ℤ where
  toFun u := Multiplicative.ofAdd (u : R⸨X⸩).order
  map_one' := congrArg Multiplicative.ofAdd HahnSeries.order_one
  map_mul' u v := by
    rcases subsingleton_or_nontrivial R with h | h
    · simp [Subsingleton.elim u 1, Subsingleton.elim v 1]
    exact congrArg Multiplicative.ofAdd (HahnSeries.order_mul u.ne_zero v.ne_zero)

/-- Evaluating the order homomorphism on a Laurent-series unit. -/
@[simp] theorem unitOrderHom_apply {R : Type*} [Semiring R] [NoZeroDivisors R] (u : R⸨X⸩ˣ) :
    unitOrderHom R u = Multiplicative.ofAdd (u : R⸨X⸩).order :=
  (rfl)

/-- Over a nontrivial semiring without zero divisors, the power `Xⁿ` of the unit `X` has
order `n`. -/
theorem unitOrderHom_unitX_zpow {R : Type*} [Semiring R] [NoZeroDivisors R] [Nontrivial R]
    (n : ℤ) : unitOrderHom R (unitX ^ n) = Multiplicative.ofAdd n := by
  rw [unitOrderHom_apply, val_unitX_zpow, HahnSeries.order_single one_ne_zero]

/-- **The units of order zero.** Over a semiring without zero divisors, a unit of `R⸨X⸩` has order
zero exactly when it is the image of a unit of `R⟦X⟧`. -/
theorem ker_unitOrderHom {R : Type*} [Semiring R] [NoZeroDivisors R] :
    (unitOrderHom R).ker =
      (Units.map (HahnSeries.ofPowerSeries ℤ R : R⟦X⟧ →* R⸨X⸩)).range := by
  ext u
  constructor
  · intro hu
    have hinv := inv_mem hu
    rw [MonoidHom.mem_ker, unitOrderHom_apply, ofAdd_eq_one] at hu hinv
    exact exists_units_map_eq_of_mem_range HahnSeries.ofPowerSeries_injective
      (mem_range_ofPowerSeries_iff_zero_le_order.2 hu.ge)
      (mem_range_ofPowerSeries_iff_zero_le_order.2 hinv.ge)
  · rintro ⟨v, rfl⟩
    rcases subsingleton_or_nontrivial R with h | h
    · rw [Subsingleton.elim (Units.map (HahnSeries.ofPowerSeries ℤ R : R⟦X⟧ →* R⸨X⸩) v) 1]
      exact one_mem _
    rw [MonoidHom.mem_ker, unitOrderHom_apply, Units.coe_map, MonoidHom.coe_ofClass]
    rw [PowerSeries.order_coe, PowerSeries.order_zero_of_isUnit v.isUnit]
    simp

/-- Coefficientwise maps commute with the structure maps `R⟦X⟧ → R⸨X⸩`. -/
theorem mapRingHom_comp_algebraMap {R S : Type*} [CommSemiring R] [CommSemiring S] (f : R →+* S) :
    (HahnSeries.mapRingHom f).comp (algebraMap R⟦X⟧ R⸨X⸩) =
      (algebraMap S⟦X⟧ S⸨X⸩).comp (PowerSeries.map f) :=
  RingHom.ext fun p ↦ by simp [HahnSeries.mapRingHom_apply]

open Matrix in
/-- Coefficientwise maps commute with the maps `GLₙ(R⟦X⟧) → GLₙ(R⸨X⸩)`. -/
@[simp]
theorem map_mapRingHom_map_algebraMap {R S n : Type*} [CommRing R] [CommRing S] [Fintype n]
    [DecidableEq n] (f : R →+* S) (g : GL n R⟦X⟧) :
    GeneralLinearGroup.map (HahnSeries.mapRingHom f)
        (GeneralLinearGroup.map (algebraMap R⟦X⟧ R⸨X⸩) g) =
      GeneralLinearGroup.map (algebraMap S⟦X⟧ S⸨X⸩)
        (GeneralLinearGroup.map (PowerSeries.map f) g) := by
  simp only [← GeneralLinearGroup.map_comp_apply, ← GeneralLinearGroup.map_comp,
    mapRingHom_comp_algebraMap]

open Matrix in
/-- A matrix over `R⸨X⸩` has the same image over `B⸨X⸩` directly and through an algebra map
`A → B`. -/
@[simp]
theorem map_mapRingHom_map_mapRingHom_algebraMap {R A B n : Type*} [CommRing R] [CommRing A]
    [CommRing B] [Algebra R A] [Algebra R B] [Fintype n] [DecidableEq n] (f : A →ₐ[R] B)
    (g : GL n R⸨X⸩) :
    GeneralLinearGroup.map (HahnSeries.mapRingHom (f : A →+* B))
        (GeneralLinearGroup.map (HahnSeries.mapRingHom (algebraMap R A)) g) =
      GeneralLinearGroup.map (HahnSeries.mapRingHom (algebraMap R B)) g := by
  rw [← GeneralLinearGroup.map_comp_apply, ← GeneralLinearGroup.map_comp,
    ← HahnSeries.mapRingHom_comp, f.comp_algebraMap]

/-- The unit `X` of `R⸨X⸩`, the localization of `R⟦X⟧` at the powers of `X`, is `unitX`. -/
-- Rewrite before simp normalizes the algebra-map expression indexing `IsUnit.unit`.
@[simp↓]
theorem algebraMap_isUnit_X_unit_eq_unitX {R : Type*} [CommRing R] :
    (IsLocalization.Away.algebraMap_isUnit (PowerSeries.X : R⟦X⟧) (S := R⸨X⸩)).unit = unitX :=
  Units.ext (by simp)

/-- The power series part of a Laurent series is a unit exactly when the coefficient of its order
is a unit: that coefficient is the constant coefficient of the power series part. -/
theorem isUnit_powerSeriesPart_iff {R : Type*} [Ring R] {f : R⸨X⸩} :
    IsUnit f.powerSeriesPart ↔ IsUnit (f.coeff f.order) := by
  rw [PowerSeries.isUnit_iff_constantCoeff, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
    _root_.LaurentSeries.powerSeriesPart_coeff, Nat.cast_zero, add_zero]

/-- **Units of Laurent series over an integral domain** are the products `Xⁿ v` of a power of `X`,
the order `n` of the unit, and a unit power series `v`: the leading coefficient of a unit is a
unit. -/
theorem exists_eq_unitX_zpow_mul {R : Type*} [CommRing R] [IsDomain R] (u : R⸨X⸩ˣ) :
    ∃ v : R⟦X⟧ˣ, u = unitX ^ (u : R⸨X⸩).order *
      Units.map (HahnSeries.ofPowerSeries ℤ R : R⟦X⟧ →* R⸨X⸩) v := by
  set x : R⸨X⸩ := ↑u
  have hv : IsUnit x.powerSeriesPart := isUnit_powerSeriesPart_iff.mpr
    (HahnSeries.leadingCoeff_eq (x := x) ▸ HahnSeries.isUnit_iff.mp u.isUnit)
  refine ⟨hv.unit, Units.ext ?_⟩
  rw [Units.val_mul, val_unitX_zpow, Units.coe_map, MonoidHom.coe_ofClass, IsUnit.unit_spec]
  exact (_root_.LaurentSeries.single_order_mul_powerSeriesPart x).symm

section Valuation

open HahnSeries PowerSeries WithZero

variable {K : Type*} [Field K]

/-- A unit of `K⟦X⟧`, that is a power series of nonzero constant coefficient, has valuation one
in `K⸨X⸩`. -/
theorem valuation_coe_of_isUnit {h : K⟦X⟧} (hh : IsUnit h) : Valued.v (h : K⸨X⸩) = 1 :=
  Valuation.Integers.one_of_isUnit' hh fun g ↦ (_root_.LaurentSeries.val_le_one_iff_eq_coe K _).mpr
    ⟨g, rfl⟩

/-- A power series has Laurent valuation strictly below one exactly when its constant
coefficient vanishes. -/
@[simp]
theorem valuation_coe_lt_one_iff {g : K⟦X⟧} :
    Valued.v (g : K⸨X⸩) < 1 ↔ PowerSeries.constantCoeff g = 0 := by
  refine ⟨fun h ↦ ?_, fun hg ↦ ?_⟩
  · by_contra hg
    have hunit := PowerSeries.isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr hg)
    exact h.ne (valuation_coe_of_isUnit hunit)
  · have hle : Valued.v (g : K⸨X⸩) ≤ exp (-1) := by
      apply (_root_.LaurentSeries.intValuation_le_iff_coeff_lt_eq_zero K g).mpr
      intro n hn
      simpa only [Nat.lt_one_iff.mp hn, coeff_zero_eq_constantCoeff_apply] using hg
    exact hle.trans_lt (by rw [← exp_zero]; exact exp_lt_exp.mpr (by norm_num))

/-- The power series part of a nonzero Laurent series over a division ring is a unit: its constant
coefficient is the leading coefficient. -/
theorem isUnit_powerSeriesPart {D : Type*} [DivisionRing D] {f : D⸨X⸩} (hf : f ≠ 0) :
    IsUnit f.powerSeriesPart := by
  rw [isUnit_powerSeriesPart_iff, isUnit_iff_ne_zero]
  exact coeff_order_eq_zero.not.mpr hf

/-- A nonzero Laurent series `f` has valuation `exp (-ord f)`. -/
theorem valuation_eq_exp_neg_order {f : K⸨X⸩} (hf : f ≠ 0) : Valued.v f = exp (-f.order) := by
  nth_rw 1 [← f.single_order_mul_powerSeriesPart]
  rw [map_mul, valuation_coe_of_isUnit (isUnit_powerSeriesPart hf), mul_one,
    _root_.LaurentSeries.valuation_single_zpow]

/-- The order of vanishing of a nonzero Laurent series `f` along `K⟦X⟧` is `exp (ord f)`. -/
theorem ordFrac_eq_exp_order {f : K⸨X⸩} (hf : f ≠ 0) : Ring.ordFrac K⟦X⟧ f = exp f.order := by
  have h : IsDiscreteValuationRing.maximalIdeal K⟦X⟧ = idealX K :=
    IsDedekindDomain.HeightOneSpectrum.ext maximalIdeal_eq_span_X
  rw [Ring.ordFrac_eq_valuation_inv, h, ← _root_.LaurentSeries.valuation_def,
    valuation_eq_exp_neg_order hf, exp_neg, inv_inv]

/-- A nonzero power series `g` has valuation `exp (-ord g)` in `K⸨X⸩`. -/
theorem valuation_coe {g : K⟦X⟧} (hg : g ≠ 0) :
    Valued.v (g : K⸨X⸩) = exp (-(g.order.toNat : ℤ)) := by
  rw [valuation_eq_exp_neg_order ((map_ne_zero_iff _ ofPowerSeries_injective).mpr hg), order_coe]

/-- Applying a field embedding `σ : K →+* L` to the coefficients preserves the valuation. -/
@[simp]
theorem valuation_mapRingHom {L : Type*} [Field L] (σ : K →+* L) (f : K⸨X⸩) :
    Valued.v (mapRingHom σ f) = Valued.v f := by
  obtain rfl | hf := eq_or_ne f 0
  · simp only [map_zero]
  rw [valuation_eq_exp_neg_order hf,
    valuation_eq_exp_neg_order ((map_ne_zero_iff _ (mapRingHom_injective σ.injective)).mpr hf),
    mapRingHom_apply, order_map_of_injective f σ.injective]

/-- The `X`-adic valuation of `K⸨X⸩` is discrete of rank one: its value group is the cyclic
group generated by the value `exp (-1)` of `X`. -/
instance isRankOneDiscrete_valued : (Valued.v : Valuation K⸨X⸩ ℤᵐ⁰).IsRankOneDiscrete :=
  Valuation.IsRankOneDiscrete.of_surjective (_root_.LaurentSeries.valuation_surjective K)

/-- The variable `X` is a uniformizer of the `X`-adic valuation of `K⸨X⸩`. -/
theorem isUniformizer_single_one :
    (Valued.v : Valuation K⸨X⸩ ℤᵐ⁰).IsUniformizer (single 1 1) := by
  have h : Valued.v (single (1 : ℤ) (1 : K)) = exp (-1) :=
    _root_.LaurentSeries.valuation_single_zpow K 1
  rw [Valuation.IsUniformizer.iff,
    Valuation.IsRankOneDiscrete.generator_eq_exp_neg_one_of_mem_range ⟨_, h⟩, Units.val_mk0, h]

end Valuation

section Eval

open Polynomial

variable {R : Type*} [CommRing R] [IsDomain R] {x : R⸨X⸩}

/-- **A polynomial evaluated at a Laurent series of negative order.** If `x` has negative order,
the leading term of a nonzero polynomial `Q` dominates in `Q(x)`: the order of `Q(x)` is
`deg Q` times that of `x`, and its leading coefficient is the leading coefficient of `Q` times
that of `x` to the power `deg Q`. -/
private theorem orderTop_eval₂_C_and_leadingCoeff (hx : x.orderTop < 0) {Q : R[X]} (hQ : Q ≠ 0) :
    (Q.eval₂ HahnSeries.C x).orderTop = Q.natDegree • x.orderTop ∧
      (Q.eval₂ HahnSeries.C x).leadingCoeff = Q.leadingCoeff * x.leadingCoeff ^ Q.natDegree := by
  obtain ⟨o, ho⟩ := WithTop.ne_top_iff_exists.mp hx.ne_top
  have ho0 : o < 0 := by
    rw [← ho] at hx
    exact_mod_cast hx
  induction hm : Q.natDegree using Nat.strong_induction_on generalizing Q with
  | _ m ih =>
  set T := HahnSeries.C Q.leadingCoeff * x ^ m
  have hc : Q.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hQ
  have hTo : T.orderTop = m • x.orderTop := by
    rw [HahnSeries.orderTop_mul, HahnSeries.C_apply, HahnSeries.orderTop_single hc,
      HahnSeries.orderTop_pow, WithTop.coe_zero, zero_add]
  have hTl : T.leadingCoeff = Q.leadingCoeff * x.leadingCoeff ^ m := by
    rw [HahnSeries.leadingCoeff_mul, HahnSeries.C_apply, HahnSeries.leadingCoeff_of_single,
      HahnSeries.leadingCoeff_pow]
  have hQe : Q.eval₂ HahnSeries.C x = Q.eraseLead.eval₂ HahnSeries.C x + T := by
    conv_lhs => rw [← Q.eraseLead_add_C_mul_X_pow]
    simp [eval₂_add, hm, T]
  -- the lower terms have strictly larger order than the leading term
  have hlow : T.orderTop < (Q.eraseLead.eval₂ HahnSeries.C x).orderTop := by
    by_cases he : Q.eraseLead = 0
    · rw [he, eval₂_zero, HahnSeries.orderTop_zero, hTo, ← ho, ← WithTop.coe_nsmul]
      exact WithTop.coe_lt_top _
    have hlt : Q.eraseLead.natDegree < m :=
      hm ▸ (Q.eraseLead_natDegree_lt_or_eraseLead_eq_zero.resolve_right he)
    rw [(ih _ hlt he rfl).1, hTo, ← ho, ← WithTop.coe_nsmul, ← WithTop.coe_nsmul,
      WithTop.coe_lt_coe, nsmul_eq_mul, nsmul_eq_mul]
    have : (Q.eraseLead.natDegree : ℤ) < m := by exact_mod_cast hlt
    nlinarith
  rw [hQe, HahnSeries.orderTop_add_eq_right hlow, HahnSeries.leadingCoeff_add_eq_right hlow]
  exact ⟨hTo, hTl⟩

/-- The order of a nonzero polynomial evaluated at a Laurent series of negative order is the
degree of the polynomial times the order of the series. -/
theorem orderTop_eval₂_C (hx : x.orderTop < 0) {Q : R[X]} (hQ : Q ≠ 0) :
    (Q.eval₂ HahnSeries.C x).orderTop = Q.natDegree • x.orderTop :=
  (orderTop_eval₂_C_and_leadingCoeff hx hQ).1

/-- The leading coefficient of a polynomial evaluated at a Laurent series of negative order is
the leading coefficient of the polynomial times that of the series to the power of the degree. -/
theorem leadingCoeff_eval₂_C (hx : x.orderTop < 0) (Q : R[X]) :
    (Q.eval₂ HahnSeries.C x).leadingCoeff = Q.leadingCoeff * x.leadingCoeff ^ Q.natDegree := by
  rcases eq_or_ne Q 0 with rfl | hQ
  · simp
  exact (orderTop_eval₂_C_and_leadingCoeff hx hQ).2

end Eval

end TauCeti.LaurentSeries

namespace TauCeti

/-- Multiplication by a constant of the Laurent-series algebra structure agrees with the
coefficientwise scalar action, for Laurent series with coefficients in any `R`-algebra. -/
theorem laurentSeries_algebraMap_mul_eq_smul {R A : Type*} [CommSemiring R] [CommSemiring A]
    [Algebra R A] (c : R) (f : LaurentSeries A) :
    algebraMap R (LaurentSeries A) c * f = c • f := by
  rw [LaurentSeries.algebraMap_eq_C_comp, RingHom.comp_apply, HahnSeries.C_mul_eq_smul,
    algebraMap_smul]

/-- A scalar tower `R → R⸨X⸩ → M` for the coefficientwise action of `R` on `R⸨X⸩`, which is the
one found by instance search, is also a scalar tower for the algebra action, since the two actions
agree. Derivations out of `R⸨X⸩` and Kähler differentials of `R⸨X⸩` use the algebra action. -/
instance laurentSeries_isScalarTower_algebra {R M : Type*} [CommSemiring R] [SMul R⸨X⸩ M]
    [SMul R M] [IsScalarTower R R⸨X⸩ M] :
    @IsScalarTower R R⸨X⸩ M Algebra.toSMul _ _ := by
  -- Specify the algebra action rather than the default coefficientwise action in the constructor.
  refine @IsScalarTower.mk R R⸨X⸩ M Algebra.toSMul _ _ ?_
  intro c f m
  rw [Algebra.smul_def, laurentSeries_algebraMap_mul_eq_smul, smul_assoc]

end TauCeti

namespace PowerSeries

open HahnSeries

variable {R : Type*} [CommRing R]

/-- A power series becomes a Laurent unit exactly when it divides a power of `X`. -/
theorem isUnit_coe_iff_exists_dvd_X_pow (f : R⟦X⟧) :
    IsUnit (f : R⸨X⸩) ↔ ∃ n : ℕ, f ∣ X ^ n := by
  rw [← _root_.LaurentSeries.coe_algebraMap]
  exact IsLocalization.Away.algebraMap_isUnit_iff X

/-- If `f` is left regular in Laurent series and `f * y = g`, then `y` has a pole of
order at most `n` exactly when `f` divides `X ^ n * g`. -/
theorem dvd_X_pow_mul_iff_neg_le_order
    {f g : R⟦X⟧} {y : R⸨X⸩}
    (hf : IsLeftRegular (f : R⸨X⸩)) (hy : (f : R⸨X⸩) * y = ↑g) (n : ℕ) :
    f ∣ X ^ n * g ↔ -(n : ℤ) ≤ y.order := by
  have he : f ∣ X ^ n * g ↔
      ofPowerSeries ℤ R (X ^ n) * y ∈ Set.range (ofPowerSeries ℤ R) := by
    constructor
    · rintro ⟨z, hz⟩
      refine ⟨z, hf ?_⟩
      dsimp only
      rw [mul_left_comm, hy, ← map_mul, ← map_mul, hz]
    · rintro ⟨z, hz⟩
      refine ⟨z, ofPowerSeries_injective (Γ := ℤ) ?_⟩
      rw [map_mul, map_mul, hz, mul_left_comm, hy]
  rw [he, TauCeti.LaurentSeries.mem_range_ofPowerSeries_iff_zero_le_order,
    ofPowerSeries_X_pow]
  by_cases h : y = 0
  · simp [h]
  rw [order_single_mul_of_isRegular isRegular_one h]
  omega

/-- The inverse of a power series `f` has pole order at most `n` exactly when
`f` divides `X ^ n`. -/
theorem neg_le_order_iff_dvd_X_pow_of_mul_eq_one {f : R⟦X⟧} {y : R⸨X⸩}
    (hy : (f : R⸨X⸩) * y = 1) (n : ℕ) :
    -(n : ℤ) ≤ y.order ↔ f ∣ X ^ n := by
  have hu := isUnit_iff_exists_inv.mpr ⟨y, hy⟩
  rw [← dvd_X_pow_mul_iff_neg_le_order hu.isRegular.left (g := 1) (by simpa using hy), mul_one]

end PowerSeries

namespace PowerSeries

open HahnSeries LaurentSeries

/-- The Hasse derivatives of Laurent series extend the Hasse derivatives of power series. -/
@[simp]
theorem coe_hasseDeriv {R : Type*} [Ring R] (k : ℕ) (f : R⟦X⟧) :
    ((PowerSeries.hasseDeriv k f : R⟦X⟧) : R⸨X⸩) = LaurentSeries.hasseDeriv R k (f : R⸨X⸩) := by
  ext i
  rw [LaurentSeries.hasseDeriv_coeff, coeff_coe, coeff_coe]
  rcases i with m | m
  · rw [Int.ofNat_eq_natCast, ← Nat.cast_add, Ring.choose_natCast]
    simp [show ¬(m : ℤ) < 0 by omega, show ¬(m : ℤ) + k < 0 by omega,
      show ((m : ℤ) + k).natAbs = m + k by omega]
  · simp only [Int.negSucc_lt_zero, ite_true]
    split_ifs with h
    · rw [smul_zero]
    · -- Here `0 ≤ i + k < k`, so the binomial coefficient vanishes.
      obtain ⟨j, hj⟩ : ∃ j : ℕ, Int.negSucc m + k = j :=
        ⟨_, (Int.toNat_of_nonneg (by omega)).symm⟩
      rw [hj, Ring.choose_natCast, Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, zero_smul]

/-- The derivative of Laurent series extends the derivative of power series. -/
@[simp]
theorem coe_derivative {R : Type*} [CommRing R] (f : R⟦X⟧) :
    ((d⁄dX f : R⟦X⟧) : R⸨X⸩) = LaurentSeries.derivative R (f : R⸨X⸩) := by
  simpa only [hasseDeriv_one_apply, derivative_apply] using coe_hasseDeriv 1 f

end PowerSeries

namespace LaurentSeries

open HahnSeries

section Ring

variable {R : Type*} [Ring R]

/-- The product rule for a monomial over any ring:
`(c X ^ m * f)' = m c X ^ (m - 1) * f + c X ^ m * f'`. -/
theorem derivative_single_mul (m : ℤ) (c : R) (f : R⸨X⸩) :
    derivative R (single m c * f) = single (m - 1) (m * c) * f + single m c * derivative R f := by
  ext n
  simp only [derivative_apply, hasseDeriv_coeff, coeff_add, coeff_single_mul,
    Ring.choose_one_right]
  have h₁ : n - (m - 1) = n + 1 - m := by omega
  have h₂ : n - m + (1 : ℕ) = n + 1 - m := by omega
  simp only [h₁, h₂, ← zsmul_eq_mul, smul_mul_assoc, mul_smul_comm, ← add_zsmul]
  congr 1
  omega

/-- The derivative of `f` agrees with `m X⁻¹ f` up to a correction whose coefficient of `Xⁿ` is
`(n + 1 - m)` times the coefficient of `Xⁿ⁺¹` in `f`. -/
theorem coeff_derivative_sub_zsmul_single_mul (m n : ℤ) (f : R⸨X⸩) :
    (derivative R f - m • (single (-1) 1 * f)).coeff n =
      ((n + 1 - m : ℤ) : R) * f.coeff (n + 1) := by
  rw [coeff_sub, coeff_smul, coeff_single_mul, derivative_apply, hasseDeriv_coeff,
    Ring.choose_one_right, sub_neg_eq_add, one_mul, zsmul_eq_mul, zsmul_eq_mul]
  push_cast
  rw [sub_mul]

end Ring

variable {R : Type*} [CommRing R]

/-- The product rule for a monomial times a power series:
`(c X ^ m * φ)' = m c X ^ (m - 1) * φ + c X ^ m * φ'`. -/
theorem derivative_single_mul_coe (m : ℤ) (c : R) (φ : R⟦X⟧) :
    derivative R (single m c * (φ : R⸨X⸩)) =
      single (m - 1) (m * c) * φ + single m c * ((d⁄dX φ : R⟦X⟧) : R⸨X⸩) := by
  rw [derivative_single_mul, ← PowerSeries.coe_derivative]

/-- **Differentiation lowers the order by at most one, with leading term `m X⁻¹ f`.** If `f` has
valuation at most `exp (-m)`, that is, vanishes to order at least `m`, then `f' - m X⁻¹ f` again
vanishes to order at least `m`. -/
theorem valuation_derivative_sub_zsmul_single_mul_le {K : Type*} [Field K] {m : ℤ} {f : K⸨X⸩}
    (hf : Valued.v f ≤ WithZero.exp (-m)) :
    Valued.v (derivative K f - m • (single (-1) 1 * f)) ≤ WithZero.exp (-m) := by
  rw [valuation_le_iff_coeff_lt_eq_zero] at hf ⊢
  intro n hn
  rw [coeff_derivative_sub_zsmul_single_mul]
  -- Below `m - 1` the coefficient of `f` vanishes; at `m - 1` the integer factor does.
  rcases lt_or_eq_of_le (show n + 1 ≤ m by omega) with h | h
  · rw [hf _ h, mul_zero]
  · simp [h]

/-- A Laurent series lies in the valuation ring exactly when it has no negative exponents. -/
theorem valuation_le_one_iff {K : Type*} [Field K] {f : K⸨X⸩} :
    Valued.v f ≤ 1 ↔ ∀ n : ℤ, n < 0 → f.coeff n = 0 := by
  simpa using valuation_le_iff_coeff_lt_eq_zero (D := 0) (f := f)

end LaurentSeries

namespace TauCeti

open HahnSeries _root_.LaurentSeries PowerSeries

private theorem inv_pow_coe_X_pow_mul {k : Type*} [Field k] (u : k⟦X⟧)
    (hu0 : constantCoeff u ≠ 0) (e m : ℕ) : (((X ^ e * u : k⟦X⟧) : k⸨X⸩) ^ (m + 1))⁻¹ =
    single (-((e * (m + 1) : ℕ) : ℤ)) (1 : k) * ((u⁻¹ ^ (m + 1) : k⟦X⟧) : k⸨X⸩) := by
  refine inv_eq_of_mul_eq_one_right ?_
  have hX : (X ^ e * u) ^ (m + 1) * u⁻¹ ^ (m + 1) = X ^ (e * (m + 1)) := by
    rw [mul_pow, ← pow_mul, mul_assoc, ← mul_pow, mul_comm u,
      PowerSeries.inv_mul_cancel u hu0, one_pow, mul_one]
  rw [← coe_pow, mul_left_comm, ← coe_mul, hX, ofPowerSeries_X_pow]
  simp

private theorem inv_pow_mul_X_derivative_X_pow_mul {k : Type*} [Field k]
    (u : k⟦X⟧) (hvu : u⁻¹ * u = 1) (e m : ℕ) : u⁻¹ ^ (m + 1) * (X * d⁄dX (X ^ e * u)) =
    X ^ e * (e • u⁻¹ ^ m + X * (u⁻¹ ^ (m + 1) * d⁄dX u)) := by
  have hXe : (X : k⟦X⟧) * d⁄dX (X ^ e) = e • X ^ e := by
    rcases e with _ | d
    · simp
    · rw [derivative_pow, derivative_X, mul_one, nsmul_eq_mul, Nat.add_sub_cancel]
      ring
  calc u⁻¹ ^ (m + 1) * (X * d⁄dX (X ^ e * u))
      = u⁻¹ ^ m * (u⁻¹ * u) * (X * d⁄dX (X ^ e)) +
          X ^ e * (X * (u⁻¹ ^ (m + 1) * d⁄dX u)) := by
        rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, pow_succ]
        ring
    _ = X ^ e * (e • u⁻¹ ^ m + X * (u⁻¹ ^ (m + 1) * d⁄dX u)) := by
        rw [hvu, mul_one, hXe, nsmul_eq_mul, nsmul_eq_mul]
        ring

private theorem coeff_neg_one_eq_coeff_zero_X_mul {R : Type*} [CommRing R] (f : R⸨X⸩) :
    f.coeff (-1) = (((X : R⟦X⟧) : R⸨X⸩) * f).coeff 0 := by
  rw [ofPowerSeries_X, coeff_single_mul, zero_sub, one_mul]

private theorem coeff_zero_single_neg_mul_X_pow_mul_coe {k : Type*} [Field k]
    (e m : ℕ) (f : k⟦X⟧) :
    (single (-((e * (m + 1) : ℕ) : ℤ)) (1 : k) *
      ((X ^ e * f : k⟦X⟧) : k⸨X⸩)).coeff 0 = coeff (e * m) f := by
  have hexp : -((e * (m + 1) : ℕ) : ℤ) + (e : ℤ) = -((e * m : ℕ) : ℤ) := by
    push_cast
    ring
  rw [coe_mul, ofPowerSeries_X_pow, ← mul_assoc, single_mul_single, one_mul, hexp]
  rw [coeff_single_mul, one_mul, zero_sub, neg_neg, coeff_coe,
    ite_eq_right (show ¬((e * m : ℕ) : ℤ) < 0 by omega), Int.natAbs_natCast]

end TauCeti

namespace PowerSeries

open HahnSeries LaurentSeries

/-- **The residue of `φ ^ n dφ` for a power series `φ` of arbitrary order.** Over a field `k`, for
any power series `φ : k⟦X⟧` and integer `n : ℤ`, the coefficient of `X⁻¹` in `φ ^ n * φ'` is
`(φ.order.toNat : k)` if `n = -1` and `0` otherwise. -/
theorem coeff_neg_one_coe_zpow_mul_derivative_eq_ite {k : Type*} [Field k] (φ : k⟦X⟧) (n : ℤ) :
    ((φ : k⸨X⸩) ^ n * LaurentSeries.derivative k (φ : k⸨X⸩)).coeff (-1) =
      if n = -1 then (φ.order.toNat : k) else 0 := by
  rcases eq_or_ne φ 0 with rfl | hφ0
  · simp
  rw [← coe_derivative]
  rcases n with m | m
  · -- For `n ≥ 0` the product is a power series.
    rw [Int.ofNat_eq_natCast, zpow_natCast, ← coe_pow, ← coe_mul, coeff_coe]
    simp [show (m : ℤ) ≠ -1 by omega]
  · -- Write `φ = X ^ e * u` with `e = φ.order.toNat` and `u = φ.divXPowOrder` a unit power series.
    set e := φ.order.toNat
    set u := φ.divXPowOrder
    have hu0 : constantCoeff u ≠ 0 := constantCoeff_divXPowOrder_eq_zero_iff.not.mpr hφ0
    have hvu : u⁻¹ * u = 1 := PowerSeries.inv_mul_cancel u hu0
    have hφ : φ = X ^ e * u := (X_pow_order_mul_divXPowOrder (f := φ)).symm
    rw [TauCeti.coeff_neg_one_eq_coeff_zero_X_mul, hφ, zpow_negSucc,
      TauCeti.inv_pow_coe_X_pow_mul u hu0]
    have hproduct : ((X : k⟦X⟧) : k⸨X⸩) *
        (single (-((e * (m + 1) : ℕ) : ℤ)) (1 : k) * ((u⁻¹ ^ (m + 1) : k⟦X⟧) : k⸨X⸩) *
          ((d⁄dX (X ^ e * u) : k⟦X⟧) : k⸨X⸩)) =
        single (-((e * (m + 1) : ℕ) : ℤ)) (1 : k) *
          ((u⁻¹ ^ (m + 1) * (X * d⁄dX (X ^ e * u)) : k⟦X⟧) : k⸨X⸩) := by
      rw [coe_mul, coe_mul]
      ring
    rw [hproduct, TauCeti.inv_pow_mul_X_derivative_X_pow_mul u hvu,
      TauCeti.coeff_zero_single_neg_mul_X_pow_mul_coe, map_add, map_nsmul]
    rcases m with _ | m
    · simp
    · rw [ite_eq_right (show Int.negSucc (m + 1) ≠ -1 by omega)]
      let U : k⟦X⟧ˣ := ⟨u, u⁻¹, by rwa [mul_comm], hvu⟩
      simpa only [U, Units.val_mk, Units.inv_mk] using
        nsmul_coeff_val_inv_pow_succ_add_coeff_X_mul_val_inv_pow_add_two_mul_derivative_eq_zero
          U e m

/-- **The residue of `φ ^ n dφ`.** For a power series `φ` of order one over a field, the
coefficient of `X⁻¹` in the Laurent series `φ ^ n * φ'` is `1` if `n = -1` and `0` otherwise.
Equivalently, the residue of `X ^ n dX` is unchanged by the substitution `X ↦ φ`. -/
theorem coeff_neg_one_coe_zpow_mul_derivative {k : Type*} [Field k] {φ : k⟦X⟧} (hφ : φ.order = 1)
    (n : ℤ) :
    ((φ : k⸨X⸩) ^ n * LaurentSeries.derivative k (φ : k⸨X⸩)).coeff (-1) =
      if n = -1 then 1 else 0 := by
  rw [coeff_neg_one_coe_zpow_mul_derivative_eq_ite, hφ, ENat.toNat_one, Nat.cast_one]

end PowerSeries

namespace LaurentSeries

open HahnSeries

/-- **The residue under a general-order substitution.** Let `ψ` be a ring endomorphism of `K⸨X⸩`
fixing the constants, sending power series to power series, and sending `X` to a power series `φ`,
such as the substitution `X ↦ φ`. Then the coefficient of `X⁻¹` in `ψ f * φ'` is `φ.order.toNat`
times the coefficient of `X⁻¹` in `f`. -/
theorem coeff_neg_one_map_mul_derivative_eq_nsmul {K : Type*} [Field K] (ψ : K⸨X⸩ →+* K⸨X⸩)
    (hC : ∀ c : K, ψ (C c) = C c)
    (hψ : ∀ f : K⸨X⸩, Valued.v f ≤ 1 → Valued.v (ψ f) ≤ 1) {φ : K⟦X⟧}
    (hX : ψ (single 1 1) = φ) (f : K⸨X⸩) :
    (ψ f * derivative K (φ : K⸨X⸩)).coeff (-1) = φ.order.toNat • f.coeff (-1) := by
  -- Both sides vanish on power series.
  have base (f : K⸨X⸩) (hf : Valued.v f ≤ 1) :
      (ψ f * derivative K (φ : K⸨X⸩)).coeff (-1) = φ.order.toNat • f.coeff (-1) := by
    obtain ⟨F, rfl⟩ := (val_le_one_iff_eq_coe K f).mp hf
    obtain ⟨G, hG⟩ := (val_le_one_iff_eq_coe K (ψ F)).mp (hψ F hf)
    rw [← hG, ← PowerSeries.coe_derivative, ← PowerSeries.coe_mul, PowerSeries.coeff_coe,
      PowerSeries.coeff_coe]
    simp
  -- Both sides agree on monomials, by the residue of `φ ^ j * φ'`.
  have mono (j : ℤ) (c : K) :
      (ψ (single j c) * derivative K (φ : K⸨X⸩)).coeff (-1) =
        φ.order.toNat • (single j c : K⸨X⸩).coeff (-1) := by
    -- The substitution sends `c X ^ j` to `c φ ^ j`.
    have h : ψ (single j c) = C c * (φ : K⸨X⸩) ^ j := by
      rw [← hC, ← hX, ← map_zpow₀, ← map_mul]
      simp [← RatFunc.single_zpow]
    rw [h, mul_assoc, C_mul_eq_smul, coeff_smul,
      PowerSeries.coeff_neg_one_coe_zpow_mul_derivative_eq_ite φ j, coeff_single]
    rcases eq_or_ne j (-1) with rfl | hj
    · simp [nsmul_eq_mul, mul_comm]
    · simp [hj, hj.symm]
  -- Induction on the order of the pole.
  have key (d : ℕ) (f : K⸨X⸩) (hf : Valued.v f ≤ WithZero.exp (d : ℤ)) :
      (ψ f * derivative K (φ : K⸨X⸩)).coeff (-1) = φ.order.toNat • f.coeff (-1) := by
    induction d generalizing f with
    | zero => exact base f (by simpa using hf)
    | succ d ih =>
      set s : K⸨X⸩ := single (-((d + 1 : ℕ) : ℤ)) (f.coeff (-((d + 1 : ℕ) : ℤ)))
      have hg : Valued.v (f - s) ≤ WithZero.exp (d : ℤ) := by
        rw [← neg_neg (d : ℤ), valuation_le_iff_coeff_lt_eq_zero]
        intro n hn
        rw [← neg_neg ((d + 1 : ℕ) : ℤ), valuation_le_iff_coeff_lt_eq_zero] at hf
        rw [coeff_sub]
        rcases lt_or_eq_of_le (show n ≤ -((d + 1 : ℕ) : ℤ) by omega) with h | rfl
        · rw [hf n h, coeff_single_of_ne h.ne, sub_zero]
        · rw [coeff_single_same, sub_self]
      calc (ψ f * derivative K (φ : K⸨X⸩)).coeff (-1)
          = (ψ (f - s) * derivative K (φ : K⸨X⸩)).coeff (-1) +
              (ψ s * derivative K (φ : K⸨X⸩)).coeff (-1) := by
            rw [map_sub, sub_mul, coeff_sub, sub_add_cancel]
        _ = φ.order.toNat • f.coeff (-1) := by
            rw [ih _ hg, mono, ← smul_add, ← coeff_add, sub_add_cancel]
  refine key (-f.order).toNat f ?_
  rw [← neg_neg ((-f.order).toNat : ℤ), valuation_le_iff_coeff_lt_eq_zero]
  exact fun n hn ↦ coeff_eq_zero_of_lt_order (by omega)

/-- **Residues are invariant under a coordinate-change substitution (`ord φ = 1`).** Let `ψ` be a
ring endomorphism of `K⸨X⸩` fixing the constants, sending power series to power series, and sending
`X` to a power series `φ` of order one, such as the substitution `X ↦ φ`. Then the coefficient of
`X⁻¹` in `ψ f * φ'` is the coefficient of `X⁻¹` in `f`: the residue of `f(X) dX` equals that of
`f(φ) dφ`. -/
theorem coeff_neg_one_map_mul_derivative {K : Type*} [Field K] (ψ : K⸨X⸩ →+* K⸨X⸩)
    (hC : ∀ c : K, ψ (C c) = C c)
    (hψ : ∀ f : K⸨X⸩, Valued.v f ≤ 1 → Valued.v (ψ f) ≤ 1) {φ : K⟦X⟧} (hφ : φ.order = 1)
    (hX : ψ (single 1 1) = φ) (f : K⸨X⸩) :
    (ψ f * derivative K (φ : K⸨X⸩)).coeff (-1) = f.coeff (-1) := by
  rw [coeff_neg_one_map_mul_derivative_eq_nsmul ψ hC hψ hX f, hφ, ENat.toNat_one, one_smul]

end LaurentSeries
