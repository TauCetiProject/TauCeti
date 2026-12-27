/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Polynomial.Laurent.Basic
public import TauCeti.RingTheory.LaurentSeries.Basic
public import TauCeti.RingTheory.LaurentSeries.LaurentPolynomial

/-!
# The units of order zero in Laurent series and Laurent polynomials

Let `R` be a semiring without zero divisors. The order `TauCeti.LaurentSeries.unitOrderHom` is a
homomorphism from the units of `R⸨X⸩` to `ℤ`. This file shows that its kernel consists of the units
of `R⟦X⟧`. It also defines the corresponding homomorphism on the units of `R[T;T⁻¹]`, and shows
that its kernel consists of the units of `R[X]`.

Some hypothesis on `R` is needed. If `ε ≠ 0` and `ε ^ 2 = 0`, then `1 + ε T⁻¹` is a unit which is
not a power of `T` times a unit of `R⟦X⟧`.

## Main definitions

* `LaurentPolynomial.unitOrderHom`: the order of a unit of `R[T;T⁻¹]`.

## Main results

* `TauCeti.LaurentSeries.ker_unitOrderHom`: the units of `R⸨X⸩` of order zero are the units of
  `R⟦X⟧`.
* `LaurentPolynomial.ker_unitOrderHom`: the units of `R[T;T⁻¹]` of order zero are the units of
  `R[X]`.
-/

public section

open scoped LaurentPolynomial LaurentSeries Polynomial PowerSeries

namespace TauCeti.LaurentSeries

/-- The order of the unit `X` of `R⸨X⸩` is `1`. -/
theorem unitOrderHom_unitX (R : Type*) [Semiring R] [NoZeroDivisors R] [Nontrivial R] :
    unitOrderHom R unitX = .ofAdd 1 := by
  rw [unitOrderHom_apply, val_unitX, HahnSeries.order_single one_ne_zero]

/-- If `R` has no zero divisors, then the units of `R⸨X⸩` of order zero are the units of `R⟦X⟧`. -/
theorem ker_unitOrderHom (R : Type*) [Semiring R] [NoZeroDivisors R] :
    (unitOrderHom R).ker =
      (Units.map (HahnSeries.ofPowerSeries ℤ R : R⟦X⟧ →* R⸨X⸩)).range := by
  ext u
  have hinv : (↑u⁻¹ : R⸨X⸩).order = -(u : R⸨X⸩).order := Multiplicative.ofAdd.injective <| by
    simpa only [unitOrderHom_apply, ofAdd_neg] using map_inv (unitOrderHom R) u
  rw [MonoidHom.mem_ker, unitOrderHom_apply, ofAdd_eq_one]
  constructor
  · intro h
    obtain ⟨p, hp⟩ := mem_range_ofPowerSeries_iff_zero_le_order.mpr h.ge
    obtain ⟨q, hq⟩ := mem_range_ofPowerSeries_iff_zero_le_order.mpr (hinv.trans (by simp [h])).ge
    exact ⟨⟨p, q, HahnSeries.ofPowerSeries_injective (Γ := ℤ) (by simp [hp, hq]),
      HahnSeries.ofPowerSeries_injective (Γ := ℤ) (by simp [hp, hq])⟩, Units.ext hp⟩
  · rintro ⟨v, rfl⟩
    refine le_antisymm (neg_nonneg.mp (hinv ▸ ?_)) ?_
    · exact mem_range_ofPowerSeries_iff_zero_le_order.mp ⟨_, rfl⟩
    · exact mem_range_ofPowerSeries_iff_zero_le_order.mp ⟨_, rfl⟩

end TauCeti.LaurentSeries

namespace LaurentPolynomial

section Semiring

variable (R : Type*) [Semiring R] [NoZeroDivisors R]

/-- The order of a unit of `R[T;T⁻¹]`, as a homomorphism to `ℤ`. It is the order of the unit as a
Laurent series, that is, its least exponent. -/
noncomputable def unitOrderHom : R[T;T⁻¹]ˣ →* Multiplicative ℤ :=
  (TauCeti.LaurentSeries.unitOrderHom R).comp
    (Units.map (toLaurentSeries (R := R) : R[T;T⁻¹] →* R⸨X⸩))

variable {R}

/-- The order of a unit of `R[T;T⁻¹]` is its order as a Laurent series. -/
theorem unitOrderHom_apply (u : R[T;T⁻¹]ˣ) :
    unitOrderHom R u = .ofAdd (toLaurentSeries (u : R[T;T⁻¹])).order :=
  TauCeti.LaurentSeries.unitOrderHom_apply _

end Semiring

/-- The order of the unit `T` of `R[T;T⁻¹]` is `1`. -/
theorem unitOrderHom_genericUnit (R : Type*) [CommSemiring R] [NoZeroDivisors R] [Nontrivial R] :
    unitOrderHom R (genericUnit R) = .ofAdd 1 := by
  rw [unitOrderHom_apply, genericUnit_val, toLaurentSeries_T, HahnSeries.order_single one_ne_zero]

/-- If `R` has no zero divisors, then the units of `R[T;T⁻¹]` of order zero are the units of
`R[X]`. -/
theorem ker_unitOrderHom (R : Type*) [Semiring R] [NoZeroDivisors R] :
    (unitOrderHom R).ker =
      (Units.map (Polynomial.toLaurent (R := R) : R[X] →* R[T;T⁻¹])).range := by
  rw [unitOrderHom, ← MonoidHom.comap_ker, TauCeti.LaurentSeries.ker_unitOrderHom]
  ext u
  constructor
  · rintro ⟨v, hv⟩
    -- Both `u` and `u⁻¹` are power series, hence polynomials.
    obtain ⟨p, hp⟩ := toLaurentSeries_mem_range_ofPowerSeries_iff.mp ⟨_, congrArg Units.val hv⟩
    obtain ⟨q, hq⟩ := toLaurentSeries_mem_range_ofPowerSeries_iff.mp
      ⟨_, congrArg (fun x : R⸨X⸩ˣ ↦ ((x⁻¹ : R⸨X⸩ˣ) : R⸨X⸩)) hv⟩
    have hp : Polynomial.toLaurent p = u := hp
    have hq : Polynomial.toLaurent q = ↑u⁻¹ := hq
    exact ⟨⟨p, q, Polynomial.toLaurent_injective (by simp [hp, hq]),
      Polynomial.toLaurent_injective (by simp [hp, hq])⟩, Units.ext hp⟩
  · rintro ⟨v, rfl⟩
    refine ⟨Units.map (Polynomial.coeToPowerSeries.ringHom (R := R) : R[X] →* R⟦X⟧) v,
      Units.ext ?_⟩
    simp [toLaurentSeries_toLaurent]

end LaurentPolynomial
