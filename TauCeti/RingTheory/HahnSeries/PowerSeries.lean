/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.HahnSeries.PowerSeries

/-!
# Power series as scalars on Hahn series

If `A⟦X⟧` is an `S`-algebra, the `S`-algebra structure on `A⟦Γ⟧` is inherited from `A⟦X⟧`
through `HahnSeries.ofPowerSeries`. This file records that the resulting algebra actions form a
scalar tower `S → A⟦X⟧ → A⟦Γ⟧`, and a scalar tower `R → S → A⟦Γ⟧` over a scalar tower
`R → S → A⟦X⟧`, and that the `R`-algebra map `HahnSeries.ofPowerSeriesAlg`, for the
coefficientwise algebra structure of `A⟦Γ⟧`, is the ring map `HahnSeries.ofPowerSeries`.

## Main results

* `HahnSeries.ofPowerSeries_comp_algebraMap`: composing `HahnSeries.ofPowerSeries` with
  `algebraMap S A⟦X⟧` recovers `algebraMap S A⟦Γ⟧`.
* `HahnSeries.ofPowerSeries_comp_C`: the image of a constant power series is a constant Hahn series.
* `TauCeti.hahnSeries_isScalarTower_powerSeries`: the algebra actions of `S` on `A⟦X⟧` and on
  Hahn series `A⟦Γ⟧` form a scalar tower.
* `TauCeti.hahnSeries_isScalarTower_algebra`: for a scalar tower `R → S → A⟦X⟧`, the inherited
  algebra actions of `R` and `S` on `A⟦Γ⟧` form a scalar tower.
* `HahnSeries.coe_ofPowerSeriesAlg`: `HahnSeries.ofPowerSeriesAlg` is `HahnSeries.ofPowerSeries`.
* `HahnSeries.ofPowerSeries_apply_coeff_of_forall_ne`: the image of a power series has zero
  coefficient at every exponent that is not a natural number.
* `HahnSeries.C_mem_range_ofPowerSeries`: constant Hahn series are images of power series.
-/

public section

open scoped PowerSeries

namespace HahnSeries

/-- Composing `HahnSeries.ofPowerSeries` with `algebraMap S A⟦X⟧` recovers `algebraMap S A⟦Γ⟧`. -/
@[simp]
theorem ofPowerSeries_comp_algebraMap {Γ A S : Type*} [Semiring Γ] [PartialOrder Γ]
    [IsStrictOrderedRing Γ] [CommSemiring A] [CommSemiring S] [Algebra S A⟦X⟧] :
    (ofPowerSeries Γ A).comp (algebraMap S A⟦X⟧) = algebraMap S (HahnSeries Γ A) :=
  RingHom.ext fun s ↦ (algebraMap_apply' Γ s).symm

/-- Composing `HahnSeries.ofPowerSeries` with the constant power series gives the constant Hahn
series. -/
@[simp]
theorem ofPowerSeries_comp_C {Γ A : Type*} [Semiring Γ] [PartialOrder Γ] [IsStrictOrderedRing Γ]
    [Semiring A] : (ofPowerSeries Γ A).comp PowerSeries.C = C :=
  RingHom.ext ofPowerSeries_C

/-- The `R`-algebra map `HahnSeries.ofPowerSeriesAlg` is the inclusion
`HahnSeries.ofPowerSeries` of power series into Hahn series. -/
@[simp]
theorem coe_ofPowerSeriesAlg (Γ R : Type*) [CommSemiring R] {A : Type*} [Semiring A]
    [Algebra R A] [Semiring Γ] [PartialOrder Γ] [IsStrictOrderedRing Γ] :
    ⇑(ofPowerSeriesAlg Γ R : A⟦X⟧ →ₐ[R] HahnSeries Γ A) = ofPowerSeries Γ A :=
  rfl

/-- The Hahn series of a power series has zero coefficient at every exponent that is not a natural
number. -/
theorem ofPowerSeries_apply_coeff_of_forall_ne {Γ R : Type*} [Semiring Γ] [PartialOrder Γ]
    [IsStrictOrderedRing Γ] [Semiring R] (x : R⟦X⟧) {g : Γ} (hg : ∀ n : ℕ, (n : Γ) ≠ g) :
    (ofPowerSeries Γ R x).coeff g = 0 := by
  rw [ofPowerSeries_apply, embDomain_of_notMem_range]
  rintro ⟨n, hn⟩
  exact hg n (by simpa using hn)

/-- A constant Hahn series is the image of a power series. -/
theorem C_mem_range_ofPowerSeries {Γ R : Type*} [Semiring Γ] [PartialOrder Γ]
    [IsStrictOrderedRing Γ] [Ring R] (a : R) : C a ∈ (ofPowerSeries Γ R).range :=
  ⟨PowerSeries.C a, ofPowerSeries_C a⟩

end HahnSeries

namespace TauCeti

/-- If `A⟦X⟧` is an `S`-algebra, the scalars of `S` on the Hahn series `A⟦Γ⟧` factor through
`A⟦X⟧`. The `S`-algebra structure on `A⟦Γ⟧` is the one inherited from `A⟦X⟧`. -/
instance hahnSeries_isScalarTower_powerSeries {Γ A S : Type*} [Semiring Γ] [PartialOrder Γ]
    [IsStrictOrderedRing Γ] [CommSemiring A] [CommSemiring S] [Algebra S A⟦X⟧] :
    IsScalarTower S A⟦X⟧ (HahnSeries Γ A) :=
  .of_algebraMap_eq fun s ↦ by
    rw [HahnSeries.algebraMap_apply', HahnSeries.algebraMap_apply', Algebra.algebraMap_self_apply]

/-- If `A⟦X⟧` is an algebra over `R` and over an `R`-algebra `S`, compatibly, then the algebra
actions of `R` and `S` on the Hahn series `A⟦Γ⟧`, both inherited from `A⟦X⟧`, form a scalar
tower. For example, `ℚ → ℂ → ℂ⸨X⸩` is a scalar tower. -/
instance hahnSeries_isScalarTower_algebra {Γ A R S : Type*} [Semiring Γ] [PartialOrder Γ]
    [IsStrictOrderedRing Γ] [CommSemiring A] [CommSemiring R] [CommSemiring S] [Algebra R S]
    [Algebra R A⟦X⟧] [Algebra S A⟦X⟧] [IsScalarTower R S A⟦X⟧] :
    IsScalarTower R S (HahnSeries Γ A) :=
  .of_algebraMap_eq fun r ↦ by
    rw [HahnSeries.algebraMap_apply', HahnSeries.algebraMap_apply',
      IsScalarTower.algebraMap_apply R S A⟦X⟧]

end TauCeti
