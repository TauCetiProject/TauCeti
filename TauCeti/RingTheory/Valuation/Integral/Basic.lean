/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Valuation.Integral
public import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.RingTheory.Valuation.LocalSubring

/-!
# Rings of integers of a valuation are integrally closed in the ambient ring

Let `v` be a valuation on a commutative ring `R` and `O` a ring of integers for `v`
(`Valuation.Integers v O`). Mathlib proves that the integral closure of `O` in `R` is `⊥`
(`Valuation.Integers.integralClosure`); this file records the same content as
`IsIntegrallyClosedIn O R`, the form the integral-closure API consumes, and registers the
instance for the canonical ring of integers `v.integer`.

Mathlib's `Valuation.Integers.isIntegrallyClosed` is a different statement:
`IsIntegrallyClosed O` is a condition on the *fraction field* of `O`, and it is available only
for a valuation of a field. Over a general commutative ring `R` the statement below is the one
that holds.

The instance makes `Subring.integralClosure_le_iff` usable at `v.integer`: a bound `v ≤ 1` on a
subring of `R` becomes a bound on the whole integral closure of that subring in `R`.

## Main results

* `Valuation.Integers.isIntegrallyClosedIn`: a ring of integers `O` of `v` is integrally closed
  in `R`.
* `Valuation.integer.isIntegrallyClosedIn`: the instance for `v.integer`.
* `Valuation.isIntegral_algebraMap_iff_le_one`: for a valuation `v` of a field `F` and an
  `F`-algebra `E`, the image of `a ∈ F` in `E` is integral over the valuation ring of `v` exactly
  when `v a ≤ 1`.
* `ValuationSubring.isIntegral_algebraMap_iff_mem`: the same for a valuation subring `O` of `F`:
  the image of `a` is integral over `O` exactly when `a ∈ O`.
* `ValuationSubring.map_eq_one_of_isIntegral_algebraMap`: a multiplicative map bounded by `1` on `O`
  is `1` at the elements `a` such that the images of `a` and of its inverse are integral over `O`.

-/

public section

namespace Valuation

variable {R : Type*} [CommRing R] {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]

/-- **A ring of integers of a valuation is integrally closed in the ambient ring**: if `O` is a
ring of integers for the valuation `v` on `R`, every element of `R` integral over `O` lies in
the image of `O`. -/
theorem Integers.isIntegrallyClosedIn {v : Valuation R Γ₀} {O : Type*} [CommRing O]
    [Algebra O R] (hv : v.Integers O) : IsIntegrallyClosedIn O R :=
  (IsIntegrallyClosedIn.integralClosure_eq_bot_iff R hv.hom_inj).mp hv.integralClosure

/-- **The integers of a valuation are integrally closed in the ambient ring**: an element of `R`
integral over `v.integer` lies in `v.integer`.

This is an instance so that `Subring.integralClosure_le_iff` applies at `v.integer` with no side
goal; that is how a bound on a generating subring is upgraded to a bound on its integral closure
in `R`. -/
instance integer.isIntegrallyClosedIn (v : Valuation R Γ₀) :
    IsIntegrallyClosedIn v.integer R :=
  (integer.integers v).isIntegrallyClosedIn

/-- For a valuation `v` of a field `F` and a nontrivial `F`-algebra `E`, the image in `E` of an
element `a` of `F` is integral over the valuation ring of `v` exactly when `v a ≤ 1`. -/
theorem isIntegral_algebraMap_iff_le_one {F : Type*} [Field F] (v : Valuation F Γ₀)
    {E : Type*} [Ring E] [Nontrivial E] [Algebra F E] {a : F} :
    IsIntegral v.valuationSubring (algebraMap F E a) ↔ v a ≤ 1 := by
  rw [isIntegral_algebraMap_iff, (valuationSubring.integers v).isIntegral_iff_v_le_one]

end Valuation

namespace ValuationSubring

variable {F E : Type*} [Field F] [Ring E] [Nontrivial E] [Algebra F E] (O : ValuationSubring F)

/-- For a valuation subring `O` of a field `F` and a nontrivial `F`-algebra `E`, the image in `E` of
an element `a` of `F` is integral over `O` exactly when `a ∈ O`. -/
theorem isIntegral_algebraMap_iff_mem {a : F} : IsIntegral O (algebraMap F E a) ↔ a ∈ O := by
  rw [isIntegral_algebraMap_iff, IsIntegrallyClosed.isIntegral_iff]
  exact ⟨fun ⟨x, hx⟩ ↦ hx ▸ x.property, fun ha ↦ ⟨⟨a, ha⟩, rfl⟩⟩

/-- Let `v` be a multiplicative map on `F`, such as an absolute value, bounded by `1` on a valuation
subring `O` of `F`. If the images in an `F`-algebra `E` of two elements `x`, `y` of `F` with product
`1` are integral over `O`, then `v x = 1`. -/
theorem map_eq_one_of_isIntegral_algebraMap {Γ G : Type*} [CommMonoid Γ] [PartialOrder Γ]
    [IsOrderedMonoid Γ] [FunLike G F Γ] [MonoidHomClass G F Γ] {v : G} (hv : ∀ x ∈ O, v x ≤ 1)
    {x y : F} (hxy : x * y = 1) (hx : IsIntegral O (algebraMap F E x))
    (hy : IsIntegral O (algebraMap F E y)) : v x = 1 :=
  eq_one_of_one_le_mul_left (hv x (O.isIntegral_algebraMap_iff_mem.1 hx))
    (hv y (O.isIntegral_algebraMap_iff_mem.1 hy)) (by rw [← map_mul, hxy, map_one])

end ValuationSubring

end
