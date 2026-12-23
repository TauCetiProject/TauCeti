/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Valuation.Integral
public import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.RingTheory.Polynomial.ScaleRoots
import Mathlib.RingTheory.Polynomial.Subring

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
* `Valuation.isIntegral_integer_algebraMap_mul`: if `x` is a root of a monic polynomial over `F`
  and `r ∈ F` multiplies all its coefficients into the integers of `v`, then `r x` is integral over
  them.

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

open Polynomial in
/-- Let `v` be a valuation of a commutative ring `F` and `x` a root in an `F`-algebra of a monic
polynomial `Q` over `F`. If `r ∈ F` satisfies `v (c * r) ≤ 1` for every coefficient `c` of `Q`, then
`r x` is integral over the integers of `v`. -/
theorem isIntegral_integer_algebraMap_mul {F E : Type*} [CommRing F] (v : Valuation F Γ₀) [Ring E]
    [Algebra F E] {Q : F[X]} (hQ : Q.Monic) {r : F}
    (hQr : ∀ i, v (Q.coeff i * r) ≤ 1) {x : E} (hx : aeval x Q = 0) :
    IsIntegral v.integer (algebraMap F E r * x) := by
  -- the leading coefficient is `1`
  have hr : v r ≤ 1 := by simpa [hQ.coeff_natDegree] using hQr Q.natDegree
  -- `r x` is a root of the monic polynomial with coefficients `cᵢ r ^ (deg Q - i)`
  have hmem (i : ℕ) : (Q.scaleRoots r).coeff i ∈ v.integer := by
    rw [mem_integer_iff, coeff_scaleRoots]
    rcases lt_trichotomy i Q.natDegree with hi | rfl | hi
    · obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_lt hi
      rw [show Q.natDegree - i = m + 1 by omega, pow_succ', ← mul_assoc, map_mul, map_pow]
      exact mul_le_one (hQr i) (pow_le_one hr m)
    · simp [hQ.coeff_natDegree]
    · simp [coeff_eq_zero_of_natDegree_lt hi]
  have hcoeffs : (↑(Q.scaleRoots r).coeffs : Set F) ⊆ v.integer := fun c hc ↦ by
    obtain ⟨i, -, rfl⟩ := mem_coeffs_iff.1 hc
    exact hmem i
  have hmap : ((Q.scaleRoots r).toSubring v.integer hcoeffs).map (algebraMap v.integer F) =
      Q.scaleRoots r := map_toSubring _ _ _
  refine ⟨(Q.scaleRoots r).toSubring v.integer hcoeffs, ?_, ?_⟩
  · rw [monic_toSubring]
    exact (monic_scaleRoots_iff r).2 hQ
  · rw [IsScalarTower.algebraMap_eq v.integer F E, ← eval₂_map, hmap]
    exact scaleRoots_aeval_eq_zero hx

end Valuation

end
