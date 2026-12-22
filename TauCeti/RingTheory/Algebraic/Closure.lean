/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Algebraic.Integral
public import Mathlib.RingTheory.Valuation.ValuationRing
public import TauCeti.RingTheory.IntegralClosure.AbsolutelyIntegrallyClosed

/-!
# Divisibility and integral closure in the subalgebra of algebraic elements

In a domain, divisibility between algebraic elements can be tested in the ambient ring.
Consequently the algebraic elements of a valuation domain inherit total divisibility.
They also inherit absolute integral closedness, since a root of a monic polynomial with
algebraic coefficients is algebraic.
-/

public section

namespace Subalgebra

variable {R A : Type*} [CommRing R] [IsDomain R] [CommRing A] [Algebra R A]

/-- The inclusion of the algebraic elements reflects units, even in the presence of
zero divisors in the ambient ring. -/
instance isLocalHom_algebraicClosure_val :
    IsLocalHom (algebraicClosure R A).val where
  map_nonunit x hx := by
    obtain ⟨y, hy⟩ := isUnit_iff_exists_inv.mp hx
    have hy' : IsAlgebraic R ((x : A) * y) := by
      rw [← val_apply, hy]
      exact isAlgebraic_one
    exact isUnit_iff_exists_inv.mpr
      ⟨⟨y, IsAlgebraic.of_mul hx.mem_nonZeroDivisors x.property hy'⟩, Subtype.ext hy⟩

/-- In a domain a quotient of algebraic elements, if it exists, can be chosen algebraic. -/
@[simp]
theorem algebraicClosure.coe_dvd_iff [NoZeroDivisors A] {x y : algebraicClosure R A} :
    (x : A) ∣ (y : A) ↔ x ∣ y := by
  refine ⟨fun ⟨z, hz⟩ ↦ ?_, fun h ↦ map_dvd (algebraicClosure R A).val h⟩
  by_cases hx : (x : A) = 0
  · exact ⟨0, Subtype.ext (by simp [hz, hx])⟩
  have hxz : IsAlgebraic R ((x : A) * z) := hz ▸ y.property
  exact ⟨⟨z, IsAlgebraic.of_mul (mem_nonZeroDivisors_of_ne_zero hx) x.property hxz⟩,
    Subtype.ext hz⟩

/-- The algebraic elements of a valuation domain form a valuation domain. -/
instance valuationRing_algebraicClosure [IsDomain A] [ValuationRing A] :
    ValuationRing (algebraicClosure R A) := by
  refine ValuationRing.iff_dvd_total.mpr ⟨fun x y ↦ ?_⟩
  simpa only [algebraicClosure.coe_dvd_iff] using ValuationRing.dvd_total (x : A) (y : A)

/-- The subalgebra of algebraic elements of a domain is integrally closed in it. -/
instance isIntegrallyClosedIn_algebraicClosure [NoZeroDivisors A] :
    IsIntegrallyClosedIn (algebraicClosure R A) A := by
  rw [isIntegrallyClosedIn_iff]
  exact ⟨Subtype.val_injective, fun {x} hx ↦ ⟨⟨x, hx.trans_isAlgebraic R⟩, rfl⟩⟩

/-- The algebraic elements of an absolutely integrally closed domain form an absolutely
integrally closed ring. -/
instance isAbsolutelyIntegrallyClosed_algebraicClosure [NoZeroDivisors A]
    [TauCeti.IsAbsolutelyIntegrallyClosed A] :
    TauCeti.IsAbsolutelyIntegrallyClosed (algebraicClosure R A) := by
  let B := algebraicClosure R A
  let e := IsIntegralClosure.equiv B (integralClosure B A) A B
  exact TauCeti.IsAbsolutelyIntegrallyClosed.of_surjective e.toRingEquiv.toRingHom e.surjective

end Subalgebra
