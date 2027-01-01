/-
Copyright (c) 2027 Tau Ceti Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.RingTheory.Derivation.Order.Basic

/-!
# An ideal of order one contains an equation with a nonvanishing derivative
-/

public section

namespace Ideal

variable (k : Type*) [Field k] [CharZero k]
  {A : Type*} [CommRing A] [Algebra k A]
  [Module.Projective A Ω[A⁄k]] [Module.Finite A Ω[A⁄k]]

/-- At a regular prime in characteristic zero, an ideal of order one contains an element
whose derivative along a global derivation does not belong to the prime. -/
theorem exists_mem_derivation_notMem_of_orderAt_eq_one (I : Ideal A) (p : PrimeSpectrum A)
    [IsRegularLocalRing (Localization.AtPrime p.asIdeal)] (hI : I.orderAt p = 1) :
    ∃ x ∈ I, ∃ D : Derivation k A A, D x ∉ p.asIdeal := by
  by_contra! h
  have hIp : I ≤ p.asIdeal := (one_le_orderAt_iff I p).mp hI.ge
  have hDp : I.derivativeIdeal k ≤ p.asIdeal :=
    (derivativeIdeal_le_iff k).mpr ⟨hIp, fun D x hx ↦ h x hx D⟩
  have hone := (one_le_orderAt_iff (I.derivativeIdeal k) p).mpr hDp
  rw [orderAt_derivativeIdeal k, hI, tsub_self] at hone
  exact (not_le_of_gt zero_lt_one) hone

end Ideal
