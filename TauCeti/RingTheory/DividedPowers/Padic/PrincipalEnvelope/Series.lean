/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.RingTheory.DividedPowers.Padic.PrincipalEnvelope.Universal
public import TauCeti.RingTheory.DividedPowers.Padic.Canonical.Comparison
public import TauCeti.RingTheory.PowerSeries.Quotient.Linear

/-!
# Divided powers as integral series in `ξ / p`

The relation `ξ = pX` puts the generator of the principal envelope in the canonical
divided power ideal `(p)` of the series quotient. By its universal property the completed
envelope maps to this quotient, with `ξ^[n]` mapping to `(pⁿ / n!) Xⁿ`. The coefficient
is taken in the p-adic integers, so the formula works also at `p = 2`.
-/

public section

open Ideal PowerSeries RingTheory.Sequence

namespace TauCeti.periodPDEnvelopeCompletion

variable {p : ℕ} [Fact p.Prime] {A : Type*} [CommRing A] [Algebra ℤ_[p] A]
  [IsAdicComplete (span {(p : A)}) A] {ξ : A} (hreg : IsWeaklyRegular A [(p : A), ξ])

local notation "S" => LinearQuotient (p : A) ξ
local notation "T" => Ideal.Quotient.mk (span {C ξ - C (p : A) * X}) X
local notation "D" => periodPDEnvelope p A ξ
local notation "Dhat" => periodPDEnvelopeCompletion p A ξ
local notation "ι" => RingHom.comp (algebraMap A S) (algebraMap ℤ_[p] A)

/-- The `p`-adic extension of the divided-power substitution into the series quotient. -/
noncomputable def toLinearQuotient : Dhat →+* S :=
  have hc : IsAdicComplete (span {(p : S)}) S := by
    have h := isAdicComplete_quotient_algebraMap (f := C ξ - C (p : A) * X) (by simp) hreg
    rwa [map_natCast (algebraMap A S)] at h
  lift hreg (DividedPowers.spanNatCast p fun _ hm ↦ by
    simpa only [map_natCast] using (PadicInt.isUnit_natCast_of_coprime hm).map ι)
    (algebraMap A S) (by
      rw [LinearQuotient.algebraMap_eq_mul_mk_X, map_natCast (algebraMap A S)]
      exact mul_mem_right _ _ (mem_span_singleton_self _))

/-- The substitution is the coefficient map on `A`. -/
@[simp]
theorem toLinearQuotient_algebraMap (a : A) :
    toLinearQuotient hreg (algebraMap A Dhat a) = algebraMap A S a := by
  simp only [toLinearQuotient, lift_algebraMap]

/-- The image of the `n`-th divided power is the integral monomial `(pⁿ / n!) Xⁿ`. -/
@[simp]
theorem toLinearQuotient_dp (n : ℕ) :
    toLinearQuotient hreg (algebraMap D Dhat (periodPDEnvelope.dp p A ξ n)) =
      ι ((PadicInt.dividedPowers p).dpow n (p : ℤ_[p])) * T ^ n := by
  simp only [toLinearQuotient, lift_of, periodPDEnvelope.lift_dp]
  rw [LinearQuotient.algebraMap_eq_mul_mk_X,
    map_natCast (algebraMap A S), DividedPowers.spanNatCast_dpow_natCast_mul,
    PadicInt.dividedPowers_eq_spanNatCast, mul_comm]
  congr 1
  have hu (m : ℕ) (hm : p.Coprime m) : IsUnit (m : S) := by
    simpa only [map_natCast] using (PadicInt.isUnit_natCast_of_coprime hm).map ι
  simpa only [map_natCast] using (DividedPowers.isDPMorphism_spanNatCast p
    (fun _ hm ↦ PadicInt.isUnit_natCast_of_coprime hm) hu ι).dpow_comp (n := n) _
      (mem_span_singleton_self _)

end TauCeti.periodPDEnvelopeCompletion
