/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.OrderOfVanishing.Noetherian
public import Mathlib.RingTheory.Valuation.Discrete.IsDiscreteValuationRing
public import TauCeti.RingTheory.Valuation.Center
public import TauCeti.RingTheory.Valuation.Discrete.Order
import TauCeti.RingTheory.DedekindDomain.AdicValuation.Basic
import TauCeti.RingTheory.Valuation.LocalizationAtCenter
import TauCeti.RingTheory.Valuation.Surjective

/-!
# Discrete valuations centred at a prime

Let `A` be a domain with fraction field `K` and `P` a prime of `A` whose localization `A_P` is a
discrete valuation ring, for instance a prime of height one of a Noetherian integrally closed
domain. The normalized valuation of `A_P` on `K` is centred at `P`, and it is the only surjective
valuation `K → ℤᵐ⁰` centred at `P`. Its order on `A` is the order of vanishing along `P`, the length
of `A_P ⧸ aA_P`.

So a valuation of `K` may be recognized as that of `P` from its centre, whichever model of the
discrete valuation ring `A_P` it comes from.

## Main results

* `Valuation.isCenteredAt_valuationSubring_of_isLocalization`: the valuation of a discrete valuation
  ring `B = A_P` is centred at `P`.
* `Valuation.eq_valuation_of_isCenteredAt`: a surjective valuation centred at `P` is that of `A_P`.
* `Ring.log_ordFrac_algebraMap`: `Ring.ordFrac` on elements of the ring, as an integer.
* `Valuation.ord_algebraMap_eq_toNat_ringOrd`: its order on `A` is the order of vanishing along `P`.
-/

public section

open scoped WithZero nonZeroDivisors

variable {A K : Type*} [CommRing A] [Field K] [Algebra A K] [IsFractionRing A K]
  {P : Ideal A} [P.IsPrime]

namespace Valuation

omit [IsFractionRing A K] in
variable (K P) in
/-- **The valuation of a discrete valuation ring `B = A_P` is centred at `P`.** -/
theorem isCenteredAt_valuationSubring_of_isLocalization (B : Type*) [CommRing B] [IsDomain B]
    [IsDiscreteValuationRing B] [Algebra A B] [Algebra B K] [IsScalarTower A B K]
    [IsFractionRing B K] [IsLocalization.AtPrime B P] :
    ((IsDiscreteValuationRing.maximalIdeal B).valuation K).valuationSubring.IsCenteredAt P := by
  have h : (IsDiscreteValuationRing.maximalIdeal B).asIdeal.under A = P :=
    IsLocalization.AtPrime.under_maximalIdeal B P
  exact h ▸ ((IsDiscreteValuationRing.maximalIdeal B).isCenteredAt_valuationSubring (K := K)).under

/-- A surjective valuation `K → ℤᵐ⁰` centred at `P` is the valuation of `A_P`, if this is a
discrete valuation ring. -/
theorem eq_valuation_of_isCenteredAt {v : Valuation K ℤᵐ⁰} (hv : Function.Surjective v)
    (h : v.valuationSubring.IsCenteredAt P) (B : Type*) [CommRing B] [IsDomain B]
    [IsDiscreteValuationRing B] [Algebra A B] [Algebra B K] [IsScalarTower A B K]
    [IsFractionRing B K] [IsLocalization.AtPrime B P] :
    v = (IsDiscreteValuationRing.maximalIdeal B).valuation K := by
  have : PreValuationRing (Localization.AtPrime P) :=
    Function.Surjective.preValuationRing (IsLocalization.algEquiv P.primeCompl B
      (Localization.AtPrime P) : B →ₙ* _) (AlgEquiv.surjective _)
  refine eq_of_isEquiv_of_surjective hv
    (IsDedekindDomain.HeightOneSpectrum.valuation_surjective _ _) ?_
  rw [isEquiv_iff_valuationSubring]
  exact h.eq (isCenteredAt_valuationSubring_of_isLocalization K P B)

/-- The logarithm of the order of vanishing of a nonzero element of a Noetherian domain of dimension
at most one is the length of the quotient by it. -/
theorem _root_.Ring.log_ordFrac_algebraMap {R L : Type*} [CommRing R] [IsDomain R]
    [IsNoetherianRing R] [Ring.KrullDimLE 1 R] [Field L] [Algebra R L] [IsFractionRing R L] {a : R}
    (ha : a ≠ 0) :
    WithZero.log (Ring.ordFrac R (algebraMap R L a)) = ((Ring.ord R a).toNat : ℤ) := by
  have ha' := mem_nonZeroDivisors_of_ne_zero ha
  rw [Ring.ordFrac_eq_ord, Ring.ordMonoidWithZeroHom_eq_coe _ ha'
    (ENat.natCast_toNat (Ring.ord_ne_top ha')).symm, ← WithZero.exp_eq_coe_ofAdd, WithZero.log_exp]

/-- **The order at `P` as an order of vanishing.** For a surjective valuation `v : K → ℤᵐ⁰`
centred at `P`, where `A_P` is a discrete valuation ring, the order of a nonzero `a ∈ A` is the
length of `A_P ⧸ a A_P`. -/
theorem ord_algebraMap_eq_toNat_ringOrd [IsDomain A] {v : Valuation K ℤᵐ⁰}
    (hv : Function.Surjective v)
    (h : v.valuationSubring.IsCenteredAt P) [IsDiscreteValuationRing (Localization.AtPrime P)]
    {a : A} (ha : a ≠ 0) :
    v.ord (algebraMap A K a) =
      ((Ring.ord (Localization.AtPrime P) (algebraMap A _ a)).toNat : ℤ) := by
  let := IsLocalization.localizationAlgebraOfSubmonoidLe (Localization.AtPrime P) K P.primeCompl A⁰
    P.primeCompl_le_nonZeroDivisors
  have := IsLocalization.localization_isScalarTower_of_submonoid_le
    (Localization.AtPrime P) K P.primeCompl A⁰ P.primeCompl_le_nonZeroDivisors
  have := IsFractionRing.isFractionRing_of_isDomain_of_isLocalization P.primeCompl
    (Localization.AtPrime P) K
  have ha' : algebraMap A (Localization.AtPrime P) a ≠ 0 :=
    (map_ne_zero_iff _ (IsLocalization.injective _ P.primeCompl_le_nonZeroDivisors)).2 ha
  rw [eq_valuation_of_isCenteredAt hv h (Localization.AtPrime P), ord_def,
    IsScalarTower.algebraMap_apply A (Localization.AtPrime P) K, ← WithZero.log_inv,
    ← Ring.ordFrac_eq_valuation_inv, Ring.log_ordFrac_algebraMap ha']

end Valuation
