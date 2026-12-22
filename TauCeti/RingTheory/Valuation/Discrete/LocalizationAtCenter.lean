/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Ideal.Height
public import Mathlib.RingTheory.OrderOfVanishing.Noetherian
public import Mathlib.RingTheory.Valuation.Discrete.IsDiscreteValuationRing
public import TauCeti.RingTheory.Valuation.Center
public import TauCeti.RingTheory.Valuation.Discrete.Order
import TauCeti.RingTheory.DedekindDomain.AdicValuation.Basic
import TauCeti.RingTheory.Ideal.Height
import TauCeti.RingTheory.OrderOfVanishing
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

* `IsDiscreteValuationRing.isCenteredAt_valuationSubring_valuation_maximalIdeal`: the valuation of a
  discrete valuation ring `B = A_P` is centred at `P`.
* `Valuation.eq_valuation_of_isCenteredAt`: a surjective valuation centred at `P` is that of `A_P`.
* `Valuation.ord_algebraMap_eq_toNat_ringOrd`: its order on `A` is the order of vanishing along `P`.
* `TauCeti.finite_setOf_ord_ne_zero_of_isCenteredAt`: for a family of valuations centred at the
  primes of height one of a Noetherian domain, only finitely many are nontrivial at a given element.
-/

public section

open scoped WithZero nonZeroDivisors

variable {A K : Type*} [CommRing A] [Field K] [Algebra A K] [IsFractionRing A K]
  {P : Ideal A} [P.IsPrime]

omit [IsFractionRing A K] in
variable (K P) in
/-- **The valuation of a discrete valuation ring `B = A_P` is centred at `P`.** -/
theorem IsDiscreteValuationRing.isCenteredAt_valuationSubring_valuation_maximalIdeal (B : Type*)
    [CommRing B] [IsDomain B] [IsDiscreteValuationRing B] [Algebra A B] [Algebra B K]
    [IsScalarTower A B K] [IsFractionRing B K] [IsLocalization.AtPrime B P] :
    ((IsDiscreteValuationRing.maximalIdeal B).valuation K).valuationSubring.IsCenteredAt P := by
  have h : (IsDiscreteValuationRing.maximalIdeal B).asIdeal.under A = P :=
    IsLocalization.AtPrime.under_maximalIdeal B P
  exact h ▸ ((IsDiscreteValuationRing.maximalIdeal B).isCenteredAt_valuationSubring (K := K)).under

namespace Valuation

/-- A surjective valuation `K → ℤᵐ⁰` centred at `P` is the valuation of `A_P`, if this is a
discrete valuation ring. -/
theorem eq_valuation_of_isCenteredAt (v : Valuation K ℤᵐ⁰) (hv : Function.Surjective v)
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
  exact h.eq (IsDiscreteValuationRing.isCenteredAt_valuationSubring_valuation_maximalIdeal K P B)

/-- **The order at `P` as an order of vanishing.** For a surjective valuation `v : K → ℤᵐ⁰`
centred at `P`, where `A_P` is a discrete valuation ring, the order of a nonzero `a ∈ A` is the
length of `A_P ⧸ a A_P`. -/
theorem ord_algebraMap_eq_toNat_ringOrd [IsDomain A] (v : Valuation K ℤᵐ⁰)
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
  rw [v.eq_valuation_of_isCenteredAt hv h (Localization.AtPrime P), ord_def,
    IsScalarTower.algebraMap_apply A (Localization.AtPrime P) K, ← WithZero.log_inv,
    ← Ring.ordFrac_eq_valuation_inv, TauCeti.Ring.log_ordFrac_algebraMap ha']

end Valuation

/-- Let `A` be a Noetherian domain with fraction field `K`, and `v q` a valuation of `K` centred at
`q` for every prime `q` of height one. Only finitely many of the `v q` are nontrivial at a given
`x ∈ Kˣ`. -/
theorem TauCeti.finite_setOf_ord_ne_zero_of_isCenteredAt [IsDomain A] [IsNoetherianRing A]
    {v : {q : PrimeSpectrum A // q.asIdeal.height = 1} → Valuation K ℤᵐ⁰}
    (hv : ∀ q, (v q).valuationSubring.IsCenteredAt q.val.asIdeal) (x : Kˣ) :
    {q | (v q).ord (x : K) ≠ 0}.Finite := by
  have hfin {a : A} (ha : a ≠ 0) :
      {q : {q : PrimeSpectrum A // q.asIdeal.height = 1} | a ∈ q.val.asIdeal}.Finite :=
    ((Ideal.finite_setOf_mem_of_height_eq_one
      (by simpa [IsDomain.minimalPrimes_eq_singleton_bot] using ha)).preimage
        Subtype.val_injective.injOn).subset fun q hq ↦ ⟨q.property, hq⟩
  obtain ⟨a, b, hb, hx⟩ := IsFractionRing.div_surjective (A := A) (x : K)
  have ha₀ : a ≠ 0 := by
    rintro rfl
    exact x.ne_zero (by rw [← hx, map_zero, zero_div])
  refine ((hfin ha₀).union (hfin (nonZeroDivisors.ne_zero hb))).subset fun q hq ↦ ?_
  by_contra h
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or] at h
  refine hq ?_
  rw [Valuation.ord_def, ← hx, map_div₀, (hv q).apply_algebraMap_eq_one_iff.2 h.1,
    (hv q).apply_algebraMap_eq_one_iff.2 h.2]
  simp
