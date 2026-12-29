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
import Mathlib.RingTheory.Ideal.Colon
import TauCeti.RingTheory.DedekindDomain.AdicValuation.Basic
import TauCeti.RingTheory.Ideal.Height
import TauCeti.RingTheory.Ideal.PrimeAvoidance
import TauCeti.RingTheory.Localization.AtPrime.FractionRing
import TauCeti.RingTheory.OrderOfVanishing.Basic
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

* `ValuationSubring.IsCenteredAt.ord_algebraMap_eq_zero`: a valuation `L → ℤᵐ⁰` centred at `P` has
  order zero at the elements outside `P`.
* `IsDiscreteValuationRing.isCenteredAt_valuationSubring_valuation_maximalIdeal`: the valuation of a
  discrete valuation ring `B = A_P` is centred at `P`.
* `Valuation.eq_valuation_of_isCenteredAt`: a surjective valuation centred at `P` is that of `A_P`.
* `Valuation.ord_algebraMap_eq_toNat_ringOrd`: its order on `A` is the order of vanishing along `P`.
* `TauCeti.finite_setOf_ord_ne_zero_of_isCenteredAt`: for a family of valuations centred at the
  primes of height one of a Noetherian domain, only finitely many are nontrivial at a given element.
* `IsDedekindDomain.HeightOneSpectrum.finite_setOf_ord_valuation_ne_zero`: an element of the
  fraction field of a Dedekind domain has nonzero order at only finitely many primes.
* `TauCeti.exists_eq_div_of_isCenteredAt`: an element without zeros or poles at finitely many of
  them is a fraction of elements of `A` outside the corresponding primes.
* `TauCeti.exists_ord_eq_one_of_isCenteredAt`: some element without poles has a simple zero at one
  of them and no zero at finitely many others.
-/

public section

open scoped WithZero

/-- A valuation centred at `P` has order zero at the elements outside `P`. -/
theorem ValuationSubring.IsCenteredAt.ord_algebraMap_eq_zero {B L : Type*} [CommRing B] [Field L]
    [Algebra B L] {P : Ideal B} {v : Valuation L ℤᵐ⁰} (h : v.valuationSubring.IsCenteredAt P)
    {b : B} (hb : b ∉ P) : v.ord (algebraMap B L b) = 0 := by
  rw [Valuation.ord_def, h.apply_algebraMap_eq_one_iff.2 hb, WithZero.log_one, neg_zero]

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
  obtain ⟨a, b, hb, hx⟩ := IsFractionRing.div_surjective (A := A) (x : K)
  have ha₀ : a ≠ 0 := by
    rintro rfl
    exact x.ne_zero (by rw [← hx, map_zero, zero_div])
  refine ((Ideal.finite_setOf_height_eq_one_and_mem_of_ne_zero ha₀).union
    (Ideal.finite_setOf_height_eq_one_and_mem_of_ne_zero (nonZeroDivisors.ne_zero hb))).subset
      fun q hq ↦ ?_
  by_contra h
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or] at h
  refine hq ?_
  rw [← hx, (v q).ord_div (Ideal.algebraMap_ne_zero_of_notMem h.1)
    (Ideal.algebraMap_ne_zero_of_notMem h.2), (hv q).ord_algebraMap_eq_zero h.1,
    (hv q).ord_algebraMap_eq_zero h.2, sub_zero]

/-- An element of the fraction field of a Dedekind domain has nonzero order at only finitely many
primes. -/
theorem IsDedekindDomain.HeightOneSpectrum.finite_setOf_ord_valuation_ne_zero
    [IsDedekindDomain A] (x : K) :
    {p : IsDedekindDomain.HeightOneSpectrum A | (p.valuation K).ord x ≠ 0}.Finite := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  -- The nonzero primes of `A` are its primes of height one, and the valuation ring at such a prime
  -- is centred at it.
  have h1 (p : IsDedekindDomain.HeightOneSpectrum A) : p.asIdeal.height = 1 :=
    le_antisymm
      (WithBot.coe_le_coe.1 <| Ideal.height_le_ringKrullDim_of_isPrime.trans
        (Order.krullDimLE_iff 1 _ |>.1 inferInstance))
      (Order.one_le_iff_pos.2 (pos_iff_ne_zero.2 (Ideal.height_eq_zero_iff_eq_bot.not.2 p.ne_bot)))
  let toPrime (p : IsDedekindDomain.HeightOneSpectrum A) :
      {q : PrimeSpectrum A // q.asIdeal.height = 1} := ⟨⟨p.asIdeal, p.isPrime⟩, h1 p⟩
  let ofPrime (q : {q : PrimeSpectrum A // q.asIdeal.height = 1}) :
      IsDedekindDomain.HeightOneSpectrum A :=
    ⟨q.val.asIdeal, q.val.isPrime, Ideal.ne_bot_of_height_eq_one q.property⟩
  have hinj : Function.Injective toPrime := fun p q h ↦
    IsDedekindDomain.HeightOneSpectrum.ext (congrArg (fun q ↦ q.val.asIdeal) h)
  -- `ofPrime (toPrime p)` is `p` by definition.
  exact (TauCeti.finite_setOf_ord_ne_zero_of_isCenteredAt
    (fun q ↦ (ofPrime q).isCenteredAt_valuationSubring) (Units.mk0 x hx)).preimage hinj.injOn

/-- Let `A` be a domain with fraction field `K`, and `v q` a valuation of `K` centred at `q` for
every prime `q` of height one, where the localizations `A_q` are valuation rings. An element
`x ∈ Kˣ` without zeros or poles at the `v q` for `q` in a finite set `T` is a fraction `a / b` of
elements of `A` lying in none of the primes in `T`. -/
theorem TauCeti.exists_eq_div_of_isCenteredAt [IsDomain A]
    [∀ q : {q : PrimeSpectrum A // q.asIdeal.height = 1},
      PreValuationRing (Localization.AtPrime q.val.asIdeal)]
    {v : {q : PrimeSpectrum A // q.asIdeal.height = 1} → Valuation K ℤᵐ⁰}
    (hv : ∀ q, (v q).valuationSubring.IsCenteredAt q.val.asIdeal) (x : Kˣ)
    {T : Set {q : PrimeSpectrum A // q.asIdeal.height = 1}} (hT : T.Finite)
    (hx : ∀ q ∈ T, (v q).ord (x : K) = 0) :
    ∃ a b : A, a ≠ 0 ∧ b ≠ 0 ∧ (x : K) = algebraMap A K a / algebraMap A K b ∧
      ∀ q ∈ T, a ∉ q.val.asIdeal ∧ b ∉ q.val.asIdeal := by
  have hv1 (q) (hq : q ∈ T) : v q (x : K) = 1 := by
    rw [(v q).valuation_eq_exp_neg_ord ((v q).ne_zero_iff.2 x.ne_zero), hx q hq, neg_zero,
      WithZero.exp_zero]
  -- the ideal of denominators of `x`
  let I : Ideal A := (1 : Submodule A K).colon {(x : K)}
  have hI {b : A} : b ∈ I ↔ ∃ a, algebraMap A K a = (x : K) * algebraMap A K b := by
    rw [Submodule.mem_colon_singleton, Submodule.mem_one, Algebra.smul_def, mul_comm]
  have hfrac {a s : A} (hs : s ≠ 0) (h : (x : K) = algebraMap A K a / algebraMap A K s) :
      s ∈ I :=
    hI.2 ⟨a, ((eq_div_iff ((map_ne_zero_iff _ (IsFractionRing.injective A K)).2 hs)).1 h).symm⟩
  -- it is contained neither in zero nor in the given primes
  obtain ⟨b, hbI, hb₀, hbT⟩ := Ideal.exists_mem_notMem_of_finite (I := I) (J := ⊥) hT
    (fun q _ ↦ q.val.isPrime) (fun hle ↦ by
      obtain ⟨a, s, hs, h⟩ := IsFractionRing.div_surjective (A := A) (x : K)
      exact nonZeroDivisors.ne_zero hs (hle (hfrac (nonZeroDivisors.ne_zero hs) h.symm)))
    fun q hq hle ↦ by
      obtain ⟨a, s, hs, h⟩ := (hv q).exists_eq_mul_inv (hv1 q hq).le
      exact hs (hle (hfrac (fun h ↦ hs (h ▸ zero_mem _)) (h.trans (div_eq_mul_inv _ _).symm)))
  obtain ⟨a, hab⟩ := hI.1 hbI
  replace hab := hab.symm
  have hbK : algebraMap A K b ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective A K)).2 hb₀
  have ha₀ : a ≠ 0 := by
    rintro rfl
    exact mul_ne_zero x.ne_zero hbK (by rw [hab, map_zero])
  refine ⟨a, b, ha₀, hb₀, eq_div_of_mul_eq hbK hab, fun q hq ↦ ⟨?_, hbT q hq⟩⟩
  rw [← (hv q).apply_algebraMap_eq_one_iff, ← hab, map_mul, hv1 q hq,
    (hv q).apply_algebraMap_eq_one_iff.2 (hbT q hq), one_mul]

/-- Let `A` be a domain with fraction field `K`, and `v q` a valuation of `K` centred at `q` for
every prime `q` of height one. If `A_q` is a valuation ring and `v q` is surjective, some `t ∈ Kˣ`
without poles has a simple zero at `v q` and no zero at `v p` for the primes `p ≠ q` in a finite
set `T`. This is the approximation hypothesis of
`TauCeti.IsSteinbergPairing.eq_zero_of_forall_ord_eq_zero_or_ord_eq_zero`. -/
theorem TauCeti.exists_ord_eq_one_of_isCenteredAt [IsDomain A]
    {v : {q : PrimeSpectrum A // q.asIdeal.height = 1} → Valuation K ℤᵐ⁰}
    (hv : ∀ q, (v q).valuationSubring.IsCenteredAt q.val.asIdeal)
    {q : {q : PrimeSpectrum A // q.asIdeal.height = 1}}
    [PreValuationRing (Localization.AtPrime q.val.asIdeal)] (hsurj : Function.Surjective (v q))
    {T : Set {q : PrimeSpectrum A // q.asIdeal.height = 1}} (hT : T.Finite) :
    ∃ t : Kˣ, (∀ p, 0 ≤ (v p).ord (t : K)) ∧ (v q).ord (t : K) = 1 ∧
      ∀ p ∈ T, p ≠ q → (v p).ord (t : K) = 0 := by
  -- the ideal of the elements of order at least two at `q`
  let I : Ideal A :=
    ((v q).ltIdeal (Units.mk0 (WithZero.exp (-1)) WithZero.exp_ne_zero)).comap
      ((algebraMap A K).codRestrict (v q).integer
        fun a ↦ (Valuation.mem_integer_iff _ _).2 ((hv q).apply_algebraMap_le_one a))
  have hI (a : A) : a ∈ I ↔ v q (algebraMap A K a) < WithZero.exp (-1) := by
    rw [Ideal.mem_comap, Valuation.mem_ltIdeal_iff, Units.val_mk0, RingHom.codRestrict_apply]
  -- `q` is contained neither in `I` nor in the other primes
  obtain ⟨a, haq, haI, haT⟩ := Ideal.exists_mem_notMem_of_finite (I := q.val.asIdeal) (J := I)
    (hT.subset Set.sdiff_subset : (T \ {q}).Finite) (fun p _ ↦ p.val.isPrime) (fun hle ↦ by
      obtain ⟨x, hx⟩ := hsurj (WithZero.exp (-1))
      have hx1 : v q x < 1 := by rw [hx, ← WithZero.exp_zero, WithZero.exp_lt_exp]; omega
      obtain ⟨a, s, hs, rfl⟩ := (hv q).exists_eq_mul_inv hx1.le
      rw [map_mul, map_inv₀, (hv q).apply_algebraMap_eq_one_iff.2 hs, inv_one, mul_one] at hx hx1
      exact ((hI a).1 (hle ((hv q).apply_algebraMap_lt_one_iff.1 hx1))).ne hx)
    fun p hp hle ↦ by
      refine hp.2 (Subtype.ext (PrimeSpectrum.ext ?_))
      refine (Ideal.eq_of_le_of_height_le_one (fun h ↦ ?_) hle p.property.le).symm
      rw [IsDomain.minimalPrimes_eq_singleton_bot] at h
      exact Ideal.ne_bot_of_height_eq_one q.property h
  rw [hI] at haI
  have ha₂ : v q (algebraMap A K a) ≠ 0 := fun h ↦ haI (by simp [h])
  refine ⟨Units.mk0 _ ((v q).ne_zero_iff.1 ha₂), fun p ↦ ?_, ?_, fun p hp hpq ↦ ?_⟩
  · exact (v p).mem_valuationSubring_iff_ord_nonneg.1 ((hv p).algebraMap_mem a)
  · have ha₁ := (hv q).apply_algebraMap_lt_one_iff.2 haq
    rw [Units.val_mk0, Valuation.ord_def]
    rw [← WithZero.exp_log ha₂, WithZero.exp_lt_exp] at haI
    rw [← WithZero.exp_log ha₂, ← WithZero.exp_zero, WithZero.exp_lt_exp] at ha₁
    omega
  · exact (hv p).ord_algebraMap_eq_zero (haT p ⟨hp, hpq⟩)
