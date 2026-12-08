/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.LocalProperties.IntegrallyClosed
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.Valuation.ValuationRing
public import TauCeti.RingTheory.Valuation.ValuationRing.Criterion
import Mathlib.Algebra.GCDMonoid.IntegrallyClosed
import Mathlib.Algebra.Polynomial.Expand
import Mathlib.RingTheory.Adjoin.Polynomial.Basic

/-!
# Valuation rings among overrings

An *overring* of a domain `A` with fraction field `K` is a ring between `A` and `K`. This file
relates the valuation rings among the localizations of `A` at primes to those of its overrings,
and to integral closedness of the overrings.

A domain `S` all of whose elements are fractions of a valuation ring `V` mapping to it is a
valuation ring: of the cross products of two such fractions one divides the other in `V`. So if
`B` is an overring of `A` and `q` is a prime of `B` lying over `p` in `A`, the localization `B_q`
is a valuation ring as soon as `A_p` is one, since `A_p` maps to `B_q` and every element of `B_q`
is a fraction of elements of `A`. When every localization of `A` at a prime is a valuation ring,
every overring `B` is therefore integrally closed: its localizations at maximal ideals are valuation
rings.

Conversely, a local domain `R` all of whose overrings are integrally closed is a valuation ring.
For `x ∈ K`, the overring `R[x ^ 2]` is integrally closed and contains `x ^ 2`, so it contains `x`:
`x = q(x ^ 2)` for a polynomial `q` over `R`. Then `x` is a root of `X - q(X ^ 2)`, whose
coefficient of `X` is `1`, and Kaplansky's criterion
(`ValuationRing.of_forall_exists_isUnit_coeff_aeval_eq_zero`) applies.

These are the local steps of the characterization of Prüfer domains as the domains all of whose
overrings are integrally closed, or Prüfer.

## Main results

* `TauCeti.ValuationRing.of_forall_exists_algebraMap_mul_eq`: a domain whose elements are fractions
  of elements of a valuation ring mapping to it is a valuation ring.
* `Ideal.valuationRing_localizationAtPrime_of_under`: for an overring `B` of `A` and a prime `q`
  of `B`, if `A` localized at `q ∩ A` is a valuation ring, so is `B` localized at `q`.
* `TauCeti.isIntegrallyClosed_of_forall_valuationRing_localizationAtPrime`: if every localization
  of `A` at a prime is a valuation ring, every overring of `A` is integrally closed.
* `TauCeti.valuationRing_of_forall_isIntegrallyClosed`: a local domain all of whose overrings are
  integrally closed is a valuation ring.

## References

* F. Gotti, *Ideal theory and Prüfer domains: Prüfer domains II*, lecture notes, MIT,
  Proposition 4 and Theorem 7.
-/

public section

open Polynomial

namespace TauCeti

/-- A domain `S` all of whose elements are fractions `a / b` of elements of a valuation ring `V`
mapping to it, with `b` nonzero in `S`, is a valuation ring. For instance every ring between a
valuation ring and its fraction field is one. -/
theorem ValuationRing.of_forall_exists_algebraMap_mul_eq {V S : Type*} [CommSemiring V]
    [PreValuationRing V] [CommRing S] [IsDomain S] [Algebra V S]
    (h : ∀ s : S, ∃ a b : V, algebraMap V S b ≠ 0 ∧ algebraMap V S b * s = algebraMap V S a) :
    _root_.ValuationRing S := by
  suffices PreValuationRing S from {}
  refine PreValuationRing.iff_dvd_total.mpr ⟨fun s t ↦ ?_⟩
  obtain ⟨a, b, hb, hs⟩ := h s
  obtain ⟨c, d, hd, ht⟩ := h t
  -- one of the cross products `a d` and `c b` divides the other in `V`
  rcases _root_.ValuationRing.dvd_total (a * d) (c * b) with ⟨e, he⟩ | ⟨e, he⟩
  · have he' := congrArg (algebraMap V S) he
    simp only [map_mul] at he'
    refine .inl ⟨algebraMap V S e, mul_left_cancel₀ (mul_ne_zero hb hd) ?_⟩
    linear_combination algebraMap V S b * ht - algebraMap V S d * algebraMap V S e * hs + he'
  · have he' := congrArg (algebraMap V S) he
    simp only [map_mul] at he'
    refine .inr ⟨algebraMap V S e, mul_left_cancel₀ (mul_ne_zero hb hd) ?_⟩
    linear_combination algebraMap V S d * hs - algebraMap V S b * algebraMap V S e * ht + he'

end TauCeti

variable {A B : Type*} [CommRing A] [IsDomain A] [CommRing B] [Algebra A B]

/-- Let `B` be a domain between `A` and its fraction field `K`, and `q` a prime of `B`. If the
localization of `A` at `q ∩ A` is a valuation ring, so is the localization of `B` at `q`. -/
theorem Ideal.valuationRing_localizationAtPrime_of_under [IsDomain B] (q : Ideal B) [q.IsPrime]
    (K : Type*) [Field K] [Algebra A K] [Algebra B K] [IsScalarTower A B K] [IsFractionRing A K]
    [FaithfulSMul B K] [ValuationRing (Localization.AtPrime (q.under A))] :
    ValuationRing (Localization.AtPrime q) := by
  let := Localization.AtPrime.algebraOfLiesOver (q.under A) q
  have hAB : Function.Injective (algebraMap A B) := fun x y hxy ↦
    IsFractionRing.injective A K <| by simp only [IsScalarTower.algebraMap_apply A B K, hxy]
  -- every element `y` of `B` is a fraction of elements of `A`: `d y = a`
  have frac (y : B) : ∃ a d : A, d ≠ 0 ∧ algebraMap A B d * y = algebraMap A B a := by
    obtain ⟨a, d, hd, h⟩ := IsFractionRing.div_surjective (A := A) (algebraMap B K y)
    refine ⟨a, d, nonZeroDivisors.ne_zero hd, FaithfulSMul.algebraMap_injective B K ?_⟩
    rw [map_mul, ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply, ← h,
      mul_div_cancel₀ _ (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hd)]
  refine TauCeti.ValuationRing.of_forall_exists_algebraMap_mul_eq
    (V := Localization.AtPrime (q.under A)) fun s ↦ ?_
  -- `s = x / t` with `x, t ∈ B`, and `d x = a`, `e t = c` with `a, c, d, e ∈ A`; then
  -- `(d c) s = e a`
  obtain ⟨⟨x, t⟩, rfl⟩ := IsLocalization.mk'_surjective q.primeCompl s
  obtain ⟨a, d, hd, hx⟩ := frac x
  obtain ⟨c, e, he, ht⟩ := frac t
  refine ⟨algebraMap A _ (e * a), algebraMap A _ (d * c), ?_, ?_⟩ <;>
    simp only [← IsScalarTower.algebraMap_apply]
  · have ht0 : (t : B) ≠ 0 := fun h0 ↦ t.property (h0 ▸ q.zero_mem)
    rw [IsScalarTower.algebraMap_apply A B, map_mul, ← ht,
      map_ne_zero_iff _ (IsLocalization.injective _ q.primeCompl_le_nonZeroDivisors)]
    exact mul_ne_zero ((map_ne_zero_iff _ hAB).2 hd)
      (mul_ne_zero ((map_ne_zero_iff _ hAB).2 he) ht0)
  · have hx' := congrArg (algebraMap B (Localization.AtPrime q)) hx
    have ht' := congrArg (algebraMap B (Localization.AtPrime q)) ht
    have hs := IsLocalization.mk'_spec (Localization.AtPrime q) x t
    simp only [map_mul, ← IsScalarTower.algebraMap_apply] at hx' ht' ⊢
    linear_combination -(algebraMap A (Localization.AtPrime q) d *
        IsLocalization.mk' (Localization.AtPrime q) x t) * ht' +
      algebraMap A (Localization.AtPrime q) d * algebraMap A (Localization.AtPrime q) e * hs +
      algebraMap A (Localization.AtPrime q) e * hx'

namespace TauCeti

/-- If every localization of `A` at a prime is a valuation ring, then every domain `B` between `A`
and its fraction field `K` is integrally closed. -/
theorem isIntegrallyClosed_of_forall_valuationRing_localizationAtPrime (K : Type*) [Field K]
    [Algebra A K] [Algebra B K] [IsScalarTower A B K] [IsFractionRing A K] [FaithfulSMul B K]
    (h : ∀ (p : Ideal A) [p.IsPrime], ValuationRing (Localization.AtPrime p)) :
    IsIntegrallyClosed B := by
  have : IsDomain B := (FaithfulSMul.algebraMap_injective B K).isDomain
  refine IsIntegrallyClosed.of_localization_maximal fun q _ hq ↦ ?_
  have := h (q.under A)
  have := q.valuationRing_localizationAtPrime_of_under (A := A) K
  infer_instance

/-- A local domain `R` with fraction field `K` all of whose overrings, the subalgebras of `K`, are
integrally closed is a valuation ring. -/
theorem valuationRing_of_forall_isIntegrallyClosed {R K : Type*} [CommRing R] [IsDomain R]
    [IsLocalRing R] [Field K] [Algebra R K] [IsFractionRing R K]
    (h : ∀ T : Subalgebra R K, IsIntegrallyClosed T) : ValuationRing R := by
  have : IsIntegrallyClosed R :=
    (h ⊥).of_equiv (Algebra.botEquivOfInjective (IsFractionRing.injective R K)).toRingEquiv
  refine ValuationRing.of_forall_exists_isUnit_coeff_aeval_eq_zero (K := K) fun x ↦ ?_
  -- `x` lies in the integrally closed overring `R[x ^ 2]`, so `x = q(x ^ 2)` for some `q`
  have hx : x ∈ Algebra.adjoin R {x ^ 2} := by
    have := h (Algebra.adjoin R {x ^ 2})
    obtain ⟨y, hy⟩ := IsIntegrallyClosed.exists_algebraMap_eq_of_pow_mem_subalgebra two_pos
      (Algebra.subset_adjoin rfl : x ^ 2 ∈ Algebra.adjoin R {x ^ 2})
    have hy' : (y : K) = x := hy
    simpa only [hy'] using y.property
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hx
  obtain ⟨q, hq⟩ := hx
  -- `x` is a root of `X - q(X ^ 2)`, whose coefficient of `X` is `1`
  refine ⟨X - expand R 2 q, ⟨1, ?_⟩, ?_⟩
  · simp [coeff_expand two_pos]
  · rw [map_sub, aeval_X, expand_aeval]
    exact sub_eq_zero.2 hq.symm

end TauCeti
