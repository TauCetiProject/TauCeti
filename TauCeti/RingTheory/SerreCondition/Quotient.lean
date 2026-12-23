/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
public import TauCeti.RingTheory.SerreCondition.Basic
import TauCeti.RingTheory.RegularLocalRing.OfQuotient
import TauCeti.RingTheory.SerreCondition.Normal

/-!
# Serre's conditions and the quotient by a nonzerodivisor

Let `b` be a nonzerodivisor of a Noetherian ring `R`. The local ring of `R ⧸ (b)` at a prime `Q` is
`R_p ⧸ (b)`, where `p ∋ b` is the preimage of `Q`, and passing from `R_p` to `R_p ⧸ (b)` lowers both
the dimension and the depth by exactly one. So Serre's condition `(S_n)` for `R ⧸ (b)` is the
condition `(S_{n+1})` for `R` at the primes containing `b`. In particular `(S_{n+1})` passes from
`R` to `(S_n)` on `R ⧸ (b)`, and conversely `(S_n)` on `R ⧸ (b)` gives `(S_{n+1})` on `R` as soon as
`R` satisfies it at the primes not containing `b`.

A Noetherian local ring is regular once its quotient by a nonzerodivisor is, so `(R_n)` for
`R ⧸ (b)` likewise gives `(R_{n+1})` for `R` at the primes containing `b`. Here there is no
converse: `k[x]` is regular, while `k[x] ⧸ (x ^ 2)` does not satisfy `(R_0)`.

Reducedness is `(R_0) + (S_1)` and normality is `(R_1) + (S_2)`. So if `R ⧸ (b)` is reduced and `R`
is normal at the primes not containing `b`, then `R` is normal. This is how a flat algebra over a
discrete valuation ring with uniformizer `b` is seen to be normal from its two fibres.

## Main results

* `TauCeti.height_eq_height_quotient_span_singleton_add_one`: a prime of `R` under a prime `Q` of
  `R ⧸ (b)` has height `ht Q + 1`.
* `Module.satisfiesSerreS_quotient_span_singleton_iff`: `(S_n)` for `R ⧸ (b)` is `(S_{n+1})` for `R`
  at the primes containing `b`.
* `Module.SatisfiesSerreS.quotient_span_singleton`: if `R` satisfies `(S_{n+1})`, then `R ⧸ (b)`
  satisfies `(S_n)`.
* `Module.SatisfiesSerreS.of_quotient_span_singleton` and
  `Ring.SatisfiesSerreR.of_quotient_span_singleton`: `(S_{n+1})` and `(R_{n+1})` for `R` follow from
  `(S_n)` and `(R_n)` for `R ⧸ (b)` and the conditions at the primes of `R` not containing `b`.
* `TauCeti.forall_isDomain_and_isIntegrallyClosed_of_isReduced_quotient`: if `R ⧸ (b)` is reduced
  and `R` is normal at the primes not containing `b`, then `R` is normal.

## References

* [Stacks Project, Definition 10.157.1](https://stacks.math.columbia.edu/tag/031P), Serre's
  conditions `(R_n)` and `(S_n)`.
* [Stacks Project, Lemma 10.157.3](https://stacks.math.columbia.edu/tag/031R) and
  [Lemma 10.157.4](https://stacks.math.columbia.edu/tag/031S), Serre's criteria for reducedness and
  normality.
-/

public section

universe u

open Ideal IsLocalRing nonZeroDivisors

variable {R : Type u} [CommRing R]

/-- The local ring of `R ⧸ (b)` at a prime `Q` over `p` is the quotient by `b` of `R_p`. -/
private noncomputable def localizationQuotientEquiv (b : R) (p : Ideal R) [p.IsPrime]
    (Q : Ideal (R ⧸ span {b})) [Q.IsPrime] [Q.LiesOver p] :
    Localization.AtPrime Q ≃+*
      Localization.AtPrime p ⧸ span {algebraMap R (Localization.AtPrime p) b} :=
  let B := Localization.AtPrime p
  have : IsLocalization.AtPrime (B ⧸ (span {b}).map (algebraMap R B)) Q := by
    rw [IsLocalization.AtPrime,
      ← algebraMapSubmonoid_primeCompl_of_liesOver_surjective Q p Ideal.Quotient.mk_surjective]
    infer_instance
  (IsLocalization.algEquiv Q.primeCompl (Localization.AtPrime Q)
    (B ⧸ (span {b}).map (algebraMap R B))).toRingEquiv.trans
      (quotEquivOfEq (by rw [map_span, Set.image_singleton]))

private lemma mem_of_liesOver_quotient (b : R) (p : Ideal R) (Q : Ideal (R ⧸ span {b}))
    [Q.LiesOver p] : b ∈ p := by
  simp [Q.over_def p]

/-- A prime of `R` containing `b` lies under a prime of `R ⧸ (b)`. -/
private lemma exists_liesOver_quotient {b : R} {p : Ideal R} [p.IsPrime] (hbp : b ∈ p) :
    ∃ Q : Ideal (R ⧸ span {b}), Q.IsPrime ∧ Q.LiesOver p := by
  have hle : RingHom.ker (Ideal.Quotient.mk (span {b})) ≤ p := by simpa using hbp
  refine ⟨_, map_isPrime_of_surjective Ideal.Quotient.mk_surjective hle, ⟨?_⟩⟩
  rw [under_def, Ideal.Quotient.algebraMap_eq,
    comap_map_of_surjective' _ Ideal.Quotient.mk_surjective, sup_eq_left.mpr hle]

variable [IsNoetherianRing R] {n : ℕ} {b : R}

private lemma ringKrullDim_localization_of_liesOver (hb : b ∈ R⁰) (p : Ideal R) [p.IsPrime]
    (Q : Ideal (R ⧸ span {b})) [Q.IsPrime] [Q.LiesOver p] :
    ringKrullDim (Localization.AtPrime p) = ringKrullDim (Localization.AtPrime Q) + 1 := by
  rw [ringKrullDim_eq_of_ringEquiv (localizationQuotientEquiv b p Q),
    ringKrullDim_quotient_span_singleton_succ_eq_ringKrullDim_of_mem_nonZeroDivisors
      (IsLocalization.nonZeroDivisors_le_comap p.primeCompl (Localization.AtPrime p) hb)
      ((IsLocalization.AtPrime.to_map_mem_maximal_iff _ p b).mpr (mem_of_liesOver_quotient b p Q))]

private lemma depth_localization_of_liesOver (hb : b ∈ R⁰) (p : Ideal R) [p.IsPrime]
    (Q : Ideal (R ⧸ span {b})) [Q.IsPrime] [Q.LiesOver p] :
    depth (ModuleCat.of (Localization.AtPrime p) (Localization.AtPrime p)) =
      depth (ModuleCat.of (Localization.AtPrime Q) (Localization.AtPrime Q)) + 1 := by
  have := (localizationQuotientEquiv b p Q).isLocalRing
  have hreg := IsLocalization.nonZeroDivisors_le_comap p.primeCompl (Localization.AtPrime p) hb
  rw [(localizationQuotientEquiv b p Q).depth_self_eq,
    depth_quotient_span_singleton_add_one_eq_depth
      (isRegular_iff_mem_nonZeroDivisors.mpr hreg).isSMulRegular
      ((IsLocalization.AtPrime.to_map_mem_maximal_iff _ p b).mpr (mem_of_liesOver_quotient b p Q))]

/-- For a nonzerodivisor `b` of a Noetherian ring `R`, a prime of `R` lying under a prime `Q` of
`R ⧸ (b)` has height `ht Q + 1`. -/
theorem TauCeti.height_eq_height_quotient_span_singleton_add_one (hb : b ∈ R⁰) (p : Ideal R)
    [p.IsPrime] (Q : Ideal (R ⧸ span {b})) [Q.IsPrime] [Q.LiesOver p] :
    p.height = Q.height + 1 := by
  have h := ringKrullDim_localization_of_liesOver hb p Q
  rw [IsLocalization.AtPrime.ringKrullDim_eq_height Q (Localization.AtPrime Q),
    IsLocalization.AtPrime.ringKrullDim_eq_height p (Localization.AtPrime p)] at h
  exact_mod_cast h

namespace Module

/-- **Serre's condition for the quotient by a nonzerodivisor.** Let `b` be a nonzerodivisor of a
Noetherian ring `R`. Then `R ⧸ (b)` satisfies `(S_n)` if and only if
`depth R_p ≥ min (n + 1, dim R_p)` for every prime `p` of `R` containing `b`. -/
theorem satisfiesSerreS_quotient_span_singleton_iff (hb : b ∈ R⁰) :
    SatisfiesSerreS n (R ⧸ span {b}) (R ⧸ span {b}) ↔ ∀ (p : Ideal R) [p.IsPrime], b ∈ p →
      min ((n + 1 : ℕ) : WithBot ℕ∞) (ringKrullDim (Localization.AtPrime p)) ≤
        (depth (ModuleCat.of (Localization.AtPrime p) (Localization.AtPrime p)) : WithBot ℕ∞) := by
  -- Passing from `R_p` to `R_p ⧸ (b)` lowers both sides of the bound by one.
  have key (p : Ideal R) [p.IsPrime] (Q : Ideal (R ⧸ span {b})) [Q.IsPrime] [Q.LiesOver p] :
      min ((n + 1 : ℕ) : WithBot ℕ∞) (ringKrullDim (Localization.AtPrime p)) ≤
          (depth (ModuleCat.of (Localization.AtPrime p) (Localization.AtPrime p)) : WithBot ℕ∞) ↔
        min (n : WithBot ℕ∞) (ringKrullDim (Localization.AtPrime Q)) ≤
          (depth (ModuleCat.of (Localization.AtPrime Q) (Localization.AtPrime Q)) :
            WithBot ℕ∞) := by
    rw [ringKrullDim_localization_of_liesOver hb p Q, depth_localization_of_liesOver hb p Q,
      Nat.cast_add, Nat.cast_one, WithBot.coe_add, WithBot.coe_one, min_add_add_right,
      ENat.WithBot.add_le_add_one_right_iff]
  rw [satisfiesSerreS_self_iff]
  refine ⟨fun h p _ hbp ↦ ?_, fun h Q _ ↦
    (key (Q.under R) Q).mp (h _ (mem_of_liesOver_quotient b _ Q))⟩
  obtain ⟨Q, _, _⟩ := exists_liesOver_quotient hbp
  exact (key p Q).mpr (h Q)

/-- If a Noetherian ring `R` satisfies `(S_{n+1})` and `b` is a nonzerodivisor of `R`, then
`R ⧸ (b)` satisfies `(S_n)`. -/
theorem SatisfiesSerreS.quotient_span_singleton (h : SatisfiesSerreS (n + 1) R R) (hb : b ∈ R⁰) :
    SatisfiesSerreS n (R ⧸ span {b}) (R ⧸ span {b}) :=
  (satisfiesSerreS_quotient_span_singleton_iff hb).mpr fun p _ _ ↦
    satisfiesSerreS_self_iff.mp h p

/-- Let `b` be a nonzerodivisor of a Noetherian ring `R`. If `R ⧸ (b)` satisfies `(S_n)`, and the
depth bound of `(S_{n+1})` holds for `R` at the primes not containing `b`, then `R` satisfies
`(S_{n+1})`. -/
theorem SatisfiesSerreS.of_quotient_span_singleton
    (h : SatisfiesSerreS n (R ⧸ span {b}) (R ⧸ span {b})) (hb : b ∈ R⁰)
    (h' : ∀ (p : Ideal R) [p.IsPrime], b ∉ p →
      min ((n + 1 : ℕ) : WithBot ℕ∞) (ringKrullDim (Localization.AtPrime p)) ≤
        (depth (ModuleCat.of (Localization.AtPrime p) (Localization.AtPrime p)) : WithBot ℕ∞)) :
    SatisfiesSerreS (n + 1) R R :=
  satisfiesSerreS_self_iff.mpr fun p _ ↦ by
    by_cases hbp : b ∈ p
    · exact (satisfiesSerreS_quotient_span_singleton_iff hb).mp h p hbp
    · exact h' p hbp

end Module

/-- Let `b` be a nonzerodivisor of a Noetherian ring `R`. If `R ⧸ (b)` satisfies `(R_n)`, and `R` is
regular at the primes of height at most `n + 1` not containing `b`, then `R` satisfies
`(R_{n+1})`. -/
theorem Ring.SatisfiesSerreR.of_quotient_span_singleton (h : Ring.SatisfiesSerreR n (R ⧸ span {b}))
    (hb : b ∈ R⁰) (h' : ∀ (p : Ideal R) [p.IsPrime], b ∉ p → p.height ≤ (n + 1 : ℕ) →
      IsRegularLocalRing (Localization.AtPrime p)) : Ring.SatisfiesSerreR (n + 1) R :=
  Ring.satisfiesSerreR_iff.mpr fun p _ hp ↦ by
    by_cases hbp : b ∈ p
    · obtain ⟨Q, _, hQ⟩ := exists_liesOver_quotient hbp
      rw [TauCeti.height_eq_height_quotient_span_singleton_add_one hb p Q, Nat.cast_add,
        Nat.cast_one, ENat.add_le_add_iff_right ENat.one_ne_top] at hp
      have := Ring.satisfiesSerreR_iff.mp h Q hp
      obtain rfl : p = Q.comap (Ideal.Quotient.mk (span {b})) := hQ.over
      exact TauCeti.IsRegularLocalRing.localization_of_quotient_nonZeroDivisor hb Q
    · exact h' p hbp hp

namespace TauCeti

/-- **Normality from a reduced quotient.** Let `b` be a nonzerodivisor of a Noetherian ring `R` such
that `R ⧸ (b)` is reduced. If the localizations of `R` at the primes not containing `b` are
integrally closed domains, then so are its localizations at all primes. By Serre's criteria, `(R₀)`
and `(S₁)` for `R ⧸ (b)` give `(R₁)` and `(S₂)` for `R`. -/
theorem forall_isDomain_and_isIntegrallyClosed_of_isReduced_quotient
    [IsReduced (R ⧸ span {b})] (hb : b ∈ R⁰) (h : ∀ (p : Ideal R) [p.IsPrime], b ∉ p →
      IsDomain (Localization.AtPrime p) ∧ IsIntegrallyClosed (Localization.AtPrime p))
    (p : Ideal R) [p.IsPrime] :
    IsDomain (Localization.AtPrime p) ∧ IsIntegrallyClosed (Localization.AtPrime p) := by
  have := isNoetherianRing_of_surjective R _ _ (Ideal.Quotient.mk_surjective (I := span {b}))
  obtain ⟨hR, hS⟩ := isReduced_iff_satisfiesSerreR_zero_and_satisfiesSerreS_one.mp
    (inferInstance : IsReduced (R ⧸ span {b}))
  refine forall_isDomain_and_isIntegrallyClosed_iff_satisfiesSerreR_one_and_satisfiesSerreS_two.mpr
    ⟨hR.of_quotient_span_singleton hb fun q _ hbq hq ↦ ?_,
      hS.of_quotient_span_singleton hb fun q _ hbq ↦ ?_⟩ p <;>
  obtain ⟨_, _⟩ := h q hbq
  · refine isRegularLocalRing_of_isIntegrallyClosed_of_ringKrullDim_le_one ?_
    rw [IsLocalization.AtPrime.ringKrullDim_eq_height q]
    exact_mod_cast hq
  · exact min_two_ringKrullDim_le_depth_of_isIntegrallyClosed

end TauCeti
