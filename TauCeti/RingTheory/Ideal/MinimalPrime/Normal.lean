/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.LocalProperties.IntegrallyClosed
public import Mathlib.RingTheory.LocalProperties.Reduced
public import Mathlib.RingTheory.SurjectiveOnStalks
public import TauCeti.RingTheory.Ideal.MinimalPrime.Pi

/-!
# Decomposition of a normal ring by its minimal primes

Let `A` be a commutative ring whose localizations at maximal ideals are domains. Then `A` is
reduced and its minimal primes are pairwise comaximal. If there are only finitely many of them,
for instance when `A` is noetherian, then `A` is the product of the quotients `A ⧸ p` by the
minimal primes `p`. If the localizations are moreover integrally closed, then so is each factor.
Hence a noetherian normal ring is a finite product of normal domains
([Stacks, Tag 030C](https://stacks.math.columbia.edu/tag/030C)).

## Main results

* `Ideal.pairwise_isCoprime_minimalPrimes`: the minimal primes are pairwise comaximal.
* `Ideal.ringEquivPiQuotientMinimalPrimes`: the ring is the product of the quotients by its
  minimal primes.
* `Ideal.isIntegrallyClosed_quotient_of_mem_minimalPrimes`: each factor is integrally closed.
-/

public section

namespace Ideal

variable {A : Type*} [CommRing A]

/-- Two minimal primes contained in a prime `m` whose localization is a domain are equal. -/
theorem eq_of_mem_minimalPrimes_of_le_of_isDomain_atPrime {p q m : Ideal A} [m.IsPrime]
    [IsDomain (Localization.AtPrime m)] (hp : p ∈ minimalPrimes A) (hq : q ∈ minimalPrimes A)
    (hpm : p ≤ m) (hqm : q ≤ m) : p = q :=
  RingEquiv.eq_of_mem_minimalPrimes_of_le_of_isLocalization
    (D := fun _ : Unit ↦ Localization.AtPrime m) (RingEquiv.piUnique _).symm m.primeCompl
    (P := m) disjoint_compl_left hp hq hpm hqm

/-- If all localizations of `A` at maximal ideals are domains, then the minimal primes of `A`
are pairwise comaximal. -/
theorem pairwise_isCoprime_minimalPrimes
    (h : ∀ (m : Ideal A) [m.IsMaximal], IsDomain (Localization.AtPrime m)) :
    Pairwise (Function.onFun IsCoprime fun p : minimalPrimes A ↦ (p : Ideal A)) := by
  intro p q hpq
  rw [Function.onFun, isCoprime_iff_sup_eq]
  by_contra hne
  obtain ⟨m, hm, hle⟩ := exists_le_maximal _ hne
  have := h m
  exact hpq (Subtype.ext (eq_of_mem_minimalPrimes_of_le_of_isDomain_atPrime p.property q.property
    (le_sup_left.trans hle) (le_sup_right.trans hle)))

/-- A ring with finitely many minimal primes whose localizations at maximal ideals are domains is
the product of its quotients by the minimal primes. -/
noncomputable def ringEquivPiQuotientMinimalPrimes [Finite (minimalPrimes A)]
    (h : ∀ (m : Ideal A) [m.IsMaximal], IsDomain (Localization.AtPrime m)) :
    A ≃+* Π p : minimalPrimes A, A ⧸ (p : Ideal A) :=
  have : IsReduced A := isReduced_ofLocalizationMaximal A fun m _ ↦ by
    have := h m
    infer_instance
  have hbot : (⊥ : Ideal A) = ⨅ p : minimalPrimes A, (p : Ideal A) := by
    rw [← sInf_eq_iInf', show sInf (minimalPrimes A) = (⊥ : Ideal A).radical from
      sInf_minimalPrimes]
    exact (nilradical_eq_zero A).symm
  (RingEquiv.quotientBot A).symm.trans <| (quotEquivOfEq hbot).trans <|
    quotientInfRingEquivPiQuotient _ (pairwise_isCoprime_minimalPrimes h)

/-- The equivalence sends `a` to its classes modulo the minimal primes. -/
@[simp]
theorem ringEquivPiQuotientMinimalPrimes_apply [Finite (minimalPrimes A)]
    (h : ∀ (m : Ideal A) [m.IsMaximal], IsDomain (Localization.AtPrime m)) (a : A)
    (p : minimalPrimes A) :
    ringEquivPiQuotientMinimalPrimes h a p = Quotient.mk (p : Ideal A) a :=
  (rfl)

/-- If all localizations of `A` at maximal ideals are integrally closed domains, then the quotient
of `A` by a minimal prime is integrally closed. -/
theorem isIntegrallyClosed_quotient_of_mem_minimalPrimes
    (h : ∀ (m : Ideal A) [m.IsMaximal], IsDomain (Localization.AtPrime m))
    (hn : ∀ (m : Ideal A) [m.IsMaximal], IsIntegrallyClosed (Localization.AtPrime m))
    {p : Ideal A} (hp : p ∈ minimalPrimes A) : IsIntegrallyClosed (A ⧸ p) := by
  have := hp.1.1
  refine IsIntegrallyClosed.of_localization_maximal fun n _ _ ↦ ?_
  let m := n.comap (Quotient.mk p)
  have : m.IsMaximal := comap_isMaximal_of_surjective _ Quotient.mk_surjective
  have := h m
  have := hn m
  have hpm : p ≤ m := fun x hx ↦ by simp [m, Quotient.eq_zero_iff_mem.2 hx]
  -- The minimal prime `p ≤ m` is contained in the kernel of `A → A_m`.
  have hker : p ≤ RingHom.ker (algebraMap A (Localization.AtPrime m)) := by
    refine hp.2 ⟨RingHom.ker_isPrime _, bot_le⟩ fun x hx ↦ ?_
    obtain ⟨⟨s, hs⟩, hsx⟩ := (IsLocalization.map_eq_zero_iff m.primeCompl _ x).1 hx
    exact (hp.1.1.mem_or_mem (hsx ▸ p.zero_mem)).resolve_left fun hsp ↦ hs (hpm hsp)
  -- Hence `A_m` is also the localization of `A ⧸ p` at `n`.
  let f := Localization.localRingHom m n (Quotient.mk p) rfl
  have hf : Function.Bijective f := by
    refine ⟨(injective_iff_map_eq_zero f).2 fun x hx ↦ ?_,
      (RingHom.surjectiveOnStalks_of_surjective Quotient.mk_surjective).localRingHom_surjective
        m n rfl⟩
    obtain ⟨a, s, rfl⟩ := IsLocalization.exists_mk'_eq m.primeCompl x
    rw [Localization.localRingHom_mk', IsLocalization.mk'_eq_zero_iff] at hx
    obtain ⟨⟨t, ht⟩, hta⟩ := hx
    obtain ⟨t, rfl⟩ := Quotient.mk_surjective t
    have hmem : t * a ∈ p := Quotient.eq_zero_iff_mem.1 (by simpa using hta)
    have h0 : algebraMap A (Localization.AtPrime m) t *
        algebraMap A (Localization.AtPrime m) a = 0 := by
      rw [← map_mul]
      exact hker hmem
    have htu : IsUnit (algebraMap A (Localization.AtPrime m) t) :=
      IsLocalization.map_units (M := m.primeCompl) _ ⟨t, ht⟩
    rw [IsLocalization.mk'_eq_mul_mk'_one, htu.mul_right_eq_zero.1 h0, zero_mul]
  exact IsIntegrallyClosed.of_equiv (RingEquiv.ofBijective f hf)

end Ideal
