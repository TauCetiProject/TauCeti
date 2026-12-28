/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.LocalProperties.IntegrallyClosed
public import Mathlib.RingTheory.Ideal.MinimalPrime.Basic
import Mathlib.RingTheory.LocalProperties.Reduced
import TauCeti.RingTheory.Ideal.MinimalPrime.Basic
import TauCeti.RingTheory.Ideal.MinimalPrime.Localization
import TauCeti.RingTheory.Ideal.Quotient.ChineseRemainder
import TauCeti.RingTheory.Localization.AtPrime.Quotient
import TauCeti.RingTheory.Localization.Ideal

/-!
# Decomposition of a normal ring by its minimal primes

Let `A` be a commutative ring whose localizations at maximal ideals are domains. Then `A` is
reduced and its minimal primes are pairwise comaximal
(`TauCeti.isCoprime_of_mem_minimalPrimes_of_isDomain_localization`). If there are only finitely
many of them, for instance when `A` is noetherian, then `A` is the product of the quotients
`A ⧸ p` by the minimal primes `p`. If the localizations are moreover integrally closed, then so is
each factor. Hence a noetherian normal ring is a finite product of normal domains
([Stacks, Tag 030C](https://stacks.math.columbia.edu/tag/030C)).

## Main results

* `Ideal.ringEquivPiQuotientMinimalPrimes`: the ring is the product of the quotients by its
  minimal primes.
* `Ideal.isIntegrallyClosed_quotient_of_mem_minimalPrimes`: each factor is integrally closed.
-/

public section

namespace Ideal

variable {A : Type*} [CommRing A]

/-- A ring with finitely many minimal primes whose localizations at maximal ideals are domains is
the product of its quotients by the minimal primes. -/
noncomputable def ringEquivPiQuotientMinimalPrimes [Finite (minimalPrimes A)]
    (h : ∀ (m : Ideal A) [m.IsMaximal], IsDomain (Localization.AtPrime m)) :
    A ≃+* Π p : minimalPrimes A, A ⧸ (p : Ideal A) :=
  have : IsReduced A := isReduced_ofLocalizationMaximal A fun m _ ↦ by
    have := h m
    infer_instance
  (RingEquiv.quotientBot A).symm.trans <| quotientEquivPiOfEqInf
    (eq_bot_of_forall_mem_minimalPrimes_le fun p hp ↦ iInf_le _ (⟨p, hp⟩ : minimalPrimes A)).symm
    fun p q hpq ↦ TauCeti.isCoprime_of_mem_minimalPrimes_of_isDomain_localization h
      p.property q.property (Subtype.coe_ne_coe.2 hpq)

/-- The equivalence sends `a` to its classes modulo the minimal primes. -/
@[simp]
theorem ringEquivPiQuotientMinimalPrimes_apply [Finite (minimalPrimes A)]
    (h : ∀ (m : Ideal A) [m.IsMaximal], IsDomain (Localization.AtPrime m)) (a : A)
    (p : minimalPrimes A) :
    ringEquivPiQuotientMinimalPrimes h a p = Quotient.mk (p : Ideal A) a := by
  rw [ringEquivPiQuotientMinimalPrimes, RingEquiv.trans_apply, RingEquiv.quotientBot_symm_mk]
  exact quotientEquivPiOfEqInf_mk _ _ a p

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
  have : n.LiesOver m := ⟨rfl⟩
  -- The minimal prime `p ≤ m` is the kernel of `A → A_m`, so it generates the zero ideal of `A_m`.
  have hmap : p.map (algebraMap A (Localization.AtPrime m)) = ⊥ :=
    (map_eq_bot_iff_le_ker _).2 <| hp.2 ⟨RingHom.ker_isPrime _, bot_le⟩
      (IsLocalization.AtPrime.ker_algebraMap_le _ hpm)
  -- Hence `A_m` is also the localization of `A ⧸ p` at `n`.
  exact .of_equiv <| (RingEquiv.quotientBot _).symm.trans <| (quotEquivOfEq hmap.symm).trans
    (Localization.AtPrime.quotientEquiv p m n).symm.toRingEquiv

end Ideal
