/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Etale.Locus
public import Mathlib.RingTheory.Ideal.MinimalPrime.Basic
public import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.FieldTheory.Perfect
import Mathlib.RingTheory.Localization.BaseChange
import TauCeti.RingTheory.Etale.Locus
import TauCeti.RingTheory.Ideal.MinimalPrime.Avoidance

/-!
# Finite algebras étale away from a hypersurface in general position

Let `B` be a finite algebra over a Noetherian ring `A`, étale over `A` at every prime lying over a
minimal prime of `A`, and let `p ∈ A`. Then there is `g ∈ A` lying in no minimal prime over `p`
such that `A[1/(pg)] → A[1/(pg)] ⊗[A] B` is finite étale. For a domain `B` finite over a
Noetherian ring `A ⊆ B` of characteristic zero the hypothesis holds automatically, since the
extension of fraction fields is separable.

This is the reduction step, called the choice of a discriminant, in Bhatt's and André's proofs of
the direct summand theorem in mixed characteristic `(0, p)`: for a complete regular local ring `A`
and a domain `B` finite over `A`, the map `A → B` becomes finite étale after inverting `p` and an
element `g` that stays nonzero modulo every minimal prime over `p`.

The non-étale locus of `B` is closed in `Spec B`, and its image in `Spec A` is the closed subset
`V(J)`, where `J` is the contraction of its vanishing ideal. By going up, `V(J)` contains no
minimal prime of `A`, so `Ideal.exists_forall_notMem_minimalPrimes_and_mul_mem_radical` gives `g`
with `p * g ∈ J.radical`: every prime of `B` not containing `p * g` is in the étale locus.

## Main results

* `Algebra.exists_etale_away_mul_of_isEtaleAt`: a finite algebra over a Noetherian ring, étale
  over the minimal primes, is étale after inverting `p * g` with `g` in no minimal prime over `p`.
* `Algebra.exists_etale_away_mul_of_charZero`: the same for a domain `B` finite over a Noetherian
  subring `A` of characteristic zero.

## References

* B. Bhatt, *On the direct summand conjecture and its derived variant*, Invent. Math. 212
  (2018), proof of Theorem 5.4, first paragraph.
* Y. André, *La conjecture du facteur direct*, Publ. Math. IHÉS 127 (2018), §3.1.
-/

public section

open scoped TensorProduct

namespace Algebra

variable {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]

/-- **A finite algebra étale over the minimal primes is étale away from `p * g`.** Let `B` be a
finite algebra over a Noetherian ring `A`, étale over `A` at every prime lying over a minimal prime
of `A`. For every `p ∈ A` there is `g ∈ A` lying in no minimal prime over `p` such that
`A[1/(pg)] ⊗[A] B` is étale over `A[1/(pg)]`. -/
theorem exists_etale_away_mul_of_isEtaleAt [IsNoetherianRing A] [Module.Finite A B]
    (h : ∀ (q : Ideal B) [q.IsPrime], q.under A ∈ minimalPrimes A → IsEtaleAt A q) (p : A) :
    ∃ g : A, (∀ P ∈ (Ideal.span {p}).minimalPrimes, g ∉ P) ∧
      Etale (Localization.Away (p * g)) (Localization.Away (p * g) ⊗[A] B) := by
  have : FinitePresentation A B := FinitePresentation.of_finiteType.mp inferInstance
  -- A prime of `B` contains the vanishing ideal of the closed non-étale locus iff it lies there.
  have hle (q : PrimeSpectrum B) :
      PrimeSpectrum.vanishingIdeal (etaleLocus A B)ᶜ ≤ q.asIdeal ↔ q ∉ etaleLocus A B := by
    rw [← PrimeSpectrum.vanishingIdeal_singleton, ← PrimeSpectrum.vanishingIdeal_anti_mono_iff
      isOpen_etaleLocus.isClosed_compl, Set.singleton_subset_iff, Set.mem_compl_iff]
  -- The contraction `J` of the vanishing ideal of the non-étale locus lies in no minimal prime of
  -- `A`: by going up, a minimal prime containing `J` lies under a non-étale prime of `B`.
  set J := (PrimeSpectrum.vanishingIdeal (etaleLocus A B)ᶜ).under A
  have hJ : ∀ 𝔭 ∈ minimalPrimes A, ¬J ≤ 𝔭 := by
    intro 𝔭 h𝔭 hJ𝔭
    have := h𝔭.1.1
    obtain ⟨Q, hJQ, hQ, hQ𝔭⟩ := Ideal.exists_ideal_over_prime_of_isIntegral 𝔭 _ hJ𝔭
    exact (hle ⟨Q, hQ⟩).mp hJQ (h Q (hQ𝔭 ▸ h𝔭))
  obtain ⟨g, hg, hpg⟩ := Ideal.exists_forall_notMem_minimalPrimes_and_mul_mem_radical hJ p
  refine ⟨g, hg, ?_⟩
  let Af := Localization.Away (p * g)
  let _ : Algebra B (Af ⊗[A] B) := TensorProduct.rightAlgebra
  have : FinitePresentation Af (Af ⊗[A] B) := FinitePresentation.of_finiteType.mp inferInstance
  refine etaleLocus_eq_univ_iff_etale.mp (Set.eq_univ_of_forall fun q ↦ ?_)
  rw [mem_etaleLocus_iff, isEtaleAt_localization_iff (S := B) (Submonoid.powers (p * g))]
  -- The prime `q ∩ B` does not contain `p * g`, which is a unit in `A[1/(pg)] ⊗[A] B`, so it is
  -- not in the closed non-étale locus, which lies over `V(J) ⊆ V(p * g)`.
  by_contra hq
  have hJq := (hle ⟨q.asIdeal.under B, inferInstance⟩).mpr hq
  have hunit : IsUnit (algebraMap A (Af ⊗[A] B) (p * g)) := by
    rw [IsScalarTower.algebraMap_apply A Af]
    exact (IsLocalization.Away.algebraMap_isUnit (p * g)).map _
  refine q.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ ?_ hunit)
  have hpg' : p * g ∈ (q.asIdeal.under B).under A :=
    (Ideal.IsPrime.radical_le_iff inferInstance).mpr (Ideal.comap_mono hJq) hpg
  rwa [Ideal.under_under] at hpg'

attribute [local instance] FractionRing.liftAlgebra in
/-- **Finite extensions in characteristic zero are étale away from `p * g`.** Let `B` be a domain
which is finite over a Noetherian subring `A` of characteristic zero. For every `p ∈ A` there is
`g ∈ A` lying in no minimal prime over `p` such that `A[1/(pg)] ⊗[A] B` is étale over
`A[1/(pg)]`. -/
theorem exists_etale_away_mul_of_charZero [IsNoetherianRing A] [CharZero A] [IsDomain B]
    [Module.Finite A B] [FaithfulSMul A B] (p : A) :
    ∃ g : A, (∀ P ∈ (Ideal.span {p}).minimalPrimes, g ∉ P) ∧
      Etale (Localization.Away (p * g)) (Localization.Away (p * g) ⊗[A] B) := by
  have : IsDomain A := (FaithfulSMul.algebraMap_injective A B).isDomain _
  refine exists_etale_away_mul_of_isEtaleAt (fun q _ hq ↦ ?_) p
  -- The only prime of `B` over the zero ideal of `A` is zero, where `B` is generically étale.
  rw [IsDomain.minimalPrimes_eq_singleton_bot, Set.mem_singleton_iff] at hq
  obtain rfl := Ideal.eq_bot_of_under_eq_bot hq
  have : Algebra.IsAlgebraic (FractionRing A) (FractionRing B) :=
    IsFractionRing.comap_isAlgebraic_iff.mp
      ((IsFractionRing.isAlgebraic_iff' A B (FractionRing B)).mp inferInstance)
  exact isEtaleAt_bot_of_isSeparable (FractionRing A) (FractionRing B)

end Algebra
