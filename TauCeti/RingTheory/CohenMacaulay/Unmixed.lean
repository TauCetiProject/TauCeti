/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.CohenMacaulay.Ring
public import Mathlib.RingTheory.Ideal.AssociatedPrime.Basic
public import Mathlib.RingTheory.Ideal.Height
public import Mathlib.RingTheory.Regular.RegularSequence
import Mathlib.RingTheory.Ideal.AssociatedPrime.Localization
import Mathlib.RingTheory.KrullDimension.Regular
import Mathlib.RingTheory.Regular.Flat
import TauCeti.RingTheory.CohenMacaulay.Basic
import TauCeti.RingTheory.KrullDimension.Regular
import TauCeti.RingTheory.Localization.Reduced

/-!
# The unmixedness theorem

Let `R` be a Cohen–Macaulay ring and `r₁, …, rₖ` a weakly `R`-regular sequence. *Macaulay's
unmixedness theorem* says that the ideal `I = (r₁, …, rₖ)` has no embedded primes and that all its
associated primes have height `k`: every associated prime of `R ⧸ I` is minimal over `I` and has
height `k` (`RingTheory.Sequence.IsWeaklyRegular.height_eq_length_of_mem_associatedPrimes`,
`RingTheory.Sequence.IsWeaklyRegular.associatedPrimes_quotient_ofList_eq_minimalPrimes`). There is
no locality hypothesis on `R`, and the sequence need not be regular in the strong sense: when
`I = R` the quotient has no associated primes and there is nothing to prove.

The proof localizes at an associated prime `p`. The local ring `R_p` is Cohen–Macaulay, the
images of the `rᵢ` lie in its maximal ideal and form an `R_p`-regular sequence, so
`N = R_p ⧸ (r₁, …, rₖ)` is a Cohen–Macaulay module of dimension `ht p - k`. As `p R_p` is
associated to `N`, unmixedness of Cohen–Macaulay modules over a local ring
(`Module.IsCohenMacaulay.ringKrullDim_quotient_eq_supportDim`) gives `dim N = 0`. Conversely every
prime containing `I` has height at least `k`
(`RingTheory.Sequence.IsWeaklyRegular.length_le_height`), so an associated prime is minimal over
`I`.

## Main results

* `RingTheory.Sequence.IsWeaklyRegular.height_eq_length_of_mem_associatedPrimes`: the associated
  primes of `R ⧸ (r₁, …, rₖ)` have height `k`.
* `RingTheory.Sequence.IsWeaklyRegular.associatedPrimes_quotient_ofList_eq_minimalPrimes`: they are
  exactly the minimal primes of `(r₁, …, rₖ)`.
* `RingTheory.Sequence.IsWeaklyRegular.isPrimary_ofList`: if moreover `√(r₁, …, rₖ)` is prime,
  then `(r₁, …, rₖ)` is primary.
* `RingTheory.Sequence.IsWeaklyRegular.isPrime_ofList_of_isReduced`: if moreover `(r₁, …, rₖ)` is
  reduced in the local ring at one point of its zero locus, then `(r₁, …, rₖ)` is prime.

## References

* H. Matsumura, *Commutative Ring Theory*, Cambridge University Press (1986), Theorem 17.6.
-/

public section

universe u

open IsLocalRing Module RingTheory.Sequence

namespace RingTheory.Sequence.IsWeaklyRegular

variable {R : Type u} [CommRing R] [TauCeti.Ring.IsCohenMacaulay R]

/-- **Macaulay's unmixedness theorem, height form** (Matsumura, Theorem 17.6). In a
Cohen–Macaulay ring, every associated prime of `R ⧸ (r₁, …, rₖ)`, for a weakly `R`-regular
sequence `r₁, …, rₖ`, has height `k`. -/
theorem height_eq_length_of_mem_associatedPrimes {rs : List R} (hrs : IsWeaklyRegular R rs)
    {p : Ideal R} (hp : p ∈ associatedPrimes R (R ⧸ Ideal.ofList rs)) :
    p.height = rs.length := by
  have hass : IsAssociatedPrime p (R ⧸ Ideal.ofList rs) := AssociatedPrimes.mem_iff.1 hp
  have := hass.isPrime
  have hle : Ideal.ofList rs ≤ p := by
    simpa [Submodule.annihilator_top, Ideal.annihilator_quotient] using hass.annihilator_le
  refine le_antisymm ?_ (hrs.length_le_height p hle)
  let Rp := Localization.AtPrime p
  have hmem : ∀ r ∈ rs, r ∈ p := fun r hr ↦ hle (Ideal.subset_span hr)
  have hreg : IsRegular Rp (rs.map (algebraMap R Rp)) :=
    hrs.isRegular_of_isLocalization_of_mem Rp p hmem
  -- `N = R_p ⧸ (r₁, …, rₖ)` is the localization of `R ⧸ (r₁, …, rₖ)` at `p`.
  have hloc : (Ideal.ofList rs : Submodule R R).localized' Rp p.primeCompl
      (Algebra.linearMap R Rp) = Ideal.ofList (rs.map (algebraMap R Rp)) • ⊤ := by
    rw [Ideal.localized'_eq_map, Ideal.map_ofList, smul_eq_mul, Ideal.mul_top]
  have hmax : maximalIdeal Rp ∈ associatedPrimes Rp
      (Rp ⧸ Ideal.ofList (rs.map (algebraMap R Rp)) • (⊤ : Submodule Rp Rp)) := by
    rw [← hloc]
    refine associatedPrimes.mem_associatedPrimes_of_comap_mem_associatedPrimes_of_isLocalizedModule
      p.primeCompl ((Ideal.ofList rs : Submodule R R).toLocalizedQuotient' Rp p.primeCompl
        (Algebra.linearMap R Rp)) _ ?_
    rwa [← Ideal.under_def, IsLocalization.AtPrime.under_maximalIdeal Rp p]
  have hN := (isCohenMacaulay_quotient_ofList_smul_iff _ hreg).2
    (TauCeti.Ring.IsCohenMacaulay.isCohenMacaulay_localization p)
  have hdim := supportDim_add_length_eq_supportDim_of_isRegular _ hreg
  rw [← hN.ringKrullDim_quotient_eq_supportDim (AssociatedPrimes.mem_iff.1 hmax),
    ringKrullDim_eq_zero_of_isField (Ideal.Quotient.maximal_ideal_iff_isField_quotient _ |>.1
      inferInstance), List.length_map, supportDim_self_eq_ringKrullDim,
    IsLocalization.AtPrime.ringKrullDim_eq_height p Rp, zero_add] at hdim
  exact (WithBot.coe_inj.1 hdim).ge

/-- **Macaulay's unmixedness theorem** (Matsumura, Theorem 17.6). In a Cohen–Macaulay ring, an
ideal generated by a weakly regular sequence has no embedded primes: the associated primes of
`R ⧸ (r₁, …, rₖ)` are exactly the minimal primes of `(r₁, …, rₖ)`. -/
theorem associatedPrimes_quotient_ofList_eq_minimalPrimes {rs : List R}
    (hrs : IsWeaklyRegular R rs) :
    associatedPrimes R (R ⧸ Ideal.ofList rs) = (Ideal.ofList rs).minimalPrimes := by
  refine Set.Subset.antisymm (fun p hp ↦ ?_) (by
    simpa [Ideal.annihilator_quotient] using
      associatedPrimes.minimalPrimes_annihilator_subset_associatedPrimes R (R ⧸ Ideal.ofList rs))
  have hass : IsAssociatedPrime p (R ⧸ Ideal.ofList rs) := AssociatedPrimes.mem_iff.1 hp
  have := hass.isPrime
  have hle : Ideal.ofList rs ≤ p := by
    simpa [Submodule.annihilator_top, Ideal.annihilator_quotient] using hass.annihilator_le
  refine ⟨⟨inferInstance, hle⟩, fun q ⟨hq, hIq⟩ hqp ↦ ?_⟩
  -- A prime `q ⊆ p` over `(r₁, …, rₖ)` has height at least `k = ht p`, hence equals `p`.
  by_contra hpq
  have hlt := Ideal.height_strict_mono_of_isPrime (lt_of_le_not_ge hqp hpq)
  rw [hrs.height_eq_length_of_mem_associatedPrimes hp] at hlt
  exact absurd (hrs.length_le_height q hIq) (not_le.2 hlt)

/-- **An unmixed ideal with prime radical is primary.** In a Cohen–Macaulay ring, let
`I = (r₁, …, rₖ)` be generated by a weakly regular sequence, with `√I` prime. Then `I` is primary.
Since `I` has no embedded primes, its only associated prime is `√I`, so an element outside `√I` is
a nonzerodivisor on `R ⧸ I`. -/
theorem isPrimary_ofList {rs : List R} (hrs : IsWeaklyRegular R rs)
    (hP : (Ideal.ofList rs).radical.IsPrime) : (Ideal.ofList rs).IsPrimary := by
  set I := Ideal.ofList rs
  refine Ideal.isPrimary_iff.2 ⟨fun h ↦ hP.ne_top (by rw [h, Ideal.radical_top]),
    fun {x y} hxy ↦ or_iff_not_imp_right.2 fun hy ↦ ?_⟩
  -- The associated primes of `R ⧸ I` are its minimal primes, here only `√I`, so `y` is a
  -- nonzerodivisor on `R ⧸ I`.
  have hreg : IsSMulRegular (R ⧸ I) y := by
    have hass : associatedPrimes R (R ⧸ I) = {I.radical} := by
      rw [hrs.associatedPrimes_quotient_ofList_eq_minimalPrimes, ← Ideal.radical_minimalPrimes,
        Ideal.minimalPrimes_eq_subsingleton_self]
    have hmem : y ∉ ⋃ p ∈ associatedPrimes R (R ⧸ I), p := by
      rwa [hass, Set.biUnion_singleton]
    rw [biUnion_associatedPrimes_eq_compl_regular] at hmem
    simpa using hmem
  rw [← Ideal.Quotient.eq_zero_iff_mem] at hxy ⊢
  refine hreg.right_eq_zero_of_smul ?_
  rw [Algebra.smul_def, Ideal.Quotient.algebraMap_eq, ← map_mul, mul_comm, hxy]

/-- **An unmixed ideal with prime radical is prime once it is reduced at one point.** In a
Cohen–Macaulay ring, let `I = (r₁, …, rₖ)` be generated by a weakly regular sequence, with `√I`
prime. If for some prime `q ⊇ I` the localization `R_q ⧸ I R_q` is reduced, then `I` is prime, so
`I = √I`. Indeed `I` is primary (`RingTheory.Sequence.IsWeaklyRegular.isPrimary_ofList`), and
reducedness at a single point of `V(I)` propagates to a primary ideal
(`Ideal.IsPrimary.isPrime_of_isReduced_localization`). -/
theorem isPrime_ofList_of_isReduced {rs : List R} (hrs : IsWeaklyRegular R rs)
    (hP : (Ideal.ofList rs).radical.IsPrime) (q : Ideal R) [q.IsPrime] (hq : Ideal.ofList rs ≤ q)
    [IsReduced (Localization.AtPrime q ⧸
      (Ideal.ofList rs).map (algebraMap R (Localization.AtPrime q)))] :
    (Ideal.ofList rs).IsPrime :=
  (hrs.isPrimary_ofList hP).isPrime_of_isReduced_localization q.primeCompl
    (Localization.AtPrime q) (Set.disjoint_left.2 fun _ hs h ↦ hs (hq h))

end RingTheory.Sequence.IsWeaklyRegular
