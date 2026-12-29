/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Ideal.GoingUp
public import Mathlib.RingTheory.Ideal.HasGoingUp
public import Mathlib.RingTheory.Ideal.Height
public import Mathlib.RingTheory.IntegralClosure.GoingDown
public import Mathlib.RingTheory.KrullDimension.Basic
public import Mathlib.RingTheory.Localization.Integral
public import TauCeti.RingTheory.IntegralClosure.GoingDown
import TauCeti.RingTheory.Ideal.Height
import TauCeti.RingTheory.KrullDimension.Basic
import TauCeti.RingTheory.KrullDimension.Quotient

/-!
# Krull dimension along integral extensions

For an integral extension `R → S` the Krull dimensions of `R` and `S` are compared by the two
Cohen–Seidenberg theorems.

* *Incomparability*: a strict inclusion of primes of `S` contracts to a strict inclusion of primes
  of `R`, so contraction is strictly monotone on prime spectra and `dim S ≤ dim R`.
* *Lying over and going up*: when every prime of `R` is a contraction and chains of primes of `R`
  lift along `R → S`, every chain of primes of `R` is the contraction of a chain in `S` of the same
  length, so `dim R ≤ dim S`.

For an injective integral extension both hold, and the two dimensions agree. This is the step
that reduces the dimension of a finitely generated algebra over a field to that of a polynomial
ring through Noether normalization. Conversely, an integral homomorphism from a domain of finite
Krull dimension is injective if the target has at least the dimension of the source. This
criterion supplies injectivity of finite local maps before applying going down or purity.

## Main results

* `TauCeti.ringKrullDim_le_of_isIntegral`: `dim S ≤ dim R` for an integral `R`-algebra `S`.
* `TauCeti.ringKrullDim_le_of_hasGoingUp_of_surjective`: `dim R ≤ dim S` when `R → S` has going
  up and `Spec S → Spec R` is surjective.
* `TauCeti.ringKrullDim_eq_of_isIntegral_of_faithfulSMul`: `dim S = dim R` for an injective
  integral extension.
* `RingHom.injective_of_isIntegral_of_ringKrullDim_le`: an integral homomorphism from a
  finite-dimensional domain is injective if the target has at least the source's dimension.
* `Ideal.height_le_height_under_of_isIntegral`: along an integral extension, an ideal has height
  at most that of its contraction.
* `Ideal.height_eq_height_under_of_isIntegral_of_forall_isPrime`: along an integral extension,
  heights of all ideals are the heights of their contractions as soon as that holds for primes.
* `Ideal.height_eq_height_under_of_isIntegral_of_local_dim_le_two`: a faithful integral
  extension of local domains of dimension at most two preserves heights, including for
  nonnormal bases.
* `Ideal.height_eq_height_under_of_isIntegral_of_hasGoingDown`: an integral extension with
  going down preserves the heights of ideals.
* `Ideal.exists_isMaximal_height_add_one_le_of_ringEquiv_quotient`: a maximal ideal containing a
  non-zero-divisor `g` has height at least one more than some maximal ideal of `R`, when the
  quotient by `g` is an integral `R`-algebra with going down.
* `Ideal.height_eq_height_of_isIntegral_of_isIntegrallyClosed`: along a torsion-free integral
  extension of a domain `R`, a prime `Q` over `p` has the height of `p` as soon as `R_p` is
  integrally closed.

## References

* [Stacks Project, Tag 00GU](https://stacks.math.columbia.edu/tag/00GU) (going up)
* [Stacks Project, Tag 00H8](https://stacks.math.columbia.edu/tag/00H8) (going down for integral
  extensions of a normal domain)
* M. F. Atiyah, I. G. Macdonald, *Introduction to Commutative Algebra*, Corollary 5.9 and
  Theorem 5.11.
-/

public section

namespace TauCeti

open PrimeSpectrum

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]

/-- Contraction of primes along an integral extension is strictly monotone
(incomparability). -/
theorem primeSpectrumComap_strictMono_of_isIntegral [Algebra.IsIntegral R S] :
    StrictMono (PrimeSpectrum.comap (algebraMap R S)) := fun P Q h ↦ by
  rw [← PrimeSpectrum.asIdeal_lt_asIdeal, PrimeSpectrum.comap_asIdeal, PrimeSpectrum.comap_asIdeal]
  exact Ideal.IsIntegral.under_lt_under ((PrimeSpectrum.asIdeal_lt_asIdeal P Q).2 h)

/-- Along an integral extension, an ideal has height at most that of its contraction (a
consequence of incomparability). -/
theorem _root_.Ideal.height_le_height_under_of_isIntegral [Algebra.IsIntegral R S] (Q : Ideal S) :
    Q.height ≤ (Q.under R).height :=
  Ideal.height_le_height_under_of_strictMono primeSpectrumComap_strictMono_of_isIntegral Q

/-- **Heights of ideals from heights of primes along an integral extension.** If the height of
every prime of `S` is the height of the prime below it, then the same holds for every ideal of
`S`: heights are infima over primes containing the ideal, and every prime of `R` containing the
contraction of an ideal `I` is the contraction of a prime containing `I` (going up). -/
theorem _root_.Ideal.height_eq_height_under_of_isIntegral_of_forall_isPrime [Algebra.IsIntegral R S]
    (h : ∀ Q : Ideal S, Q.IsPrime → Q.height = (Q.under R).height) (I : Ideal S) :
    I.height = (I.under R).height := by
  refine le_antisymm ?_ ?_
  · rw [Ideal.height_eq_inf_minimalPrimes (I := I.under R)]
    refine le_iInf₂ fun p hp ↦ ?_
    have := hp.1.1
    obtain ⟨Q, hIQ, hQ, hQp⟩ := Ideal.exists_ideal_over_prime_of_isIntegral p I hp.1.2
    rw [← hQp, ← h Q hQ]
    exact Ideal.height_mono hIQ
  · rw [Ideal.height_eq_inf_minimalPrimes (I := I)]
    refine le_iInf₂ fun J hJ ↦ ?_
    have := hJ.1.1
    rw [h J this]
    exact Ideal.height_mono (Ideal.comap_mono hJ.1.2)

/-- Along an integral algebra with going down, the height of an ideal is the height of the ideal
below it. -/
theorem _root_.Ideal.height_eq_height_under_of_isIntegral_of_hasGoingDown
    [Algebra.IsIntegral R S] [Algebra.HasGoingDown R S]
    (P : Ideal S) : P.height = (P.under R).height := by
  refine Ideal.height_eq_height_under_of_isIntegral_of_forall_isPrime (fun Q _ ↦ ?_) P
  -- For a prime, contraction is strictly monotone by incomparability, and chains below its values
  -- lift by going down.
  have h := Order.height_eq_of_strictMono (comap (algebraMap R S))
    primeSpectrumComap_strictMono_of_isIntegral (fun a b hb ↦ by
      have : a.asIdeal.LiesOver (comap (algebraMap R S) a).asIdeal := ⟨rfl⟩
      obtain ⟨Q, hQ, hQp, hQo⟩ :=
        Ideal.exists_ideal_lt_liesOver_of_lt (p := b.asIdeal) a.asIdeal hb
      exact ⟨⟨Q, hQp⟩, hQ, PrimeSpectrum.ext hQo.over.symm⟩) ⟨Q, ‹_›⟩
  rwa [← height_eq_orderHeight, ← height_eq_orderHeight] at h

open scoped nonZeroDivisors in
/-- Let `g` be a non-zero-divisor in a maximal ideal `N` of a ring `T`, and suppose that `T ⧸ (g)`
is isomorphic to an integral `R`-algebra `S` with going down. Then the image of `N` in `S` lies
over a maximal ideal `p` of `R` of the same height, and quotienting by `g` lowers heights, so
`p.height + 1 ≤ N.height`. This is the inductive step bounding heights of maximal ideals of
algebras of power series below by the number of variables. -/
theorem _root_.Ideal.exists_isMaximal_height_add_one_le_of_ringEquiv_quotient
    [Algebra.IsIntegral R S] [Algebra.HasGoingDown R S] {T : Type*} [CommRing T]
    (N : Ideal T) [N.IsMaximal] {g : T} (hgN : g ∈ N) (hg : g ∈ T⁰)
    (e : S ≃+* T ⧸ Ideal.span {g}) :
    ∃ p : Ideal R, p.IsMaximal ∧ p.height + 1 ≤ N.height := by
  let Nq : Ideal (T ⧸ Ideal.span {g}) := N.map (Ideal.Quotient.mk _)
  have : Nq.IsMaximal := Ideal.IsMaximal.map_of_surjective_of_ker_le Ideal.Quotient.mk_surjective
    (by simpa [Ideal.mk_ker, Ideal.span_singleton_le_iff_mem] using hgN)
  let Nb : Ideal S := Nq.comap (e : S →+* T ⧸ Ideal.span {g})
  have : Nb.IsMaximal := Ideal.comap_isMaximal_of_surjective _ e.surjective
  refine ⟨Nb.under R, Ideal.isMaximal_under_of_isIntegral_of_isMaximal Nb, ?_⟩
  rw [← Nb.height_eq_height_under_of_isIntegral_of_hasGoingDown, RingEquiv.height_comap]
  exact Ideal.height_map_quotientMk_span_singleton_add_one_le hg N hgN

/-- Let `S` be a torsion-free integral algebra over a domain `R`, and let `Q` be a prime of `S` over
a prime `p` of `R` such that `R_p` is integrally closed. Then `Q` and `p` have the same height.
Integral closedness of `R` itself is not required, and `S` need not be a domain. -/
theorem _root_.Ideal.height_eq_height_of_isIntegral_of_isIntegrallyClosed [Algebra.IsIntegral R S]
    [IsDomain R] [Module.IsTorsionFree R S] (p : Ideal R) [p.IsPrime] (Q : Ideal S) [Q.IsPrime]
    [Q.LiesOver p] [IsIntegrallyClosed (Localization.AtPrime p)] :
    Q.height = p.height := by
  -- After localizing at `p`, the extension `R_p → S_p` has going down (Stacks 00H8, through
  -- `Algebra.HasGoingDown.of_isIntegral_of_isTorsionFree`).
  let B := Localization (Algebra.algebraMapSubmonoid S p.primeCompl)
  have hdisj := Ideal.disjoint_primeCompl_of_liesOver Q p
  have : Algebra.IsIntegral (Localization.AtPrime p) B :=
    ⟨isIntegral_localization (M := p.primeCompl) (S := S)⟩
  have : Module.IsTorsionFree (Localization.AtPrime p) B :=
    IsLocalizedModule.isTorsionFree (IsScalarTower.toAlgHom R S B).toLinearMap p.primeCompl
  let P := Q.map (algebraMap S B)
  have : P.IsPrime := IsLocalization.isPrime_of_isPrime_disjoint _ B Q ‹_› hdisj
  have hPQ : P.under S = Q := IsLocalization.under_map_of_isPrime_disjoint _ B ‹_› hdisj
  have h := Ideal.height_eq_height_under_of_isIntegral_of_hasGoingDown
    (R := Localization.AtPrime p) P
  rw [IsLocalization.height_map_of_disjoint _ Q hdisj] at h
  rw [h, ← IsLocalization.height_under p.primeCompl, Ideal.under_under,
    ← Ideal.under_under (B := S), hPQ, ← Q.over_def p]

/-- The Krull dimension of an integral `R`-algebra is at most that of `R`. -/
theorem ringKrullDim_le_of_isIntegral [Algebra.IsIntegral R S] :
    ringKrullDim S ≤ ringKrullDim R :=
  Order.krullDim_le_of_strictMono _ primeSpectrumComap_strictMono_of_isIntegral

/-- If `R → S` has going up and every prime of `R` is contracted from a prime of `S`, the Krull
dimension of `R` is at most that of `S`. -/
theorem ringKrullDim_le_of_hasGoingUp_of_surjective [Algebra.HasGoingUp R S]
    (hsurj : Function.Surjective (PrimeSpectrum.comap (algebraMap R S))) :
    ringKrullDim R ≤ ringKrullDim S := by
  rw [ringKrullDim, Order.krullDim]
  refine iSup_le fun l ↦ ?_
  obtain ⟨P, hP⟩ := hsurj l.head
  have : P.asIdeal.LiesOver l.head.asIdeal :=
    ⟨by rw [← hP, PrimeSpectrum.comap_asIdeal, Ideal.under_def]⟩
  obtain ⟨L, hL, -, -⟩ := Ideal.exists_ltSeries_of_hasGoingUp l P.asIdeal
  rw [← hL]
  exact Order.LTSeries.length_le_krullDim L

/-- An injective integral extension preserves Krull dimension. -/
theorem ringKrullDim_eq_of_isIntegral_of_faithfulSMul [Algebra.IsIntegral R S] [FaithfulSMul R S] :
    ringKrullDim S = ringKrullDim R :=
  ringKrullDim_le_of_isIntegral.antisymm <|
    ringKrullDim_le_of_hasGoingUp_of_surjective (Algebra.IsIntegral.comap_surjective R S)

/-- In a faithful integral extension of local domains of dimension at most two, heights
agree under contraction. In particular, a height-one prime of a finite local birational
algebra over a surface contracts to a height-one prime, and conversely.

Generalizes the height comparisons of the GromovWitten contributors in
[GromovWitten/Algebra/TameGluing.lean](https://github.com/Paul-Lez/GromovWitten/blob/f27f369076556f42df6f09bb02cdd802fc0bfa2f/GromovWitten/Algebra/TameGluing.lean#L772-L1006)
(Apache 2.0). -/
theorem _root_.Ideal.height_eq_height_under_of_isIntegral_of_local_dim_le_two
    [IsLocalRing S] [IsDomain S] [Algebra.IsIntegral R S] [FaithfulSMul R S]
    (hdim : ringKrullDim R ≤ 2) (I : Ideal S) : I.height = (I.under R).height := by
  have : IsDomain R := (FaithfulSMul.algebraMap_injective R S).isDomain (algebraMap R S)
  refine Ideal.height_eq_height_under_of_isIntegral_of_forall_isPrime (fun Q _ ↦ ?_) I
  by_cases hQ : Q = ⊥
  · rw [hQ, Ideal.under_bot, Ideal.height_bot, Ideal.height_bot]
  by_cases hmax : Q.IsMaximal
  · refine (Q.height_le_height_under_of_isIntegral (R := R)).antisymm ?_
    have h := (Q.under R).height_le_ringKrullDim_of_isPrime
    rw [← ringKrullDim_eq_of_isIntegral_of_faithfulSMul (S := S),
      ← IsLocalRing.maximalIdeal_height_eq_ringKrullDim, ← IsLocalRing.eq_maximalIdeal hmax] at h
    exact_mod_cast h
  have hR : ¬ (Q.under R).IsMaximal := fun h ↦
    hmax (Ideal.IsIntegral.isMaximal_of_isMaximal_under Q h)
  rw [Q.height_eq_one_of_ne_bot_of_not_isMaximal (ringKrullDim_le_of_isIntegral.trans hdim) hQ hmax,
    (Q.under R).height_eq_one_of_ne_bot_of_not_isMaximal hdim
      (Ideal.IsIntegral.under_ne_bot R hQ) hR]

end TauCeti

/-- An integral ring homomorphism from a finite-dimensional domain is injective if its target
has dimension at least that of its source. No domain hypothesis on the target is needed. -/
theorem RingHom.injective_of_isIntegral_of_ringKrullDim_le {R S : Type*} [CommRing R]
    [IsDomain R] [FiniteRingKrullDim R] [CommRing S] (f : R →+* S) (hf : f.IsIntegral)
    (hdim : ringKrullDim R ≤ ringKrullDim S) : Function.Injective f := by
  let := f.kerLift.toAlgebra
  have : Algebra.IsIntegral (R ⧸ RingHom.ker f) S := ⟨hf.kerLift⟩
  have hquot : Function.Injective (Ideal.Quotient.mk (RingHom.ker f)) :=
    (RingHom.injective_iff_ringKrullDim_le_of_surjective _ Ideal.Quotient.mk_surjective).2
      (hdim.trans (TauCeti.ringKrullDim_le_of_isIntegral (R := R ⧸ RingHom.ker f)))
  rw [RingHom.injective_iff_ker_eq_bot, Ideal.mk_ker] at hquot
  exact (RingHom.injective_iff_ker_eq_bot f).mpr hquot
