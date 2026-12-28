/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.DividedPowers.Padic.IdealEnvelope.Presentation
public import TauCeti.RingTheory.Perfectoid.AMax.IdealEnvelope.Comparison
public import TauCeti.RingTheory.Perfectoid.AMax.IdealEnvelope.Presentation

/-!
# The comparison of completed envelopes in a principal presentation

Let `ξ` generate the ideal `I` of a `ℤ_[p]`-algebra `A`. The divided-power envelope `D(I)` is then
presented as the principal envelope `A[ξ ^ n / n!]`, and `A[I/p]` is presented by a ring `P`, for
example `P = A[ξ/p]` or `P = A[X] ⧸ (p X - ξ)`. This file shows that these presentations, their
`p`-adic completions, and the localizations of the completions at `p` are compatible with the
comparison map `D(I) → A[I/p]` and with the factorization of a Frobenius lift through it.

In the presentations the comparison map is any map which is the identity on `A`. For `P = A[ξ/p]` it
is the completion of the inclusion `A[ξ ^ n / n!] ⊆ A[ξ/p]`. It sends `ξ ^ n / n!` to
`(p ^ n / n!) (ξ / p) ^ n`.

For Fontaine's kernel `I = ker θ` this describes the maps `A_cris → A_max`, `A_max → A_cris`,
`B⁺_cris → B⁺_max` and `B⁺_max → B⁺_cris` through a generator. It realises the following part of
TauCetiRoadmap, `PadicPeriodRings/README.md`, §5.2 at `ece7efb69`: "Prove that the presentation
equivalences fix `A`, commute with Frobenius, theta, Galois actions and comparison maps, and are
compatible with changes of generator."

## Main results

* `TauCeti.periodMaxEnvelopeOfIdeal.adjoinEquiv_inclusion`: the comparison before completion.
* `TauCeti.periodMaxEnvelopeOfIdeal.Completion.algEquiv_apply_eq_completionToMax`,
  `TauCeti.periodMaxEnvelopeOfIdeal.Completion.algEquiv_apply_eq_frobeniusLiftToPD`: the comparison
  of the completions.
* `TauCeti.periodMaxEnvelopeOfIdeal.Completion.equivOfPresentation_symm_completionToMax_dp`: the
  value of the comparison map on `ξ ^ n / n!`, in the presentations.
* `TauCeti.periodMaxEnvelopeOfIdeal.Completion.localizationAwayEquivOfPresentation_comparison`,
  `TauCeti.periodMaxEnvelopeOfIdeal.Completion.localizationAwayPresentation_frobeniusLiftToPD`: the
  same with `p` inverted.

## References

* J.-M. Fontaine, *Le corps des périodes p-adiques*, Astérisque **223** (1994), §§2.2–2.3.
* P. Colmez, *Espaces de Banach de dimension finie*, J. Inst. Math. Jussieu **1** (2002), 331–439,
  §8.5.
-/

public noncomputable section

open Ideal

namespace TauCeti.periodMaxEnvelopeOfIdeal

variable (p : ℕ) [Fact p.Prime] {A : Type*} [CommRing A] [Algebra ℤ_[p] A] {I : Ideal A}

/-- The principal divided-power envelope `A[ξ ^ n / n!]` is contained in `A[ξ/p]`. -/
theorem periodPDEnvelope_le_adjoin (ξ : A) :
    periodPDEnvelope p A ξ ≤
      Algebra.adjoin A {(Localization.divBy ξ (p : A) : Localization.Away (p : A))} := by
  rw [← periodMaxEnvelopeOfIdeal_eq_adjoin_of_span_singleton p rfl,
    ← periodPDEnvelopeOfIdeal_eq_of_span_singleton p rfl]
  exact periodPDEnvelopeOfIdeal_le_periodMaxEnvelopeOfIdeal p _

/-- If `ξ` generates `I`, then the presentations by `ξ` identify the inclusion
`A[ξ ^ n / n!] ⊆ A[ξ/p]` with the inclusion of the divided-power envelope of `I` in `A[I/p]`. -/
theorem adjoinEquiv_inclusion {ξ : I} (hξ : I = span {(ξ : A)}) (y : periodPDEnvelope p A (ξ : A)) :
    adjoinEquiv hξ (Subalgebra.inclusion (periodPDEnvelope_le_adjoin p (ξ : A)) y) =
      periodPDEnvelopeOfIdeal.toMax p I ((periodPDEnvelopeOfIdeal.presentation p hξ).symm y) :=
  Subtype.ext (by simp)

namespace Completion

open periodPDEnvelopeOfIdeal (completionToMax)
open periodPDEnvelopeOfIdeal.Completion (presentation localizationAwayPresentation)

section Compatibility

variable {M N : Type*} [CommRing M] [Algebra A M] [CommRing N] [Algebra A N]
  (e : M ≃ₐ[A] periodPDEnvelopeOfIdeal.Completion p I) (e' : N ≃ₐ[A] Completion p I)

/-- **Presentations are compatible with the comparison map.** Let `e` and `e'` identify the
`A`-algebras `M` and `N` with the completed divided-power envelope of `I` and the completion of
`A[I/p]`. A ring homomorphism `g : M →+* N` which is the identity on `A` corresponds to the
comparison map. -/
theorem algEquiv_apply_eq_completionToMax {g : M →+* N}
    (hg : ∀ a, g (algebraMap A M a) = algebraMap A N a) (x : M) :
    e' (g x) = completionToMax p I (e x) := by
  have h := periodPDEnvelopeOfIdeal.eq_completionToMax p
    (g := (e' : N →+* Completion p I).comp
      (g.comp (e.symm : periodPDEnvelopeOfIdeal.Completion p I →+* M))) fun a ↦ by simp [hg]
  simpa using RingHom.congr_fun h (e x)

/-- **Presentations are compatible with the factorization of a Frobenius lift.** Let `e` and `e'`
identify the `A`-algebras `M` and `N` with the completed divided-power envelope of `I` and the
completion of `A[I/p]`. A ring homomorphism `g : N →+* M` which extends the Frobenius lift `φ` on
`A` corresponds to `frobeniusLiftToPD`. -/
theorem algEquiv_apply_eq_frobeniusLiftToPD (φ : A →+* A) (hφ : DeltaRing.IsFrobeniusLift p φ)
    {g : N →+* M} (hg : ∀ a, g (algebraMap A N a) = algebraMap A M (φ a)) (y : N) :
    e (g y) = frobeniusLiftToPD p I φ hφ (e' y) := by
  have h := eq_frobeniusLiftToPD p I φ hφ
    (g := (e : M →+* periodPDEnvelopeOfIdeal.Completion p I).comp
      (g.comp (e'.symm : Completion p I →+* N))) fun a ↦ by simp [hg]
  simpa using RingHom.congr_fun h (e' y)

end Compatibility

section Presentation

variable {P : Type*} [CommRing P] [Algebra A P] (e : P ≃ₐ[A] periodMaxEnvelopeOfIdeal p I)

/-- In the presentations by a generator `ξ` of `I`, the comparison map sends `ξ ^ n / n!` to
`(p ^ n / n!) (ξ / p) ^ n`. -/
theorem equivOfPresentation_symm_completionToMax_dp {ξ : I} (hξ : I = span {(ξ : A)}) (n : ℕ) :
    (equivOfPresentation e).symm (completionToMax p I ((presentation p hξ).symm
        (algebraMap _ (periodPDEnvelopeCompletion p A (ξ : A))
          (periodPDEnvelope.dp p A (ξ : A) n)))) =
      algebraMap A _ (algebraMap ℤ_[p] A ((PadicInt.dividedPowers p).dpow n (p : ℤ_[p]))) *
        algebraMap P _ (e.symm (periodMaxEnvelopeOfIdeal.divP p I ξ)) ^ n := by
  have h : (periodPDEnvelopeOfIdeal.presentation p hξ).symm (periodPDEnvelope.dp p A (ξ : A) n) =
      periodPDEnvelopeOfIdeal.inclusion p I ξ (periodPDEnvelope.dp p A (ξ : A) n) :=
    Subtype.ext (by simp)
  rw [periodPDEnvelopeOfIdeal.Completion.presentation_symm_algebraMap, h,
    periodPDEnvelopeOfIdeal.completionToMax_algebraMap,
    periodPDEnvelopeOfIdeal.toMax_inclusion_dp, equivOfPresentation_symm_algebraMap, map_mul,
    map_mul, map_pow, map_pow,
    IsScalarTower.algebraMap_apply ℤ_[p] A (periodMaxEnvelopeOfIdeal p I), AlgEquiv.commutes,
    ← IsScalarTower.algebraMap_apply A P]

variable {ξ : A} (hξ : I = span {ξ})

/-- **Localized presentations are compatible with the comparison map.** Let `ξ` generate `I`, and
let `e` be a presentation of `A[I/p]`. If a ring homomorphism `g` from the completed envelope of `ξ`
to the completion of `P` is the identity on `A`, then its localization at `p` corresponds to that of
the comparison map. -/
theorem localizationAwayEquivOfPresentation_comparison
    {g : periodPDEnvelopeCompletion p A ξ →+* AdicCompletion (span {(p : P)}) P}
    (hg : ∀ a, g (algebraMap A _ a) = algebraMap A _ a)
    (x : Localization.Away (p : periodPDEnvelopeOfIdeal.Completion p I)) :
    localizationAwayEquivOfPresentation e
        (Localization.awayNatCastMap p g (localizationAwayPresentation p hξ x)) =
      Localization.awayNatCastMap p (completionToMax p I : _ →+* Completion p I) x := by
  refine RingHom.congr_fun
    (f := (localizationAwayEquivOfPresentation e : _ →+* _).comp
      ((Localization.awayNatCastMap p g).comp (localizationAwayPresentation p hξ : _ →+* _)))
    (g := Localization.awayNatCastMap p (completionToMax p I : _ →+* Completion p I)) ?_ x
  refine IsLocalization.ringHom_ext
    (Submonoid.powers (p : periodPDEnvelopeOfIdeal.Completion p I)) (RingHom.ext fun y ↦ ?_)
  simp [Localization.awayNatCastMap_algebraMap,
    algEquiv_apply_eq_completionToMax p (presentation p hξ).symm (equivOfPresentation e) hg]

/-- **Localized presentations are compatible with the factorization of a Frobenius lift.** Let `ξ`
generate `I`, and let `e` be a presentation of `A[I/p]`. If a ring homomorphism `g` from the
completion of `P` to the completed envelope of `ξ` extends the Frobenius lift `φ` on `A`, then its
localization at `p` corresponds to that of `frobeniusLiftToPD`. -/
theorem localizationAwayPresentation_frobeniusLiftToPD (φ : A →+* A)
    (hφ : DeltaRing.IsFrobeniusLift p φ)
    {g : AdicCompletion (span {(p : P)}) P →+* periodPDEnvelopeCompletion p A ξ}
    (hg : ∀ a, g (algebraMap A _ a) = algebraMap A _ (φ a))
    (y : Localization.Away (p : AdicCompletion (span {(p : P)}) P)) :
    localizationAwayPresentation p hξ (Localization.awayNatCastMap p (frobeniusLiftToPD p I φ hφ)
        (localizationAwayEquivOfPresentation e y)) =
      Localization.awayNatCastMap p g y := by
  refine RingHom.congr_fun
    (f := (localizationAwayPresentation p hξ : _ →+* _).comp
      ((Localization.awayNatCastMap p (frobeniusLiftToPD p I φ hφ)).comp
        (localizationAwayEquivOfPresentation e : _ →+* _)))
    (g := Localization.awayNatCastMap p g) ?_ y
  refine IsLocalization.ringHom_ext (Submonoid.powers (p : AdicCompletion (span {(p : P)}) P))
    (RingHom.ext fun z ↦ ?_)
  simp [Localization.awayNatCastMap_algebraMap,
    ← algEquiv_apply_eq_frobeniusLiftToPD p (presentation p hξ).symm (equivOfPresentation e) φ hφ
      hg]

end Presentation

end Completion

end TauCeti.periodMaxEnvelopeOfIdeal
