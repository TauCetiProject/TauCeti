/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Perfectoid.BDeRham.CompletionEquiv
public import TauCeti.RingTheory.Perfectoid.BDeRham.Map

/-!
# Equivariance of the de Rham completion presentation

When `RingHom.ker (fontaineThetaInvertP R p) = Ideal.span {ξ}` is principal, this file proves that
the canonical completion isomorphism
`AlgHom.bDeRhamPlusEquiv : BDeRhamPlus R p ≃+* AdicCompletion (span {f ξ}) B`
intertwines the functorial action `TauCeti.bDeRhamPlusMap p σR` with `AdicCompletion.mapₐ` of any
compatible endomorphism `σB : B →+* B` preserving `Ideal.span {f ξ}`.

## Main results

* `AlgHom.bDeRhamPlusEquiv_bDeRhamPlusMap`: equivariance of `bDeRhamPlusEquiv` with respect to
  `TauCeti.bDeRhamPlusMap p σR`.

## Provenance

Adapted to Mathlib's native `BDeRhamPlus` from `New.Period.actBdRPlus`
(`src/Lib/PadicHodge/PeriodRings/DeRhamPeriods.lean`) in `grh-lean`
(https://github.com/lsernau/grh-lean at commit `72fead102f663d5c7a407964a13dc0cf9d977207`,
Apache 2.0, Copyright 2026 Anthropic, PBC).

## References

* P. Colmez, *Théorie d'Iwasawa des représentations de de Rham d'un corps local*, Ann. of Math.
  **148** (1998), 485–571.
* J.-M. Fontaine, *Le corps des périodes p-adiques*, Astérisque **223** (1994), 59–111.
-/

public section

open Ideal WittVector TauCeti

namespace AlgHom

section BDeRhamEquivariance

variable {A R B : Type*} [CommRing A] [CommRing R] [CommRing B] {p : ℕ} [Fact p.Prime]
  [Fact ¬IsUnit (p : R)] [IsAdicComplete (span {(p : R)}) R]
  [Algebra A (Localization.Away (p : WittVector p (PreTilt R p)))] [Algebra A B]
  (f : Localization.Away (p : WittVector p (PreTilt R p)) →ₐ[A] B)
  {ξ : Localization.Away (p : WittVector p (PreTilt R p))}
  (hI : RingHom.ker (fontaineThetaInvertP R p) = span {ξ})
  (hsurj : ∀ y : B, ∃ x, f ξ ∣ y - f x)
  (hdvd : ∀ (n : ℕ) (x : Localization.Away (p : WittVector p (PreTilt R p))),
    f ξ ^ n ∣ f x → ξ ^ n ∣ x)

/-- Compatibility of `bDeRhamPlusEquiv` with the functorial action `TauCeti.bDeRhamPlusMap p σR`
and any compatible endomorphism `σB : B →+* B` preserving `span {f ξ}`. -/
theorem bDeRhamPlusEquiv_bDeRhamPlusMap (σR : R →+* R) (σB : B →+* B)
    (hσB : span {f ξ} ≤ (span {f ξ}).comap σB)
    (hcomm : ∀ x,
      σB (f x) = f (Localization.awayNatCastMap p (WittVector.map (PreTilt.map p σR)) x))
    (z : BDeRhamPlus R p) :
    bDeRhamPlusEquiv f hI hsurj hdvd (bDeRhamPlusMap p σR z) =
      AdicCompletion.mapₐ σB.toIntAlgHom hσB (bDeRhamPlusEquiv f hI hsurj hdvd z) := by
  refine AdicCompletion.ext_evalₐ fun n ↦ ?_
  obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective
    (AdicCompletion.evalₐ (RingHom.ker (fontaineThetaInvertP R p)) n z)
  rw [evalₐ_bDeRhamPlusEquiv, evalₐ_bDeRhamPlusMap,
    AdicCompletion.evalₐ_mapₐ σB.toIntAlgHom hσB n (bDeRhamPlusEquiv f hI hsurj hdvd z),
    evalₐ_bDeRhamPlusEquiv, ← hx, fontaineThickeningMap_mk, Ideal.quotientMap_mk,
    Ideal.quotientMap_mk, Ideal.quotientMap_mk]
  exact congrArg (Ideal.Quotient.mk _) (hcomm x).symm

end BDeRhamEquivariance

end AlgHom
