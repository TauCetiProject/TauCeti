/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.RingTheory.DividedPowers.Padic.PrincipalEnvelope.Series
public import TauCeti.RingTheory.Perfectoid.BDeRham.Series
public import TauCeti.RingTheory.Perfectoid.PeriodRing.BDeRham.Plus.Basic

/-!
# Factorization of the crystalline comparison through integral series

Let `ξ` generate the kernel of Fontaine's `θ` and suppose that `[p, ξ]` is weakly regular.
We identify the composite `A_cris → A_inf⟦X⟧ / (ξ - pX) → B_dR⁺` with the crystalline
comparison. Density of the algebraic envelope alone does not suffice since `p` is a unit in
the target. At de Rham level `n`, multiplying the difference by `n!` puts it in the image
of the series quotient modulo `Xⁿ`, where `p`-adic separation applies.

This is the separated-series input to Fontaine–Ouyang, *Theory of p-adic Galois
representations*, Lemma 6.12, pp. 119–121.
-/

public section

open Ideal TauCeti.PowerSeries WittVector RingTheory.Sequence

namespace TauCeti.Perfectoid.ACris

variable {R : Type*} [CommRing R] {p : ℕ} [Fact p.Prime] [Fact ¬IsUnit (p : R)]
  {ξ : _root_.WittVector p (PreTilt R p)}
  (hreg : IsWeaklyRegular (_root_.WittVector p (PreTilt R p))
    [(p : _root_.WittVector p (PreTilt R p)), ξ])

variable [IsAdicComplete (span {(p : R)}) R]

open periodPDEnvelopeCompletion

/-- If `ξ` generates the kernel of `θ` and `[p, ξ]` is weakly regular, the crystalline
comparison factors through the integral series ring in `ξ / p`. -/
theorem toBDeRhamPlus_eq_comp_toLinearQuotient
    (hker : RingHom.ker (fontaineTheta R p) = span {ξ}) :
    toBDeRhamPlus p ⟨ξ, hker, hreg⟩ =
      (LinearQuotient.toBDeRhamPlus hker).comp ((toLinearQuotient hreg).comp
        (periodPDEnvelopeOfIdeal.Completion.presentation p hker : _ →+* _)) := by
  refine RingHom.ext fun x ↦ ?_
  rw [toBDeRhamPlus_eq_toAdicCompletion_presentation p hker hreg, RingHom.comp_apply,
    LinearQuotient.toBDeRhamPlus_eq_toAdicCompletion,
    toAdicCompletion_eq_comp_toLinearQuotient hreg (ker_fontaineThetaInvertP_eq_span R p hker)]
  rw [RingHom.comp_apply, RingHom.comp_apply, RingHom.coe_coe]

end TauCeti.Perfectoid.ACris
