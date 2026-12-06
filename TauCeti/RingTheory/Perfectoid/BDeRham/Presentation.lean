/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Perfectoid.BDeRham.CompletionEquiv
public import TauCeti.RingTheory.Perfectoid.BDeRham.Map
import TauCeti.RingTheory.AdicCompletion.Algebra

/-!
# Filtration, equivariance, and localization of the de Rham completion presentation

When `RingHom.ker (fontaineThetaInvertP R p) = Ideal.span {ξ}` is principal, this file establishes
the structural compatibilities of Mathlib's `BDeRhamPlus R p` and `BDeRham R p` with the canonical
completion isomorphism `AlgHom.bDeRhamPlusEquiv : BDeRhamPlus R p ≃+* AdicCompletion (span {f ξ}) B`
attached to `f : W(R♭)[1/p] →ₐ[A] B`:

* `TauCeti.isLocalization_away_bDeRham`: `BDeRham R p` is a localization of `BDeRhamPlus R p` away
  from `AdicCompletion.of (RingHom.ker (fontaineThetaInvertP R p)) _ ξ` (with no domain or
  discrete-valuation-ring hypothesis).
* `AlgHom.bDeRhamPlusEquiv_bDeRhamPlusMap`: `bDeRhamPlusEquiv` intertwines the functorial action
  `TauCeti.bDeRhamPlusMap p σR` with `AdicCompletion.mapₐ` of any compatible endomorphism `σB` of
  `B`.
* `AlgHom.bDeRhamPlusEquiv_mem_span_pow_iff` and `AlgHom.evalₐ_bDeRhamPlusEquiv_eq_zero_iff`:
  `bDeRhamPlusEquiv` preserves the principal ideal filtration `(ξ) ^ n` and the `n`-th truncation
  kernels `ker (evalₐ _ n)` (hence the canonical adic topology).
* `AlgHom.bDeRhamEquiv` (`AlgHom.bDeRhamEquiv_algebraMap`): extending `bDeRhamPlusEquiv` after
  localizing away from `ξ` gives a canonical ring isomorphism
  `BDeRham R p ≃+* Localization.Away (AdicCompletion.of (Ideal.span {f ξ}) B (f ξ))` compatible
  with `algebraMap (BDeRhamPlus R p) (BDeRham R p)`.

## Provenance

Adapted to Mathlib's native `BDeRhamPlus` and `BDeRham` from `New.Period.BdRPlus` and
`New.Period.BdR` (`src/Lib/PadicHodge/PeriodRings/CrystallineRings.lean`,
`src/Lib/PadicHodge/PeriodRings/DeRhamPeriods.lean`) in `grh-lean`
(https://github.com/lsernau/grh-lean at commit `72fead102f663d5c7a407964a13dc0cf9d977207`,
Apache 2.0, Copyright 2026 Anthropic, PBC).

## References

* P. Colmez, *Théorie d'Iwasawa des représentations de de Rham d'un corps local*, Ann. of Math.
  **148** (1998), 485–571.
* J.-M. Fontaine, *Le corps des périodes p-adiques*, Astérisque **223** (1994), 59–111.
-/

public section

open Ideal WittVector TauCeti

namespace TauCeti

/-- When `RingHom.ker (fontaineThetaInvertP R p) = Ideal.span {ξ}`, Mathlib's `BDeRham R p` is a
localization of `BDeRhamPlus R p` away from the image of `ξ`. -/
theorem isLocalization_away_bDeRham {R : Type*} [CommRing R] (p : ℕ) [Fact p.Prime]
    [Fact ¬IsUnit (p : R)] [IsAdicComplete (span {(p : R)}) R]
    {ξ : Localization.Away (p : WittVector p (PreTilt R p))}
    (hI : RingHom.ker (fontaineThetaInvertP R p) = span {ξ}) :
    IsLocalization.Away (R := BDeRhamPlus R p)
      (AdicCompletion.of (RingHom.ker (fontaineThetaInvertP R p)) _ ξ : BDeRhamPlus R p)
      (BDeRham R p) := by
  let t : BDeRhamPlus R p := AdicCompletion.of (RingHom.ker (fontaineThetaInvertP R p)) _ ξ
  have hle : Submonoid.powers t ≤ bDeRhamSubmonoid R p :=
    Submonoid.powers_le.mpr (mem_bDeRhamSubmonoid_of_ker_eq_span R p hI)
  have hdvd : ∀ m ∈ bDeRhamSubmonoid R p, ∃ s ∈ Submonoid.powers t, m ∣ s := by
    intro m hm
    rw [bDeRhamSubmonoid_def] at hm
    refine Submonoid.closure_induction (motive := fun y _ ↦ ∃ s ∈ Submonoid.powers t, y ∣ s)
      ?_ ⟨1, one_mem _, dvd_rfl⟩ ?_ hm
    · rintro _ ⟨a, ha, rfl⟩
      have hξa : a ∣ ξ := Ideal.mem_span_singleton.mp (ha ▸ hI ▸ Ideal.subset_span rfl)
      exact ⟨t, Submonoid.mem_powers t, map_dvd
        (algebraMap (Localization.Away (p : WittVector p (PreTilt R p))) (BDeRhamPlus R p)) hξa⟩
    · rintro x y _ _ ⟨s₁, hs₁, h₁⟩ ⟨s₂, hs₂, h₂⟩
      exact ⟨s₁ * s₂, mul_mem hs₁ hs₂, mul_dvd_mul h₁ h₂⟩
  exact (IsLocalization.iff_of_le_of_exists_dvd (Submonoid.powers t) (bDeRhamSubmonoid R p) hle
    hdvd).mpr (isLocalization_bDeRham R p)

end TauCeti

namespace AlgHom

section BDeRhamPresentation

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

/-- `bDeRhamPlusEquiv` preserves the principal ideal filtration generated by the image of `ξ`. -/
theorem bDeRhamPlusEquiv_mem_span_pow_iff (n : ℕ) (z : BDeRhamPlus R p) :
    bDeRhamPlusEquiv f hI hsurj hdvd z ∈
        span {AdicCompletion.of (span {f ξ}) B (f ξ)} ^ n ↔
      z ∈ span {(algebraMap (Localization.Away (p : WittVector p (PreTilt R p)))
        (BDeRhamPlus R p) ξ)} ^ n := by
  have hξ : bDeRhamPlusEquiv f hI hsurj hdvd
      (algebraMap (Localization.Away (p : WittVector p (PreTilt R p))) (BDeRhamPlus R p) ξ) =
      AdicCompletion.of (span {f ξ}) B (f ξ) :=
    bDeRhamPlusEquiv_of f hI hsurj hdvd ξ
  rw [Ideal.span_singleton_pow, Ideal.span_singleton_pow, Ideal.mem_span_singleton,
    Ideal.mem_span_singleton]
  constructor
  · rintro ⟨w, hw⟩
    refine ⟨(bDeRhamPlusEquiv f hI hsurj hdvd).symm w,
      (bDeRhamPlusEquiv f hI hsurj hdvd).injective ?_⟩
    simpa [map_mul, map_pow, hξ] using hw
  · rintro ⟨w, rfl⟩
    exact ⟨bDeRhamPlusEquiv f hI hsurj hdvd w, by simp [map_mul, map_pow, hξ]⟩

/-- `bDeRhamPlusEquiv` preserves the `n`-th truncation kernels `ker (evalₐ _ n)` (hence the
canonical adic topology on `BDeRhamPlus R p`). -/
theorem evalₐ_bDeRhamPlusEquiv_eq_zero_iff (n : ℕ) (z : BDeRhamPlus R p) :
    AdicCompletion.evalₐ (span {f ξ}) n (bDeRhamPlusEquiv f hI hsurj hdvd z) = 0 ↔
      AdicCompletion.evalₐ (RingHom.ker (fontaineThetaInvertP R p)) n z = 0 := by
  have hfg₁ : (RingHom.ker (fontaineThetaInvertP R p)).FG :=
    hI ▸ Submodule.fg_span_singleton ξ
  have hfg₂ : (span {f ξ}).FG := Submodule.fg_span_singleton (f ξ)
  let z' : AdicCompletion (RingHom.ker (fontaineThetaInvertP R p))
      (Localization.Away (p : WittVector p (PreTilt R p))) := z
  have hmap₁ : (RingHom.ker (fontaineThetaInvertP R p) ^ n).map
      (algebraMap (Localization.Away (p : WittVector p (PreTilt R p)))
        (AdicCompletion (RingHom.ker (fontaineThetaInvertP R p))
          (Localization.Away (p : WittVector p (PreTilt R p))))) =
      span {(algebraMap (Localization.Away (p : WittVector p (PreTilt R p)))
        (AdicCompletion (RingHom.ker (fontaineThetaInvertP R p))
          (Localization.Away (p : WittVector p (PreTilt R p)))) ξ)} ^ n := by
    rw [Ideal.map_pow, hI, Ideal.map_span, Set.image_singleton]
  have h₁ : AdicCompletion.evalₐ (RingHom.ker (fontaineThetaInvertP R p)) n z' = 0 ↔
      z' ∈ span {(algebraMap (Localization.Away (p : WittVector p (PreTilt R p)))
        (AdicCompletion (RingHom.ker (fontaineThetaInvertP R p))
          (Localization.Away (p : WittVector p (PreTilt R p)))) ξ)} ^ n := by
    rw [← RingHom.mem_ker, AdicCompletion.ker_evalₐ_eq_map_pow hfg₁, hmap₁]
  have h₂ : AdicCompletion.evalₐ (span {f ξ}) n (bDeRhamPlusEquiv f hI hsurj hdvd z) = 0 ↔
      bDeRhamPlusEquiv f hI hsurj hdvd z ∈
        span {AdicCompletion.of (span {f ξ}) B (f ξ)} ^ n := by
    rw [← RingHom.mem_ker, AdicCompletion.ker_evalₐ_eq_map_pow hfg₂, Ideal.map_pow,
      Ideal.map_span, Set.image_singleton]
    rfl
  exact h₂.trans ((bDeRhamPlusEquiv_mem_span_pow_iff f hI hsurj hdvd n z).trans h₁.symm)

include hI hsurj hdvd in
/-- Canonical ring isomorphism extending `bDeRhamPlusEquiv` after localizing away from `ξ`,
identifying Mathlib's `BDeRham R p` with `Localization.Away (of (f ξ))`. -/
noncomputable def bDeRhamEquiv :
    BDeRham R p ≃+* Localization.Away (AdicCompletion.of (span {f ξ}) B (f ξ)) := by
  let t : BDeRhamPlus R p := AdicCompletion.of (RingHom.ker (fontaineThetaInvertP R p)) _ ξ
  letI : IsLocalization.Away t (BDeRham R p) := isLocalization_away_bDeRham p hI
  exact IsLocalization.ringEquivOfRingEquiv _ _ (bDeRhamPlusEquiv f hI hsurj hdvd)
    (show (Submonoid.powers t).map _ =
        Submonoid.powers (AdicCompletion.of (span {f ξ}) B (f ξ)) by
      rw [Submonoid.map_powers]
      exact congrArg Submonoid.powers (bDeRhamPlusEquiv_of f hI hsurj hdvd ξ))

/-- `bDeRhamEquiv` extends `bDeRhamPlusEquiv` along `algebraMap (BDeRhamPlus R p) (BDeRham R p)`. -/
@[simp]
theorem bDeRhamEquiv_algebraMap (z : BDeRhamPlus R p) :
    bDeRhamEquiv f hI hsurj hdvd (algebraMap (BDeRhamPlus R p) (BDeRham R p) z) =
      algebraMap _ _ (bDeRhamPlusEquiv f hI hsurj hdvd z) := by
  let t : BDeRhamPlus R p := AdicCompletion.of (RingHom.ker (fontaineThetaInvertP R p)) _ ξ
  let : IsLocalization.Away t (BDeRham R p) := isLocalization_away_bDeRham p hI
  exact IsLocalization.ringEquivOfRingEquiv_eq
    (show (Submonoid.powers t).map (bDeRhamPlusEquiv f hI hsurj hdvd).toMonoidHom =
        Submonoid.powers (AdicCompletion.of (span {f ξ}) B (f ξ)) by
      rw [Submonoid.map_powers]
      exact congrArg Submonoid.powers (bDeRhamPlusEquiv_of f hI hsurj hdvd ξ)) z

end BDeRhamPresentation

end AlgHom
