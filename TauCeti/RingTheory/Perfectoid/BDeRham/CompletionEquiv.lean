/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.AdicCompletion.AlgHom
public import TauCeti.RingTheory.Perfectoid.BDeRham.Valuation
import TauCeti.RingTheory.Ideal.Quotient.QuotientMap

/-!
# Canonical completion presentation of `BDeRhamPlus`

Given a `ℤ`-algebra homomorphism `f : W(R♭)[1/p] →ₐ[ℤ] B` where
`ker (fontaineThetaInvertP R p) = (ξ)`, such that `f` is surjective modulo `f ξ` and divisibility
by `ξ ^ n` descends along `f` for every `n`, the induced quotient maps
`W(R♭)[1/p] ⧸ (ξ) ^ n →+* B ⧸ (f ξ) ^ n` are bijective by `Ideal.quotientMap_pow_bijective`. This
identifies Mathlib's `BDeRhamPlus R p` canonically with the `(f ξ)`-adic completion
`AdicCompletion (Ideal.span {f ξ}) B` (`TauCeti.bDeRhamPlusEquiv`), compatibly with
`AdicCompletion.of`, `AdicCompletion.evalₐ`, `fontaineThetaBDeRhamPlus`, and commuting
endomorphisms.

## Main definitions and results

* `TauCeti.ker_fontaineThetaInvertP_le_comap`: `ker (fontaineThetaInvertP R p)` maps into
  `Ideal.span {f ξ}` under `f`.
* `TauCeti.span_le_ker_of_comp_eq`: any `θB : B →+* R[1/p]` with
  `θB.comp f.toRingHom = fontaineThetaInvertP R p` vanishes on `Ideal.span {f ξ}`.
* `TauCeti.bDeRhamPlusEquiv`: canonical ring isomorphism
  `BDeRhamPlus R p ≃+* AdicCompletion (Ideal.span {f ξ}) B`, with characteristic lemmas
  `TauCeti.bDeRhamPlusEquiv_apply`, `TauCeti.evalₐ_bDeRhamPlusEquiv`, `TauCeti.bDeRhamPlusEquiv_of`,
  and `TauCeti.bDeRhamPlusEquiv_symm_of`.
* `TauCeti.bDeRhamPlusEquiv_fontaineThetaBDeRhamPlus`: compatibility with
  `fontaineThetaBDeRhamPlus R p`.
* `TauCeti.bDeRhamPlusEquiv_mapₐ`: compatibility with commuting endomorphisms via
  `AdicCompletion.mapₐ_comm`.

## Provenance

Adapted to Mathlib's native `BDeRhamPlus` from `New.Period.BdRPlus`
(`src/Lib/PadicHodge/PeriodRings/CrystallineRings.lean`) in `grh-lean`
(https://github.com/lsernau/grh-lean at commit `72fead102f663d5c7a407964a13dc0cf9d977207`,
Apache 2.0, Copyright 2026 Anthropic, PBC).

## References

* P. Colmez, *Théorie d'Iwasawa des représentations de de Rham d'un corps local*, Ann. of Math.
  **148** (1998), 485–571.
* J.-M. Fontaine, *Le corps des périodes p-adiques*, Astérisque **223** (1994), 59–111.
-/

public section

open Ideal WittVector

namespace TauCeti

section BDeRhamPlusEquiv

variable {R B : Type*} [CommRing R] [CommRing B] {p : ℕ} [Fact p.Prime] [Fact ¬IsUnit (p : R)]
  [IsAdicComplete (span {(p : R)}) R]
  (f : Localization.Away (p : WittVector p (PreTilt R p)) →ₐ[ℤ] B)
  {ξ : Localization.Away (p : WittVector p (PreTilt R p))}
  (hI : RingHom.ker (fontaineThetaInvertP R p) = span {ξ})

include hI in
/-- Under `f`, `ker (fontaineThetaInvertP R p) = span {ξ}` maps into `span {f ξ}`. -/
theorem ker_fontaineThetaInvertP_le_comap :
    RingHom.ker (fontaineThetaInvertP R p) ≤ (span {f ξ}).comap f := by
  rw [hI, span_singleton_le_iff_mem, mem_comap]
  exact subset_span rfl

include hI in
/-- Any `θB : B →+* R[1/p]` satisfying `θB.comp f.toRingHom = fontaineThetaInvertP R p` vanishes on
`span {f ξ}`. -/
theorem span_le_ker_of_comp_eq (θB : B →+* Localization.Away (p : R))
    (hθ : θB.comp f.toRingHom = fontaineThetaInvertP R p) :
    span {f ξ} ≤ RingHom.ker θB := by
  rw [span_singleton_le_iff_mem, RingHom.mem_ker]
  have h0 : (θB.comp f.toRingHom) ξ = 0 := by
    rw [hθ, ← RingHom.mem_ker, hI]; exact subset_span rfl
  exact h0

variable (hsurj : ∀ y : B, ∃ x, f ξ ∣ y - f x)
  (hdvd : ∀ (n : ℕ) (x : Localization.Away (p : WittVector p (PreTilt R p))),
    f ξ ^ n ∣ f x → ξ ^ n ∣ x)

include hI hsurj hdvd in
/-- Canonical ring isomorphism identifying Mathlib's `BDeRhamPlus R p` (which is definitionally
`AdicCompletion (RingHom.ker (fontaineThetaInvertP R p)) _`) with the `(f ξ)`-adic completion of
`B` under `f : W(R♭)[1/p] →ₐ[ℤ] B`, assuming `f` is surjective modulo `f ξ` and `ξ ^ n`-divisibility
descends along `f`. -/
noncomputable def bDeRhamPlusEquiv : BDeRhamPlus R p ≃+* AdicCompletion (span {f ξ}) B :=
  -- `BDeRhamPlus R p` is definitionally `AdicCompletion (ker (fontaineThetaInvertP R p)) _`.
  RingEquiv.ofBijective
      (AdicCompletion.mapₐ f (ker_fontaineThetaInvertP_le_comap f hI)).toRingHom <|
    AdicCompletion.mapₐ_bijective f (ker_fontaineThetaInvertP_le_comap f hI)
      fun n ↦ Ideal.quotientMap_pow_bijective f.toRingHom hI hsurj n (hdvd n)

/-- `bDeRhamPlusEquiv` agrees pointwise with `AdicCompletion.mapₐ f`. -/
theorem bDeRhamPlusEquiv_apply (z : BDeRhamPlus R p) :
    bDeRhamPlusEquiv f hI hsurj hdvd z =
      AdicCompletion.mapₐ f (ker_fontaineThetaInvertP_le_comap f hI) z := by
  simp only [bDeRhamPlusEquiv]; rfl

/-- `bDeRhamPlusEquiv` intertwines `AdicCompletion.evalₐ` with `Ideal.quotientMap`. -/
@[simp]
theorem evalₐ_bDeRhamPlusEquiv (n : ℕ) (z : BDeRhamPlus R p) :
    AdicCompletion.evalₐ (span {f ξ}) n (bDeRhamPlusEquiv f hI hsurj hdvd z) =
      Ideal.quotientMap (span {f ξ} ^ n) f.toRingHom
        ((Ideal.pow_right_mono (ker_fontaineThetaInvertP_le_comap f hI) n).trans
          (Ideal.le_comap_pow f.toRingHom n))
        (AdicCompletion.evalₐ (RingHom.ker (fontaineThetaInvertP R p)) n z) :=
  AdicCompletion.evalₐ_mapₐ f (ker_fontaineThetaInvertP_le_comap f hI) n z

/-- `bDeRhamPlusEquiv` intertwines the canonical maps `AdicCompletion.of` along `f`. -/
@[simp]
theorem bDeRhamPlusEquiv_of (x : Localization.Away (p : WittVector p (PreTilt R p))) :
    bDeRhamPlusEquiv f hI hsurj hdvd
        (AdicCompletion.of (RingHom.ker (fontaineThetaInvertP R p)) _ x) =
      AdicCompletion.of (span {f ξ}) B (f x) :=
  AdicCompletion.mapₐ_of f (ker_fontaineThetaInvertP_le_comap f hI) x

/-- The inverse of `bDeRhamPlusEquiv` sends `AdicCompletion.of _ B (f x)` back to
`AdicCompletion.of _ _ x`. -/
@[simp]
theorem bDeRhamPlusEquiv_symm_of (x : Localization.Away (p : WittVector p (PreTilt R p))) :
    (bDeRhamPlusEquiv f hI hsurj hdvd).symm (AdicCompletion.of (span {f ξ}) B (f x)) =
      AdicCompletion.of (RingHom.ker (fontaineThetaInvertP R p)) _ x :=
  (bDeRhamPlusEquiv f hI hsurj hdvd).injective (by simp)

/-- Compatibility of `bDeRhamPlusEquiv` with `fontaineThetaBDeRhamPlus R p`: if `b : B` represents
`evalOneₐ (span {f ξ}) (bDeRhamPlusEquiv ... z)`, then `θB b = fontaineThetaBDeRhamPlus R p z`. -/
theorem bDeRhamPlusEquiv_fontaineThetaBDeRhamPlus (θB : B →+* Localization.Away (p : R))
    (hθ : θB.comp f.toRingHom = fontaineThetaInvertP R p) (z : BDeRhamPlus R p) (b : B)
    (hb : AdicCompletion.evalOneₐ (span {f ξ}) (bDeRhamPlusEquiv f hI hsurj hdvd z) =
      Ideal.Quotient.mk (span {f ξ}) b) :
    θB b = fontaineThetaBDeRhamPlus R p z := by
  obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective
    (AdicCompletion.evalₐ (RingHom.ker (fontaineThetaInvertP R p)) 1 z)
  have hmap : AdicCompletion.evalₐ (span {f ξ}) 1 (bDeRhamPlusEquiv f hI hsurj hdvd z) =
      Ideal.Quotient.mk (span {f ξ} ^ 1) (f x) := by
    rw [evalₐ_bDeRhamPlusEquiv, ← hx, Ideal.quotientMap_mk]; rfl
  have hbfx : Ideal.Quotient.mk (span {f ξ}) b = Ideal.Quotient.mk (span {f ξ}) (f x) := by
    rw [← hb, ← AdicCompletion.factorₐ_evalₐ_one, hmap]
    exact Ideal.Quotient.factor_mk (le_of_eq (pow_one _)) (f x)
  have hθb : θB b = fontaineThetaInvertP R p x := by
    have hsub : b - f x ∈ RingHom.ker θB :=
      span_le_ker_of_comp_eq f hI θB hθ (Ideal.Quotient.eq.mp hbfx)
    rw [RingHom.mem_ker, map_sub, sub_eq_zero] at hsub
    exact hsub.trans (RingHom.congr_fun hθ x)
  have hθz : fontaineThetaBDeRhamPlus R p z = fontaineThetaInvertP R p x := by
    -- `BDeRhamPlus R p` is definitionally `AdicCompletion (ker (fontaineThetaInvertP R p)) _`,
    -- and `fontaineThetaBDeRhamPlus` is non-exposed, so we go via `ker_fontaineThetaBDeRhamPlus`.
    let z' : AdicCompletion (RingHom.ker (fontaineThetaInvertP R p))
        (Localization.Away (p : WittVector p (PreTilt R p))) := z
    let ox : AdicCompletion (RingHom.ker (fontaineThetaInvertP R p))
        (Localization.Away (p : WittVector p (PreTilt R p))) :=
      AdicCompletion.of (RingHom.ker (fontaineThetaInvertP R p)) _ x
    let oxB : BDeRhamPlus R p := ox
    have hker : z - oxB ∈ RingHom.ker (fontaineThetaBDeRhamPlus R p) := by
      rw [ker_fontaineThetaBDeRhamPlus]
      have h1 : AdicCompletion.evalₐ (RingHom.ker (fontaineThetaInvertP R p)) 1 (z' - ox) = 0 := by
        rw [map_sub, ← hx, AdicCompletion.evalₐ_of, sub_self]
      exact (AdicCompletion.factorₐ_evalₐ_one _ (z' - ox)).symm.trans (by rw [h1, map_zero])
    rw [RingHom.mem_ker, map_sub, fontaineThetaBDeRhamPlus_of, sub_eq_zero] at hker
    exact hker
  exact hθb.trans hθz.symm

/-- Compatibility of `bDeRhamPlusEquiv` with commuting endomorphisms via
`AdicCompletion.mapₐ_comm`. -/
theorem bDeRhamPlusEquiv_mapₐ
    (σ₀ : Localization.Away (p : WittVector p (PreTilt R p)) →ₐ[ℤ]
      Localization.Away (p : WittVector p (PreTilt R p)))
    (σB : B →ₐ[ℤ] B) (hcomm : ∀ x, σB (f x) = f (σ₀ x))
    (hσ₀ : RingHom.ker (fontaineThetaInvertP R p) ≤
      (RingHom.ker (fontaineThetaInvertP R p)).comap σ₀)
    (hσB : span {f ξ} ≤ (span {f ξ}).comap σB) (z : BDeRhamPlus R p) :
    bDeRhamPlusEquiv f hI hsurj hdvd (AdicCompletion.mapₐ σ₀ hσ₀ z) =
      AdicCompletion.mapₐ σB hσB (bDeRhamPlusEquiv f hI hsurj hdvd z) :=
  AdicCompletion.mapₐ_comm f (ker_fontaineThetaInvertP_le_comap f hI) σ₀ hσ₀ σB hσB hcomm z

end BDeRhamPlusEquiv

end TauCeti
