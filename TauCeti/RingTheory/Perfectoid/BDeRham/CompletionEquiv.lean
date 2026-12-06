/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.AdicCompletion.AlgHom
public import TauCeti.RingTheory.Perfectoid.BDeRham.Valuation
import TauCeti.RingTheory.AdicCompletion.Algebra

/-!
# Canonical completion presentation of `BDeRhamPlus`

Given an `A`-algebra homomorphism `f : W(R♭)[1/p] →ₐ[A] B` where
`ker (fontaineThetaInvertP R p) = (ξ)`, such that `f` is surjective modulo `f ξ` and divisibility
by `ξ ^ n` descends along `f` for every `n`, the generic isomorphism
`AdicCompletion.mapEquivOfSpanSingleton` identifies Mathlib's `BDeRhamPlus R p` canonically with
the `(f ξ)`-adic completion `AdicCompletion (Ideal.span {f ξ}) B` (`AlgHom.bDeRhamPlusEquiv`),
compatibly with `fontaineThetaBDeRhamPlus` (`AlgHom.bDeRhamPlusEquiv_fontaineThetaBDeRhamPlus`).

## Main definitions and results

* `AlgHom.bDeRhamPlusEquiv`: canonical ring isomorphism
  `BDeRhamPlus R p ≃+* AdicCompletion (Ideal.span {f ξ}) B`, specializing
  `AdicCompletion.mapEquivOfSpanSingleton` to `ker (fontaineThetaInvertP R p) = span {ξ}`, with
  `AlgHom.bDeRhamPlusEquiv_apply`, `AlgHom.evalₐ_bDeRhamPlusEquiv`, `AlgHom.bDeRhamPlusEquiv_of`,
  and `AlgHom.bDeRhamPlusEquiv_symm_of`.
* `AlgHom.bDeRhamPlusEquiv_fontaineThetaBDeRhamPlus`: compatibility with
  `fontaineThetaBDeRhamPlus R p`.
* `AlgHom.bDeRhamPlusEquiv_mem_span_pow_iff` and `AlgHom.evalₐ_bDeRhamPlusEquiv_eq_zero_iff`:
  preservation of the principal ideal filtration `(ξ) ^ n` and truncation kernels `ker (evalₐ _ n)`.
* `AlgHom.bDeRhamEquiv` (`AlgHom.bDeRhamEquiv_algebraMap`, `AlgHom.bDeRhamEquiv_symm_algebraMap`):
  extension of `bDeRhamPlusEquiv` after localizing away from `ξ` to Mathlib's `BDeRham R p`.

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

open Ideal WittVector TauCeti

namespace AlgHom

section BDeRhamPlusEquiv

variable {A R B : Type*} [CommRing A] [CommRing R] [CommRing B] {p : ℕ} [Fact p.Prime]
  [Fact ¬IsUnit (p : R)] [IsAdicComplete (span {(p : R)}) R]
  [Algebra A (Localization.Away (p : WittVector p (PreTilt R p)))] [Algebra A B]
  (f : Localization.Away (p : WittVector p (PreTilt R p)) →ₐ[A] B)
  {ξ : Localization.Away (p : WittVector p (PreTilt R p))}
  (hI : RingHom.ker (fontaineThetaInvertP R p) = span {ξ})
  (hsurj : ∀ y : B, ∃ x, f ξ ∣ y - f x)
  (hdvd : ∀ (n : ℕ) (x : Localization.Away (p : WittVector p (PreTilt R p))),
    f ξ ^ n ∣ f x → ξ ^ n ∣ x)

include hI hsurj hdvd in
/-- Canonical ring isomorphism identifying Mathlib's `BDeRhamPlus R p` (which is definitionally
`AdicCompletion (RingHom.ker (fontaineThetaInvertP R p)) _`) with the `(f ξ)`-adic completion of
`B` under `f : W(R♭)[1/p] →ₐ[A] B`. -/
noncomputable def bDeRhamPlusEquiv :
    BDeRhamPlus R p ≃+* AdicCompletion (span {f ξ}) B :=
  -- `BDeRhamPlus R p` is definitionally `AdicCompletion (ker (fontaineThetaInvertP R p)) _`.
  (AdicCompletion.mapEquivOfSpanSingleton f hI hsurj hdvd).toRingEquiv

/-- `bDeRhamPlusEquiv` agrees pointwise with `AdicCompletion.mapEquivOfSpanSingleton`. -/
theorem bDeRhamPlusEquiv_apply (z : BDeRhamPlus R p) :
    bDeRhamPlusEquiv f hI hsurj hdvd z =
      AdicCompletion.mapEquivOfSpanSingleton f hI hsurj hdvd z := by
  unfold bDeRhamPlusEquiv; rfl

/-- `bDeRhamPlusEquiv` intertwines `AdicCompletion.evalₐ` with `Ideal.quotientMap`. -/
@[simp]
theorem evalₐ_bDeRhamPlusEquiv (n : ℕ) (z : BDeRhamPlus R p) :
    AdicCompletion.evalₐ (span {f ξ}) n (bDeRhamPlusEquiv f hI hsurj hdvd z) =
      Ideal.quotientMap (span {f ξ} ^ n) f.toRingHom
        ((Ideal.pow_right_mono
          (hI ▸ (Ideal.span_singleton_le_iff_mem _).mpr (Ideal.subset_span rfl)) n).trans
          (Ideal.le_comap_pow f.toRingHom n))
        (AdicCompletion.evalₐ (RingHom.ker (fontaineThetaInvertP R p)) n z) :=
  AdicCompletion.evalₐ_mapEquivOfSpanSingleton f hI hsurj hdvd n z

/-- `bDeRhamPlusEquiv` intertwines `AdicCompletion.of` along `f`. -/
@[simp]
theorem bDeRhamPlusEquiv_of (x : Localization.Away (p : WittVector p (PreTilt R p))) :
    bDeRhamPlusEquiv f hI hsurj hdvd
        (AdicCompletion.of (RingHom.ker (fontaineThetaInvertP R p)) _ x) =
      AdicCompletion.of (span {f ξ}) B (f x) :=
  AdicCompletion.mapEquivOfSpanSingleton_of f hI hsurj hdvd x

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
    rw [evalₐ_bDeRhamPlusEquiv, ← hx, Ideal.quotientMap_mk, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe]
  have hbfx : Ideal.Quotient.mk (span {f ξ}) b = Ideal.Quotient.mk (span {f ξ}) (f x) :=
    hb.symm.trans (AdicCompletion.evalOneₐ_eq_mk_of_evalₐ_one hmap)
  have hspan : span {f ξ} ≤ RingHom.ker θB := by
    rw [span_singleton_le_iff_mem, RingHom.mem_ker]
    have h0 : (θB.comp f.toRingHom) ξ = 0 := by
      rw [hθ, ← RingHom.mem_ker, hI]; exact subset_span rfl
    simpa [RingHom.comp_apply] using h0
  have hsub : b - f x ∈ RingHom.ker θB := hspan (Ideal.Quotient.eq.mp hbfx)
  rw [RingHom.mem_ker, map_sub, sub_eq_zero] at hsub
  exact (hsub.trans (RingHom.congr_fun hθ x)).trans
    (fontaineThetaBDeRhamPlus_eq_of_evalOneₐ R p z x
      (AdicCompletion.evalOneₐ_eq_mk_of_evalₐ_one hx.symm)).symm

/-- `bDeRhamPlusEquiv` preserves the principal ideal filtration generated by the image of `ξ`. -/
theorem bDeRhamPlusEquiv_mem_span_pow_iff (n : ℕ) (z : BDeRhamPlus R p) :
    bDeRhamPlusEquiv f hI hsurj hdvd z ∈
        span {AdicCompletion.of (span {f ξ}) B (f ξ)} ^ n ↔
      z ∈ span {(algebraMap (Localization.Away (p : WittVector p (PreTilt R p)))
        (BDeRhamPlus R p) ξ)} ^ n := by
  have hmap : (span {(algebraMap (Localization.Away (p : WittVector p (PreTilt R p)))
        (BDeRhamPlus R p) ξ)} ^ n).map (bDeRhamPlusEquiv f hI hsurj hdvd : BDeRhamPlus R p →+* _) =
      span {AdicCompletion.of (span {f ξ}) B (f ξ)} ^ n := by
    rw [Ideal.map_pow, Ideal.map_span, Set.image_singleton, RingEquiv.coe_toRingHom]
    exact congrArg (fun a ↦ span {a} ^ n) (bDeRhamPlusEquiv_of f hI hsurj hdvd ξ)
  rw [← hmap]
  exact Ideal.apply_mem_of_equiv_iff

/-- `bDeRhamPlusEquiv` preserves the `n`-th truncation kernels `ker (evalₐ _ n)` (hence the
canonical adic topology on `BDeRhamPlus R p`). -/
theorem evalₐ_bDeRhamPlusEquiv_eq_zero_iff (n : ℕ) (z : BDeRhamPlus R p) :
    AdicCompletion.evalₐ (span {f ξ}) n (bDeRhamPlusEquiv f hI hsurj hdvd z) = 0 ↔
      AdicCompletion.evalₐ (RingHom.ker (fontaineThetaInvertP R p)) n z = 0 := by
  have hfg₁ : (RingHom.ker (fontaineThetaInvertP R p)).FG :=
    hI ▸ Submodule.fg_span_singleton ξ
  have hfg₂ : (span {f ξ}).FG := Submodule.fg_span_singleton (f ξ)
  -- `BDeRhamPlus R p` is definitionally `AdicCompletion (ker (fontaineThetaInvertP R p)) _`.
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
      Ideal.map_span, Set.image_singleton, AdicCompletion.algebraMap_apply,
      Algebra.algebraMap_self, RingHom.id_apply]
  exact h₂.trans ((bDeRhamPlusEquiv_mem_span_pow_iff f hI hsurj hdvd n z).trans h₁.symm)

/-- `bDeRhamPlusEquiv` maps `Submonoid.powers (algebraMap _ (BDeRhamPlus R p) ξ)` onto
`Submonoid.powers (of (f ξ))`. -/
theorem map_powers_bDeRhamPlusEquiv :
    (Submonoid.powers
        (algebraMap (Localization.Away (p : WittVector p (PreTilt R p))) (BDeRhamPlus R p) ξ)).map
        (bDeRhamPlusEquiv f hI hsurj hdvd).toMonoidHom =
      Submonoid.powers (AdicCompletion.of (span {f ξ}) B (f ξ)) := by
  rw [Submonoid.map_powers]
  exact congrArg Submonoid.powers (bDeRhamPlusEquiv_of f hI hsurj hdvd ξ)

include hI hsurj hdvd in
/-- Canonical ring isomorphism extending `bDeRhamPlusEquiv` after localizing away from `ξ`,
identifying Mathlib's `BDeRham R p` with `Localization.Away (of (f ξ))`. -/
noncomputable def bDeRhamEquiv :
    BDeRham R p ≃+* Localization.Away (AdicCompletion.of (span {f ξ}) B (f ξ)) := by
  letI : IsLocalization.Away
      (algebraMap (Localization.Away (p : WittVector p (PreTilt R p))) (BDeRhamPlus R p) ξ)
      (BDeRham R p) := isLocalization_away_bDeRham R p hI
  exact IsLocalization.ringEquivOfRingEquiv _ _ (bDeRhamPlusEquiv f hI hsurj hdvd)
    (map_powers_bDeRhamPlusEquiv f hI hsurj hdvd)

/-- `bDeRhamEquiv` extends `bDeRhamPlusEquiv` along `algebraMap (BDeRhamPlus R p) (BDeRham R p)`. -/
@[simp]
theorem bDeRhamEquiv_algebraMap (z : BDeRhamPlus R p) :
    bDeRhamEquiv f hI hsurj hdvd (algebraMap (BDeRhamPlus R p) (BDeRham R p) z) =
      algebraMap _ _ (bDeRhamPlusEquiv f hI hsurj hdvd z) := by
  let : IsLocalization.Away
      (algebraMap (Localization.Away (p : WittVector p (PreTilt R p))) (BDeRhamPlus R p) ξ)
      (BDeRham R p) := isLocalization_away_bDeRham R p hI
  exact IsLocalization.ringEquivOfRingEquiv_eq (map_powers_bDeRhamPlusEquiv f hI hsurj hdvd) z

/-- The inverse of `bDeRhamEquiv` extends `(bDeRhamPlusEquiv).symm` along `algebraMap`. -/
@[simp]
theorem bDeRhamEquiv_symm_algebraMap (y : AdicCompletion (span {f ξ}) B) :
    (bDeRhamEquiv f hI hsurj hdvd).symm (algebraMap _ _ y) =
      algebraMap (BDeRhamPlus R p) (BDeRham R p) ((bDeRhamPlusEquiv f hI hsurj hdvd).symm y) := by
  rw [RingEquiv.symm_apply_eq, bDeRhamEquiv_algebraMap, RingEquiv.apply_symm_apply]

end BDeRhamPlusEquiv

end AlgHom
