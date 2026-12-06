/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.AdicCompletion.AlgHom
public import TauCeti.RingTheory.Perfectoid.BDeRham.Valuation
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Canonical completion presentation of `BDeRhamPlus`

Given a ring homomorphism `f : S →+* S'` and an ideal `I = (ξ)` of `S` such that `f` is surjective
modulo `f ξ` and divisibility by `ξ ^ n` descends along `f` for every `n`, the induced quotient
maps `S ⧸ I ^ n →+* S' ⧸ (f ξ) ^ n` are bijective for every `n`
(`TauCeti.quotientMap_pow_bijective`).

Specializing to `S = W(R♭)[1/p]` with `ker θ[1/p] = (ξ)` and a ring `B` (such as `B⁺ = A_max[1/p]`)
under `f : W(R♭)[1/p] →+* B` identifies Mathlib's `BDeRhamPlus R p` canonically with the
`(f ξ)`-adic completion `AdicCompletion (Ideal.span {f ξ}) B` (`TauCeti.bDeRhamPlusEquiv`),
compatibly with `AdicCompletion.of`, Fontaine's map `θ`, and commuting endomorphisms.

## Main definitions and results

* `TauCeti.quotientMap_pow_bijective`: bijectivity of `S ⧸ I ^ n →+* S' ⧸ (f ξ) ^ n` for all `n`.
* `TauCeti.bDeRhamPlusEquiv`: canonical ring isomorphism
  `BDeRhamPlus R p ≃+* AdicCompletion (Ideal.span {f ξ}) B`.
* `TauCeti.bDeRhamPlusEquiv_of`: compatibility with `AdicCompletion.of`.
* `TauCeti.bDeRhamPlusEquiv_theta`: compatibility with `fontaineThetaBDeRhamPlus R p`.
* `TauCeti.bDeRhamPlusEquiv_mapₐ`: compatibility with commuting endomorphisms (Galois action).

## Provenance

Adapted to Mathlib's native `BDeRhamPlus` from `New.Period.BdRPlus`
(`src/Lib/PadicHodge/PeriodRings/CrystallineRings.lean`) in `grh-lean`
(https://github.com/lsernau/grh-lean at commit `72fead102f663d5c7a407964a13dc0cf9d977207`,
Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

open Ideal WittVector

namespace TauCeti

/-- If `f : S →+* S'` is surjective modulo `f ξ`, `I = (ξ)`, and divisibility by `ξ ^ n` descends
along `f` for every `n`, then the induced quotient map `S ⧸ I ^ n →+* S' ⧸ (f ξ) ^ n` is bijective
for every `n : ℕ`. -/
theorem quotientMap_pow_bijective {S S' : Type*} [CommRing S] [CommRing S'] (f : S →+* S')
    {I : Ideal S} {ξ : S} (hI : I = span {ξ}) (hsurj : ∀ y : S', ∃ x : S, f ξ ∣ y - f x)
    (hdvd : ∀ (n : ℕ) (x : S), f ξ ^ n ∣ f x → ξ ^ n ∣ x) (n : ℕ) :
    Function.Bijective (Ideal.quotientMap (I := I ^ n) (span {f ξ} ^ n) f (by
      rw [hI, span_singleton_pow, span_singleton_pow, span_singleton_le_iff_mem, mem_comap,
        mem_span_singleton, map_pow])) := by
  subst hI
  refine ⟨(injective_iff_map_eq_zero _).mpr fun q hq ↦ ?_, fun q ↦ ?_⟩
  · obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective q
    rw [Ideal.quotientMap_mk, Ideal.Quotient.eq_zero_iff_mem, span_singleton_pow,
      mem_span_singleton] at hq
    rw [Ideal.Quotient.eq_zero_iff_mem, span_singleton_pow, mem_span_singleton]
    exact hdvd n x hq
  · obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective q
    suffices ∀ m : ℕ, ∃ x : S, f ξ ^ m ∣ y - f x by
      obtain ⟨x, hx⟩ := this n
      refine ⟨Ideal.Quotient.mk _ x, ?_⟩
      rw [Ideal.quotientMap_mk, eq_comm, Ideal.Quotient.eq, span_singleton_pow, mem_span_singleton]
      exact hx
    intro m
    induction m with
    | zero => exact ⟨0, by simp⟩
    | succ m ih =>
      obtain ⟨x, z, hz⟩ := ih
      obtain ⟨a, w, hw⟩ := hsurj z
      refine ⟨x + ξ ^ m * a, w, ?_⟩
      have h1 : y - f (x + ξ ^ m * a) = (y - f x) - f ξ ^ m * f a := by
        rw [map_add, map_mul, map_pow]; ring
      rw [h1, hz, ← mul_sub, hw, pow_succ, mul_assoc]

section BDeRhamPlusEquiv

variable {R B : Type*} [CommRing R] [CommRing B] {p : ℕ} [Fact p.Prime] [Fact ¬IsUnit (p : R)]
  [IsAdicComplete (span {(p : R)}) R]
  (f : Localization.Away (p : WittVector p (PreTilt R p)) →+* B)
  {ξ : Localization.Away (p : WittVector p (PreTilt R p))}
  (hI : RingHom.ker (fontaineThetaInvertP R p) = span {ξ})
  (hsurj : ∀ y : B, ∃ x, f ξ ∣ y - f x)
  (hdvd : ∀ (n : ℕ) (x : Localization.Away (p : WittVector p (PreTilt R p))),
    f ξ ^ n ∣ f x → ξ ^ n ∣ x)

/-- Canonical ring isomorphism identifying Mathlib's `BDeRhamPlus R p` with the `(f ξ)`-adic
completion of a ring `B` (such as `B⁺ = A_max[1/p]`) under `f : W(R♭)[1/p] →+* B`. -/
noncomputable def bDeRhamPlusEquiv : BDeRhamPlus R p ≃+* AdicCompletion (span {f ξ}) B :=
  let fₐ : Localization.Away (p : WittVector p (PreTilt R p)) →ₐ[ℤ] B :=
    { toRingHom := f, commutes' := fun _ ↦ by simp }
  have hf : RingHom.ker (fontaineThetaInvertP R p) ≤ (span {f ξ}).comap fₐ := by
    rw [hI, span_singleton_le_iff_mem, mem_comap]; exact subset_span rfl
  RingEquiv.ofBijective (AdicCompletion.mapₐ fₐ hf).toRingHom <|
    AdicCompletion.mapₐ_bijective fₐ hf fun n ↦ quotientMap_pow_bijective f hI hsurj hdvd n

/-- `bDeRhamPlusEquiv` intertwines the canonical maps `AdicCompletion.of` along `f`. -/
@[simp]
theorem bDeRhamPlusEquiv_of (x : Localization.Away (p : WittVector p (PreTilt R p))) :
    bDeRhamPlusEquiv f hI hsurj hdvd
        (AdicCompletion.of (RingHom.ker (fontaineThetaInvertP R p)) _ x) =
      AdicCompletion.of (span {f ξ}) B (f x) :=
  AdicCompletion.mapₐ_of
    ({ toRingHom := f, commutes' := fun _ ↦ by simp } :
      Localization.Away (p : WittVector p (PreTilt R p)) →ₐ[ℤ] B) _ x

/-- Compatibility of `bDeRhamPlusEquiv` with Fontaine's map `θ`. -/
theorem bDeRhamPlusEquiv_theta (θB : B →+* Localization.Away (p : R))
    (hθ : θB.comp f = fontaineThetaInvertP R p) (z : BDeRhamPlus R p) :
    Ideal.Quotient.lift (span {f ξ}) θB (fun b hb ↦ by
      obtain ⟨r, rfl⟩ := mem_span_singleton.mp hb
      have hξ0 : θB (f ξ) = 0 := by
        rw [← RingHom.comp_apply, hθ, ← RingHom.mem_ker, hI]; exact subset_span rfl
      rw [map_mul, hξ0, zero_mul])
        (AdicCompletion.evalOneₐ (span {f ξ}) (bDeRhamPlusEquiv f hI hsurj hdvd z)) =
      fontaineThetaBDeRhamPlus R p z := by
  let z' : AdicCompletion (RingHom.ker (fontaineThetaInvertP R p))
      (Localization.Away (p : WittVector p (PreTilt R p))) := z
  obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective
    (AdicCompletion.evalₐ (RingHom.ker (fontaineThetaInvertP R p)) 1 z')
  let ox : AdicCompletion (RingHom.ker (fontaineThetaInvertP R p))
      (Localization.Away (p : WittVector p (PreTilt R p))) :=
    AdicCompletion.of (RingHom.ker (fontaineThetaInvertP R p)) _ x
  have hw1 : AdicCompletion.evalₐ (RingHom.ker (fontaineThetaInvertP R p)) 1 (z' - ox) = 0 := by
    rw [map_sub, ← hx, AdicCompletion.evalₐ_of, sub_self]
  have hw0 : fontaineThetaBDeRhamPlus R p (z' - ox) = 0 :=
    RingHom.mem_ker.mp <| (ker_fontaineThetaBDeRhamPlus (R := R) (p := p)).symm ▸
      RingHom.mem_ker.mpr (by
        have h :
            AdicCompletion.evalOneₐ (RingHom.ker (fontaineThetaInvertP R p)) (z' - ox) = 0 := by
          rw [AdicCompletion.evalOneₐ, AlgHom.comp_apply, hw1, map_zero]
        exact h)
  have hθz : fontaineThetaBDeRhamPlus R p z = fontaineThetaInvertP R p x :=
    (sub_eq_zero.mp (((fontaineThetaBDeRhamPlus R p).map_sub z ox).symm.trans hw0)).trans
      (fontaineThetaBDeRhamPlus_of (R := R) (p := p) x)
  let fₐ : Localization.Away (p : WittVector p (PreTilt R p)) →ₐ[ℤ] B :=
    { toRingHom := f, commutes' := fun _ ↦ by simp }
  have hf : RingHom.ker (fontaineThetaInvertP R p) ≤ (span {f ξ}).comap fₐ := by
    rw [hI, span_singleton_le_iff_mem, mem_comap]; exact subset_span rfl
  have hmap : AdicCompletion.evalₐ (span {f ξ}) 1 (bDeRhamPlusEquiv f hI hsurj hdvd z) =
      Ideal.Quotient.mk (span {f ξ} ^ 1) (f x) :=
    (AdicCompletion.evalₐ_mapₐ fₐ hf 1 z').trans (by rw [← hx, Ideal.quotientMap_mk])
  have heval : AdicCompletion.evalOneₐ (span {f ξ}) (bDeRhamPlusEquiv f hI hsurj hdvd z) =
      Ideal.Quotient.mk (span {f ξ}) (f x) := by
    simp [AdicCompletion.evalOneₐ, hmap]
  rw [heval, Ideal.Quotient.lift_mk, hθz, ← RingHom.comp_apply, hθ]

/-- Compatibility of `bDeRhamPlusEquiv` with commuting endomorphisms (such as the Galois action on
`W(R♭)[1/p]` and `B⁺`). -/
theorem bDeRhamPlusEquiv_mapₐ
    (σ₀ : Localization.Away (p : WittVector p (PreTilt R p)) →ₐ[ℤ]
      Localization.Away (p : WittVector p (PreTilt R p)))
    (σB : B →ₐ[ℤ] B) (hcomm : ∀ x, σB (f x) = f (σ₀ x))
    (hσ₀ : RingHom.ker (fontaineThetaInvertP R p) ≤
      (RingHom.ker (fontaineThetaInvertP R p)).comap σ₀)
    (hσB : span {f ξ} ≤ (span {f ξ}).comap σB) (z : BDeRhamPlus R p) :
    bDeRhamPlusEquiv f hI hsurj hdvd (AdicCompletion.mapₐ σ₀ hσ₀ z) =
      AdicCompletion.mapₐ σB hσB (bDeRhamPlusEquiv f hI hsurj hdvd z) := by
  let fₐ : Localization.Away (p : WittVector p (PreTilt R p)) →ₐ[ℤ] B :=
    { toRingHom := f, commutes' := fun _ ↦ by simp }
  have hf : RingHom.ker (fontaineThetaInvertP R p) ≤ (span {f ξ}).comap fₐ := by
    rw [hI, span_singleton_le_iff_mem, mem_comap]; exact subset_span rfl
  have hL := AdicCompletion.mapₐ_mapₐ fₐ hf σ₀ hσ₀ z
  have hR := AdicCompletion.mapₐ_mapₐ σB hσB fₐ hf z
  exact hL.trans ((AdicCompletion.mapₐ_congr (fun x ↦ (hcomm x).symm) z).trans hR.symm)

end BDeRhamPlusEquiv

end TauCeti
