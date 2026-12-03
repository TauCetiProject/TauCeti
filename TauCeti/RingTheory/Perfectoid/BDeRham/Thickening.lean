/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Etale.Basic
public import Mathlib.RingTheory.Perfectoid.BDeRham
public import TauCeti.RingTheory.Perfectoid.PreTilt.Map

import TauCeti.RingTheory.Perfectoid.BDeRham.Valuation

/-!
# Infinitesimal Fontaine thickenings

For a `p`-adically complete commutative ring `R` in which `p` is not a unit, we define the `n`-th
infinitesimal Fontaine thickening `TauCeti.fontaineThickening R p n := W(R♭)[1/p] ⧸ (ker θ[1/p])^n`
(`B_dR^+(R) / Fil^n`, and the square-zero Hodge–Tate thickening for `n = 2`), its projection to
`R[1/p]`, its functoriality in `f : R →+* S`, and unique lifting of maps from formally étale
algebras.

## Main definitions and results

* `TauCeti.invertPMap`, `TauCeti.fontaineThickening`, `TauCeti.fontaineThickeningProj`,
  `TauCeti.fontaineThickeningMap`: localization of ring maps away from `p`, the `n`-th thickening,
  its projection for `n ≠ 0`, and its functoriality.
* `TauCeti.fontaineThickeningProj_mk`, `TauCeti.fontaineThickeningProj_surjective`,
  `TauCeti.ker_fontaineThickeningProj_pow`, `TauCeti.mul_eq_zero_of_mem_ker_fontaineThickeningProj`:
  evaluation, surjectivity, kernel nilpotency, and square-zero multiplication (`n = 2`).
* `TauCeti.fontaineThetaInvertP_natural`, `TauCeti.fontaineThickeningMap_mk`,
  `TauCeti.fontaineThickeningMap_id`, `TauCeti.fontaineThickeningMap_comp`,
  `TauCeti.fontaineThickeningProj_comp_fontaineThickeningMap`: naturality and functoriality.
* `TauCeti.existsUnique_lift_fontaineThickening`, `TauCeti.fontaineThickeningMap_comp_lift_eq`:
  unique lifting from formally étale `A`-algebras and compatibility with `fontaineThickeningMap`.

## Provenance

Adapted and generalized from `New.Variety.PadicTest.Thickening`, `thickeningProj`,
`thickeningProj_surjective`, `ker_thickeningProj_sq`, `mul_eq_zero_of_mem_ker_thickeningProj`,
`existsUnique_lift_thickening`, `mapGeneric`, `mapThickening`, `thickeningProj_mapThickening`, and
`mapThickening_uniqueLift` in `grh-lean` (https://github.com/lsernau/grh-lean, commit
`cf8d57980d503952316f62ee86a46790e7d60e8c`, `src/Lib/PadicComparison/HodgeTate/GenericFibre.lean`;
Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

open Ideal WittVector

namespace TauCeti

/-- The ring homomorphism `R[1/p] →+* S[1/p]` induced by `f : R →+* S`. -/
noncomputable def invertPMap {R S : Type*} [CommRing R] [CommRing S] (p : ℕ) (f : R →+* S) :
    Localization.Away (p : R) →+* Localization.Away (p : S) :=
  IsLocalization.map (M := Submonoid.powers (p : R)) (T := Submonoid.powers (p : S))
    (Localization.Away (p : S)) f (Submonoid.powers_le.mpr (by simp))

section Basic

variable (R : Type*) [CommRing R] (p : ℕ) [Fact p.Prime]
  [Fact ¬IsUnit (p : R)] [IsAdicComplete (span {(p : R)}) R]

/-- The `n`-th infinitesimal Fontaine thickening `W(R♭)[1/p] ⧸ (ker θ[1/p]) ^ n`. -/
abbrev fontaineThickening (n : ℕ) : Type _ :=
  Localization.Away (p : WittVector p (PreTilt R p)) ⧸ RingHom.ker (fontaineThetaInvertP R p) ^ n

/-- For `n ≠ 0`, the projection `W(R♭)[1/p] ⧸ (ker θ[1/p]) ^ n →+* R[1/p]`. -/
noncomputable def fontaineThickeningProj (n : ℕ) (hn : n ≠ 0) :
    fontaineThickening R p n →+* Localization.Away (p : R) :=
  Ideal.Quotient.lift (RingHom.ker (fontaineThetaInvertP R p) ^ n) (fontaineThetaInvertP R p)
    (Ideal.pow_le_self hn)

@[simp]
theorem fontaineThickeningProj_mk (n : ℕ) (hn : n ≠ 0)
    (x : Localization.Away (p : WittVector p (PreTilt R p))) :
    fontaineThickeningProj R p n hn (Ideal.Quotient.mk _ x) = fontaineThetaInvertP R p x :=
  Ideal.Quotient.lift_mk _ _ _

/-- If `θ : W(R♭) →+* R` is surjective, then `fontaineThickeningProj R p n hn` is surjective. -/
theorem fontaineThickeningProj_surjective (n : ℕ) (hn : n ≠ 0)
    (h : Function.Surjective (fontaineTheta R p)) :
    Function.Surjective (fontaineThickeningProj R p n hn) := fun y ↦
  let ⟨x, hx⟩ := surjective_fontaineThetaInvertP R p h y; ⟨Ideal.Quotient.mk _ x, hx⟩

/-- The `n`-th power of the kernel of `fontaineThickeningProj R p n hn` is zero. -/
theorem ker_fontaineThickeningProj_pow (n : ℕ) (hn : n ≠ 0) :
    RingHom.ker (fontaineThickeningProj R p n hn) ^ n = ⊥ := by
  rw [fontaineThickeningProj, Ideal.ker_quotient_lift, ← Ideal.map_pow, Ideal.map_quotient_self]

/-- In the square-zero thickening (`n = 2`), the product of any two kernel elements is zero. -/
theorem mul_eq_zero_of_mem_ker_fontaineThickeningProj {a b : fontaineThickening R p 2}
    (ha : a ∈ RingHom.ker (fontaineThickeningProj R p 2 two_ne_zero))
    (hb : b ∈ RingHom.ker (fontaineThickeningProj R p 2 two_ne_zero)) : a * b = 0 := by
  let I := RingHom.ker (fontaineThickeningProj R p 2 two_ne_zero)
  have hsq : I * I = ⊥ := (pow_two I).symm.trans (ker_fontaineThickeningProj_pow R p 2 two_ne_zero)
  exact Ideal.mem_bot.mp (hsq ▸ Ideal.mul_mem_mul ha hb)

end Basic

section Functoriality

variable {R S : Type*} [CommRing R] [CommRing S] (p : ℕ) [Fact p.Prime]
  [Fact ¬IsUnit (p : R)] [IsAdicComplete (span {(p : R)}) R]
  [Fact ¬IsUnit (p : S)] [IsAdicComplete (span {(p : S)}) S]

/-- `fontaineThetaInvertP` is natural with respect to ring homomorphisms `f : R →+* S`. -/
theorem fontaineThetaInvertP_natural (f : R →+* S) :
    (fontaineThetaInvertP S p).comp (invertPMap p (WittVector.map (PreTilt.map p f))) =
      (invertPMap p f).comp (fontaineThetaInvertP R p) := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (p : WittVector p (PreTilt R p)))
  ext w; simp [invertPMap, fontaineThetaInvertP, Localization.awayLift, WittVector.theta_natural]

/-- The ring homomorphism `fontaineThickening R p n →+* fontaineThickening S p n` induced by `f`. -/
noncomputable def fontaineThickeningMap (n : ℕ) (f : R →+* S) :
    fontaineThickening R p n →+* fontaineThickening S p n :=
  Ideal.quotientMap (RingHom.ker (fontaineThetaInvertP S p) ^ n)
    (invertPMap p (WittVector.map (PreTilt.map p f)))
    (by
      rw [← Ideal.map_le_iff_le_comap, Ideal.map_pow]
      refine Ideal.pow_right_mono (Ideal.map_le_iff_le_comap.mpr fun x hx ↦ ?_) n
      have h := RingHom.congr_fun (fontaineThetaInvertP_natural p f) x
      simp only [RingHom.comp_apply] at h
      rw [Ideal.mem_comap, RingHom.mem_ker, h, RingHom.mem_ker.mp hx, map_zero])

@[simp]
theorem fontaineThickeningMap_mk (n : ℕ) (f : R →+* S)
    (x : Localization.Away (p : WittVector p (PreTilt R p))) :
    fontaineThickeningMap p n f (Ideal.Quotient.mk _ x) =
      Ideal.Quotient.mk _ (invertPMap p (WittVector.map (PreTilt.map p f)) x) := by
  simp [fontaineThickeningMap]

@[simp]
theorem fontaineThickeningMap_id (n : ℕ) :
    fontaineThickeningMap p n (RingHom.id R) = RingHom.id (fontaineThickening R p n) := by
  apply Ideal.Quotient.ringHom_ext
  apply IsLocalization.ringHom_ext (Submonoid.powers (p : WittVector p (PreTilt R p)))
  ext w; simp [fontaineThickeningMap, invertPMap, PreTilt.map_id, IsLocalization.map_eq]

theorem fontaineThickeningMap_comp {T : Type*} [CommRing T] [Fact ¬IsUnit (p : T)]
    [IsAdicComplete (span {(p : T)}) T] (n : ℕ) (g : S →+* T) (f : R →+* S) :
    fontaineThickeningMap p n (g.comp f) =
      (fontaineThickeningMap p n g).comp (fontaineThickeningMap p n f) := by
  apply Ideal.Quotient.ringHom_ext
  apply IsLocalization.ringHom_ext (Submonoid.powers (p : WittVector p (PreTilt R p)))
  ext w; simp [fontaineThickeningMap, invertPMap, PreTilt.map_comp, IsLocalization.map_eq,
    WittVector.map_comp]

/-- `fontaineThickeningProj` is natural with respect to `fontaineThickeningMap`. -/
theorem fontaineThickeningProj_comp_fontaineThickeningMap (n : ℕ) (hn : n ≠ 0) (f : R →+* S) :
    (fontaineThickeningProj S p n hn).comp (fontaineThickeningMap p n f) =
      (invertPMap p f).comp (fontaineThickeningProj R p n hn) :=
  Ideal.Quotient.ringHom_ext (fontaineThetaInvertP_natural p f)

end Functoriality

section Lifting

variable {A K R : Type*} [CommRing A] [CommRing K] [Algebra A K] [CommRing R] (p n : ℕ)
  [Fact p.Prime] [Fact ¬IsUnit (p : R)] [IsAdicComplete (span {(p : R)}) R]

/-- Every `A`-algebra map from a formally étale `A`-algebra `K` into `R[1/p]` lifts uniquely along
`fontaineThickeningProj R p n hn`. -/
theorem existsUnique_lift_fontaineThickening [Algebra.FormallyEtale A K]
    [Algebra A (fontaineThickening R p n)] [Algebra A (Localization.Away (p : R))]
    (hn : n ≠ 0) (hsurj : Function.Surjective (fontaineTheta R p))
    (hcomp : ∀ a : A, fontaineThickeningProj R p n hn (algebraMap A _ a) = algebraMap A _ a)
    (s : K →ₐ[A] Localization.Away (p : R)) :
    ∃! ρ : K →ₐ[A] fontaineThickening R p n,
      ∀ z : K, fontaineThickeningProj R p n hn (ρ z) = s z := by
  let π : fontaineThickening R p n →ₐ[A] Localization.Away (p : R) :=
    { fontaineThickeningProj R p n hn with commutes' := hcomp }
  have hπ_surj : Function.Surjective π := fontaineThickeningProj_surjective R p n hn hsurj
  have hπ_nil :
      IsNilpotent (RingHom.ker (π : fontaineThickening R p n →+* Localization.Away (p : R))) :=
    ⟨n, ker_fontaineThickeningProj_pow R p n hn⟩
  let ρ := Algebra.FormallySmooth.liftOfSurjective s π hπ_surj hπ_nil
  refine ⟨ρ, fun z ↦ Algebra.FormallySmooth.liftOfSurjective_apply s π hπ_surj hπ_nil z,
    fun ρ' hρ' ↦ Algebra.FormallyUnramified.ext' (fontaineThickeningProj R p n hn)
      ⟨n, ker_fontaineThickeningProj_pow R p n hn⟩ ρ' ρ fun z ↦
        (hρ' z).trans (Algebra.FormallySmooth.liftOfSurjective_apply s π hπ_surj hπ_nil z).symm⟩

/-- Formally étale lifts into infinitesimal Fontaine thickenings commute with
`fontaineThickeningMap f`. -/
theorem fontaineThickeningMap_comp_lift_eq {S : Type*} [CommRing S] [Fact ¬IsUnit (p : S)]
    [IsAdicComplete (span {(p : S)}) S] [Algebra.FormallyUnramified A K]
    [Algebra A (fontaineThickening R p n)] [Algebra A (fontaineThickening S p n)]
    (hn : n ≠ 0) (f : R →+* S)
    (hfA : ∀ a : A, fontaineThickeningMap p n f (algebraMap A _ a) = algebraMap A _ a)
    (ρR : K →ₐ[A] fontaineThickening R p n) (ρS : K →ₐ[A] fontaineThickening S p n)
    (hproj : ∀ z : K, invertPMap p f (fontaineThickeningProj R p n hn (ρR z)) =
      fontaineThickeningProj S p n hn (ρS z)) (z : K) :
    fontaineThickeningMap p n f (ρR z) = ρS z := by
  let φ : fontaineThickening R p n →ₐ[A] fontaineThickening S p n :=
    { fontaineThickeningMap p n f with commutes' := hfA }
  exact AlgHom.congr_fun (Algebra.FormallyUnramified.ext' (fontaineThickeningProj S p n hn)
    ⟨n, ker_fontaineThickeningProj_pow S p n hn⟩ (φ.comp ρR) ρS fun w ↦
      (RingHom.congr_fun (fontaineThickeningProj_comp_fontaineThickeningMap p n hn f)
        (ρR w)).trans (hproj w)) z

end Lifting

end TauCeti
