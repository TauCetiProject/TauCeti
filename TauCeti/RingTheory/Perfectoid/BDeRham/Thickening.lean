/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Etale.Basic
public import Mathlib.RingTheory.Perfectoid.BDeRham
public import TauCeti.RingTheory.AdicCompletion.AlgHom
public import TauCeti.RingTheory.Localization.Away.Basic
public import TauCeti.RingTheory.Perfectoid.BDeRham.Valuation
public import TauCeti.RingTheory.Perfectoid.PreTilt.Map

import TauCeti.RingTheory.Etale.Lifting

/-!
# Infinitesimal Fontaine thickenings

For a `p`-adically complete commutative ring `R` in which `p` is not a unit, we define the `n`-th
infinitesimal Fontaine thickening `TauCeti.fontaineThickening R p n := W(R♭)[1/p] ⧸ (ker θ[1/p])^n`
(giving a square-zero thickening for `n = 2`), its projection to `R[1/p]`, its functoriality in
`f : R →+* S`, and unique lifting of maps from formally étale algebras.

## Main definitions and results

* `TauCeti.fontaineThickening`, `TauCeti.fontaineThickeningProj`, `TauCeti.fontaineThickeningMap`:
  the `n`-th thickening, its projection for `n ≠ 0`, and its functoriality.
* `TauCeti.fontaineThickening_ringHom_ext`: extensionality for ring homomorphisms out of
  `fontaineThickening R p n` on Witt vector generators.
* `TauCeti.fontaineThetaInvertP_algebraMap`, `TauCeti.fontaineThickeningProj_mk`,
  `TauCeti.fontaineThickeningProj_surjective`, `TauCeti.ker_fontaineThickeningProj_pow_eq_bot`,
  `TauCeti.mul_eq_zero_of_mem_ker_fontaineThickeningProj`: evaluation, surjectivity, kernel
  nilpotency, and square-zero multiplication (`n = 2`).
* `TauCeti.fontaineThetaInvertP_natural_comp`, `TauCeti.fontaineInvertPMap`,
  `TauCeti.fontaineThickeningMap_mk`, `TauCeti.fontaineThickeningMap_id`,
  `TauCeti.fontaineThickeningMap_comp`, `TauCeti.fontaineThickeningProj_comp_fontaineThickeningMap`,
  `TauCeti.fontaineThickeningProj_evalₐ`, `TauCeti.bDeRhamPlusMap`, `TauCeti.evalₐ_bDeRhamPlusMap`,
  `TauCeti.bDeRhamPlusMap_toBDeRhamPlus`, `TauCeti.bDeRhamPlusMap_id`,
  `TauCeti.bDeRhamPlusMap_comp`, `TauCeti.fontaineThetaBDeRhamPlus_bDeRhamPlusMap`: naturality and
  functoriality on Fontaine thickenings and `BDeRhamPlus`.
* `TauCeti.existsUnique_lift_fontaineThickening`,
  `TauCeti.fontaineThickeningMap_apply_eq_of_formallyUnramified`: unique lifting from formally
  étale `A`-algebras and compatibility of maps from formally unramified `A`-algebras with
  `fontaineThickeningMap`.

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

section Basic

variable (R : Type*) [CommRing R] (p : ℕ) [Fact p.Prime]
  [Fact ¬IsUnit (p : R)] [IsAdicComplete (span {(p : R)}) R]

@[simp]
theorem fontaineThetaInvertP_algebraMap (w : WittVector p (PreTilt R p)) :
    fontaineThetaInvertP R p (algebraMap _ _ w) = algebraMap R _ (fontaineTheta R p w) := by
  simp [fontaineThetaInvertP, Localization.awayLift]

/-- The `n`-th infinitesimal Fontaine thickening `W(R♭)[1/p] ⧸ (ker θ[1/p]) ^ n`. -/
abbrev fontaineThickening (n : ℕ) : Type _ :=
  Localization.Away (p : WittVector p (PreTilt R p)) ⧸ RingHom.ker (fontaineThetaInvertP R p) ^ n

/-- Two ring homomorphisms out of `fontaineThickening R p n` are equal if they agree on the images
of Witt vectors `Ideal.Quotient.mk _ (algebraMap _ _ w)`. -/
@[ext high]
theorem fontaineThickening_ringHom_ext {R : Type*} [CommRing R] {p : ℕ} [Fact p.Prime]
    [Fact ¬IsUnit (p : R)] [IsAdicComplete (span {(p : R)}) R] {T : Type*} [Semiring T] {n : ℕ}
    {φ ψ : fontaineThickening R p n →+* T}
    (h : ∀ w : WittVector p (PreTilt R p),
      φ (Ideal.Quotient.mk _ (algebraMap _ _ w)) =
        ψ (Ideal.Quotient.mk _ (algebraMap _ _ w))) :
    φ = ψ := by
  apply Ideal.Quotient.ringHom_ext
  apply IsLocalization.ringHom_ext (Submonoid.powers (p : WittVector p (PreTilt R p)))
  ext w; exact h w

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

/-- If `θ[1/p] : W(R♭)[1/p] →+* R[1/p]` is surjective, then `fontaineThickeningProj R p n hn` is
surjective. -/
theorem fontaineThickeningProj_surjective (n : ℕ) (hn : n ≠ 0)
    (h : Function.Surjective (fontaineThetaInvertP R p)) :
    Function.Surjective (fontaineThickeningProj R p n hn) := fun y ↦
  let ⟨x, hx⟩ := h y; ⟨Ideal.Quotient.mk _ x, hx⟩

/-- The `n`-th power of the kernel of `fontaineThickeningProj R p n hn` is zero. -/
theorem ker_fontaineThickeningProj_pow_eq_bot (n : ℕ) (hn : n ≠ 0) :
    RingHom.ker (fontaineThickeningProj R p n hn) ^ n = ⊥ := by
  rw [fontaineThickeningProj, Ideal.ker_quotient_lift, ← Ideal.map_pow, Ideal.map_quotient_self]

/-- In the square-zero thickening (`n = 2`), the product of any two kernel elements is zero. -/
theorem mul_eq_zero_of_mem_ker_fontaineThickeningProj {a b : fontaineThickening R p 2}
    (ha : a ∈ RingHom.ker (fontaineThickeningProj R p 2 two_ne_zero))
    (hb : b ∈ RingHom.ker (fontaineThickeningProj R p 2 two_ne_zero)) : a * b = 0 := by
  let I := RingHom.ker (fontaineThickeningProj R p 2 two_ne_zero)
  have hsq : I * I = ⊥ :=
    (pow_two I).symm.trans (ker_fontaineThickeningProj_pow_eq_bot R p 2 two_ne_zero)
  exact Ideal.mem_bot.mp (hsq ▸ Ideal.mul_mem_mul ha hb)

end Basic

/-- The `ℤ`-algebra map `W(R♭)[1/p] →ₐ[ℤ] W(S♭)[1/p]` induced by `f : R →+* S`. -/
noncomputable def fontaineInvertPMap {R S : Type*} [CommRing R] [CommRing S] (p : ℕ) [Fact p.Prime]
    [Fact ¬IsUnit (p : R)] [Fact ¬IsUnit (p : S)] (f : R →+* S) :
    Localization.Away (p : WittVector p (PreTilt R p)) →ₐ[ℤ]
      Localization.Away (p : WittVector p (PreTilt S p)) :=
  { Localization.awayNatCastMap p (WittVector.map (PreTilt.map p f)) with
    commutes' := fun z ↦ by simp }

@[simp]
theorem fontaineInvertPMap_apply {R S : Type*} [CommRing R] [CommRing S] (p : ℕ) [Fact p.Prime]
    [Fact ¬IsUnit (p : R)] [Fact ¬IsUnit (p : S)] (f : R →+* S)
    (x : Localization.Away (p : WittVector p (PreTilt R p))) :
    fontaineInvertPMap p f x =
      Localization.awayNatCastMap p (WittVector.map (PreTilt.map p f)) x := by
  unfold fontaineInvertPMap; rfl

@[simp]
theorem fontaineInvertPMap_id {R : Type*} [CommRing R] (p : ℕ) [Fact p.Prime]
    [Fact ¬IsUnit (p : R)] :
    fontaineInvertPMap p (RingHom.id R) =
      AlgHom.id ℤ (Localization.Away (p : WittVector p (PreTilt R p))) := by
  ext x; simp

/-- `fontaineInvertPMap` respects composition of ring homomorphisms. -/
theorem fontaineInvertPMap_comp {R S T : Type*} [CommRing R] [CommRing S] [CommRing T] (p : ℕ)
    [Fact p.Prime] [Fact ¬IsUnit (p : R)] [Fact ¬IsUnit (p : S)] [Fact ¬IsUnit (p : T)]
    (g : S →+* T) (f : R →+* S) :
    fontaineInvertPMap p (g.comp f) =
      (fontaineInvertPMap p g).comp (fontaineInvertPMap p f) := by
  ext x; simp [PreTilt.map_comp, WittVector.map_comp, Localization.awayNatCastMap_comp]

section Functoriality

variable {R S : Type*} [CommRing R] [CommRing S] (p : ℕ) [Fact p.Prime]
  [Fact ¬IsUnit (p : R)] [IsAdicComplete (span {(p : R)}) R]
  [Fact ¬IsUnit (p : S)] [IsAdicComplete (span {(p : S)}) S]

/-- `fontaineThetaInvertP` is natural with respect to ring homomorphisms `f : R →+* S`. -/
theorem fontaineThetaInvertP_natural_comp (f : R →+* S) :
    (fontaineThetaInvertP S p).comp
        (Localization.awayNatCastMap p (WittVector.map (PreTilt.map p f))) =
      (Localization.awayNatCastMap p f).comp (fontaineThetaInvertP R p) := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (p : WittVector p (PreTilt R p)))
  ext w; simp [WittVector.theta_natural]

/-- The kernel of `fontaineThetaInvertP R p` maps into the kernel of `fontaineThetaInvertP S p`
under `fontaineInvertPMap p f`. -/
theorem ker_fontaineThetaInvertP_le_comap (f : R →+* S) :
    RingHom.ker (fontaineThetaInvertP R p) ≤
      (RingHom.ker (fontaineThetaInvertP S p)).comap (fontaineInvertPMap p f) := fun x hx ↦ by
  have h := RingHom.congr_fun (fontaineThetaInvertP_natural_comp p f) x
  simp only [RingHom.comp_apply] at h
  rw [Ideal.mem_comap, RingHom.mem_ker, fontaineInvertPMap_apply, h, RingHom.mem_ker.mp hx,
    map_zero]

/-- The ring homomorphism `fontaineThickening R p n →+* fontaineThickening S p n` induced by `f`. -/
noncomputable def fontaineThickeningMap (n : ℕ) (f : R →+* S) :
    fontaineThickening R p n →+* fontaineThickening S p n :=
  Ideal.quotientMap (RingHom.ker (fontaineThetaInvertP S p) ^ n)
    (fontaineInvertPMap p f).toRingHom
    ((Ideal.pow_right_mono (ker_fontaineThetaInvertP_le_comap p f) n).trans
      (Ideal.le_comap_pow _ n))

@[simp]
theorem fontaineThickeningMap_mk (n : ℕ) (f : R →+* S)
    (x : Localization.Away (p : WittVector p (PreTilt R p))) :
    fontaineThickeningMap p n f (Ideal.Quotient.mk _ x) =
      Ideal.Quotient.mk _ (Localization.awayNatCastMap p (WittVector.map (PreTilt.map p f)) x) := by
  unfold fontaineThickeningMap
  rw [Ideal.quotientMap_mk]
  exact congrArg _ (fontaineInvertPMap_apply p f x)

@[simp]
theorem fontaineThickeningMap_id (n : ℕ) :
    fontaineThickeningMap p n (RingHom.id R) = RingHom.id (fontaineThickening R p n) := by
  ext w
  simp only [RingHom.id_apply, fontaineThickeningMap_mk, PreTilt.map_id, WittVector.map_id,
    Localization.awayNatCastMap_id]

/-- `fontaineThickeningMap` respects composition:
`fontaineThickeningMap p n (g.comp f) =`
`(fontaineThickeningMap p n g).comp (fontaineThickeningMap p n f)`. -/
theorem fontaineThickeningMap_comp {T : Type*} [CommRing T] [Fact ¬IsUnit (p : T)]
    [IsAdicComplete (span {(p : T)}) T] (n : ℕ) (g : S →+* T) (f : R →+* S) :
    fontaineThickeningMap p n (g.comp f) =
      (fontaineThickeningMap p n g).comp (fontaineThickeningMap p n f) := by
  ext w
  simp only [RingHom.comp_apply, fontaineThickeningMap_mk, PreTilt.map_comp, WittVector.map_comp,
    Localization.awayNatCastMap_comp]

/-- `fontaineThickeningProj` is natural with respect to `fontaineThickeningMap`. -/
theorem fontaineThickeningProj_comp_fontaineThickeningMap (n : ℕ) (hn : n ≠ 0) (f : R →+* S) :
    (fontaineThickeningProj S p n hn).comp (fontaineThickeningMap p n f) =
      (Localization.awayNatCastMap p f).comp (fontaineThickeningProj R p n hn) :=
  Ideal.Quotient.ringHom_ext (RingHom.ext fun x ↦ by
    simpa only [RingHom.comp_apply, fontaineThickeningMap_mk, fontaineThickeningProj_mk] using
      RingHom.congr_fun (fontaineThetaInvertP_natural_comp p f) x)

/-- The `0`-th Fontaine thickening is a subsingleton (quotient by the unit ideal). -/
instance subsingleton_fontaineThickening_zero : Subsingleton (fontaineThickening R p 0) := by
  simp [fontaineThickening]

/-- Projecting an element of `BDeRhamPlus R p` to the `n`-th Fontaine thickening (`n ≠ 0`) and then
to `R[1/p]` recovers `fontaineThetaBDeRhamPlus R p`. -/
@[simp]
theorem fontaineThickeningProj_evalₐ (n : ℕ) (hn : n ≠ 0) (x : BDeRhamPlus R p) :
    fontaineThickeningProj R p n hn
      (AdicCompletion.evalₐ (RingHom.ker (fontaineThetaInvertP R p)) n x) =
      fontaineThetaBDeRhamPlus R p x := by
  obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective
    (AdicCompletion.evalₐ (RingHom.ker (fontaineThetaInvertP R p)) n x)
  have h1 := AdicCompletion.evalₐ_eq_mk_of_le (Nat.one_le_iff_ne_zero.mpr hn) hy.symm
  -- `BDeRhamPlus R p` is definitionally `AdicCompletion (ker (fontaineThetaInvertP R p)) _`.
  let x' : AdicCompletion (RingHom.ker (fontaineThetaInvertP R p))
      (Localization.Away (p : WittVector p (PreTilt R p))) := x
  let oy : AdicCompletion (RingHom.ker (fontaineThetaInvertP R p))
      (Localization.Away (p : WittVector p (PreTilt R p))) :=
    AdicCompletion.of (RingHom.ker (fontaineThetaInvertP R p)) _ y
  let oyB : BDeRhamPlus R p := oy
  have hsub : AdicCompletion.evalₐ (RingHom.ker (fontaineThetaInvertP R p)) 1 (x' - oy) = 0 := by
    rw [map_sub, h1, AdicCompletion.evalₐ_of, sub_self]
  have hker : x - oyB ∈ RingHom.ker (fontaineThetaBDeRhamPlus R p) := by
    rw [ker_fontaineThetaBDeRhamPlus]
    exact (AdicCompletion.factorₐ_evalₐ_one _ (x' - oy)).symm.trans (by rw [hsub, map_zero])
  rw [RingHom.mem_ker, map_sub, fontaineThetaBDeRhamPlus_of, sub_eq_zero] at hker
  rw [← hy, fontaineThickeningProj_mk, hker]

/-- The functorial ring homomorphism `BDeRhamPlus R p →+* BDeRhamPlus S p` induced by
`f : R →+* S`. -/
noncomputable def bDeRhamPlusMap (f : R →+* S) : BDeRhamPlus R p →+* BDeRhamPlus S p :=
  (AdicCompletion.mapₐ (fontaineInvertPMap p f) (ker_fontaineThetaInvertP_le_comap p f)).toRingHom

@[simp]
theorem evalₐ_bDeRhamPlusMap (f : R →+* S) (n : ℕ) (x : BDeRhamPlus R p) :
    AdicCompletion.evalₐ (RingHom.ker (fontaineThetaInvertP S p)) n (bDeRhamPlusMap p f x) =
      fontaineThickeningMap p n f
        (AdicCompletion.evalₐ (RingHom.ker (fontaineThetaInvertP R p)) n x) := by
  obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective
    (AdicCompletion.evalₐ (RingHom.ker (fontaineThetaInvertP R p)) n x)
  exact (AdicCompletion.evalₐ_mapₐ _ _ n x).trans (by
    rw [← hy, Ideal.quotientMap_mk, fontaineThickeningMap_mk]
    exact congrArg _ (fontaineInvertPMap_apply p f y))

@[simp]
theorem bDeRhamPlusMap_toBDeRhamPlus (f : R →+* S) (w : WittVector p (PreTilt R p)) :
    bDeRhamPlusMap p f (toBDeRhamPlus R p w) =
      toBDeRhamPlus S p (WittVector.map (PreTilt.map p f) w) := by
  rw [toBDeRhamPlus_eq_of, toBDeRhamPlus_eq_of]
  exact (AdicCompletion.mapₐ_of _ _ _).trans (by simp)

@[simp]
theorem bDeRhamPlusMap_id :
    bDeRhamPlusMap p (RingHom.id R) = RingHom.id (BDeRhamPlus R p) :=
  RingHom.ext fun x ↦
    (AdicCompletion.mapₐ_congr (f₁ := fontaineInvertPMap p (RingHom.id R))
      (hf₁ := ker_fontaineThetaInvertP_le_comap p (RingHom.id R))
      (f₂ := AlgHom.id ℤ _) (hf₂ := le_rfl)
      (fun s ↦ AlgHom.congr_fun (fontaineInvertPMap_id p) s) x).trans
      (AlgHom.congr_fun (AdicCompletion.mapₐ_id (R := ℤ) le_rfl) x)

/-- `bDeRhamPlusMap` respects composition of ring homomorphisms. -/
theorem bDeRhamPlusMap_comp {T : Type*} [CommRing T] [Fact ¬IsUnit (p : T)]
    [IsAdicComplete (span {(p : T)}) T] (g : S →+* T) (f : R →+* S) :
    bDeRhamPlusMap p (g.comp f) = (bDeRhamPlusMap p g).comp (bDeRhamPlusMap p f) :=
  RingHom.ext fun x ↦
    (AdicCompletion.mapₐ_congr (f₁ := fontaineInvertPMap p (g.comp f))
      (hf₁ := ker_fontaineThetaInvertP_le_comap p (g.comp f))
      (f₂ := (fontaineInvertPMap p g).comp (fontaineInvertPMap p f))
      (hf₂ := (ker_fontaineThetaInvertP_le_comap p f).trans
        (Ideal.comap_mono (ker_fontaineThetaInvertP_le_comap p g)))
      (fun s ↦ AlgHom.congr_fun (fontaineInvertPMap_comp p g f) s) x).trans
      (AdicCompletion.mapₐ_mapₐ (fontaineInvertPMap p g) (ker_fontaineThetaInvertP_le_comap p g)
        (fontaineInvertPMap p f) (ker_fontaineThetaInvertP_le_comap p f) x).symm

/-- `fontaineThetaBDeRhamPlus` is natural with respect to `bDeRhamPlusMap`. -/
@[simp]
theorem fontaineThetaBDeRhamPlus_bDeRhamPlusMap (f : R →+* S) (x : BDeRhamPlus R p) :
    fontaineThetaBDeRhamPlus S p (bDeRhamPlusMap p f x) =
      Localization.awayNatCastMap p f (fontaineThetaBDeRhamPlus R p x) := by
  rw [← fontaineThickeningProj_evalₐ p 1 one_ne_zero, evalₐ_bDeRhamPlusMap, ← RingHom.comp_apply,
    fontaineThickeningProj_comp_fontaineThickeningMap, RingHom.comp_apply,
    fontaineThickeningProj_evalₐ]

end Functoriality

section Lifting

variable {A K R : Type*} [CommRing A] [CommRing K] [Algebra A K] [CommRing R] (p n : ℕ)
  [Fact p.Prime] [Fact ¬IsUnit (p : R)] [IsAdicComplete (span {(p : R)}) R]

/-- If `θ[1/p] : W(R♭)[1/p] →+* R[1/p]` is surjective and `fontaineThickeningProj R p n hn` is
compatible with the `A`-algebra structures, every `A`-algebra map from a formally étale `A`-algebra
`K` into `R[1/p]` lifts uniquely along `fontaineThickeningProj R p n hn`. -/
theorem existsUnique_lift_fontaineThickening [Algebra.FormallyEtale A K]
    [Algebra A (fontaineThickening R p n)] [Algebra A (Localization.Away (p : R))]
    (hn : n ≠ 0) (hsurj : Function.Surjective (fontaineThetaInvertP R p))
    (hcomp : ∀ a : A, fontaineThickeningProj R p n hn (algebraMap A _ a) = algebraMap A _ a)
    (s : K →ₐ[A] Localization.Away (p : R)) :
    ∃! ρ : K →ₐ[A] fontaineThickening R p n,
      ∀ z : K, fontaineThickeningProj R p n hn (ρ z) = s z := by
  let π : fontaineThickening R p n →ₐ[A] Localization.Away (p : R) :=
    { fontaineThickeningProj R p n hn with commutes' := hcomp }
  simpa only [AlgHom.ext_iff, AlgHom.comp_apply, π, AlgHom.coe_mk] using
    Algebra.FormallyEtale.existsUnique_lift_of_surjective π
      (fontaineThickeningProj_surjective R p n hn hsurj)
      ⟨n, ker_fontaineThickeningProj_pow_eq_bot R p n hn⟩ s

/-- Over a formally unramified `A`-algebra `K`, if `fontaineThickeningMap p n f` is compatible with
the `A`-algebra structures on the thickenings, then any two `A`-algebra maps into infinitesimal
Fontaine thickenings whose projections agree via `Localization.awayNatCastMap p f` are intertwined
by `fontaineThickeningMap p n f`. -/
theorem fontaineThickeningMap_apply_eq_of_formallyUnramified {S : Type*} [CommRing S]
    [Fact ¬IsUnit (p : S)] [IsAdicComplete (span {(p : S)}) S] [Algebra.FormallyUnramified A K]
    [Algebra A (fontaineThickening R p n)] [Algebra A (fontaineThickening S p n)]
    (hn : n ≠ 0) (f : R →+* S)
    (hfA : ∀ a : A, fontaineThickeningMap p n f (algebraMap A _ a) = algebraMap A _ a)
    (ρR : K →ₐ[A] fontaineThickening R p n) (ρS : K →ₐ[A] fontaineThickening S p n)
    (hproj : ∀ z : K, Localization.awayNatCastMap p f (fontaineThickeningProj R p n hn (ρR z)) =
      fontaineThickeningProj S p n hn (ρS z)) (z : K) :
    fontaineThickeningMap p n f (ρR z) = ρS z := by
  let φ : fontaineThickening R p n →ₐ[A] fontaineThickening S p n :=
    { fontaineThickeningMap p n f with commutes' := hfA }
  exact AlgHom.congr_fun (Algebra.FormallyUnramified.ext' (fontaineThickeningProj S p n hn)
    ⟨n, ker_fontaineThickeningProj_pow_eq_bot S p n hn⟩ (φ.comp ρR) ρS fun w ↦
      (RingHom.congr_fun (fontaineThickeningProj_comp_fontaineThickeningMap p n hn f)
        (ρR w)).trans (hproj w)) z

end Lifting

end TauCeti
