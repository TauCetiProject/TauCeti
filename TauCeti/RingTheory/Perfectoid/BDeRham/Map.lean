/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.AdicCompletion.AlgHom
public import TauCeti.RingTheory.Perfectoid.BDeRham.Thickening
public import TauCeti.RingTheory.Perfectoid.BDeRham.Valuation

/-!
# Functoriality of `BDeRhamPlus`

For `p`-adically complete commutative rings `R` and `S` in which `p` is not a unit, we define the
functorial ring homomorphism `TauCeti.bDeRhamPlusMap p f : BDeRhamPlus R p →+* BDeRhamPlus S p`
induced by `f : R →+* S` and establish its compatibility with the infinitesimal Fontaine
thickenings, `toBDeRhamPlus`, and `fontaineThetaBDeRhamPlus`.

## Main definitions and results

* `TauCeti.fontaineThickeningProj_evalₐ`: projecting from `BDeRhamPlus R p` to the `n`-th
  Fontaine thickening (`n ≠ 0`) and then to `R[1/p]` recovers `fontaineThetaBDeRhamPlus R p`.
* `TauCeti.evalₐ_eq_of_sub_mem_ker_fontaineThetaBDeRhamPlus_pow`: elements congruent modulo the
  `n`-th power of Fontaine's kernel agree in the `n`-th Fontaine thickening.
* `TauCeti.bDeRhamPlusMap`, `TauCeti.evalₐ_bDeRhamPlusMap`, `TauCeti.bDeRhamPlusMap_toBDeRhamPlus`,
  `TauCeti.bDeRhamPlusMap_id`, `TauCeti.bDeRhamPlusMap_comp`,
  `TauCeti.fontaineThetaBDeRhamPlus_bDeRhamPlusMap`: functoriality of `BDeRhamPlus` and naturality
  of `fontaineThetaBDeRhamPlus`.

## Provenance

Adapted from `New.Period.actBdRPlus` in `src/Lib/PadicHodge/PeriodRings/DeRhamPeriods.lean` of
`grh-lean` (https://github.com/lsernau/grh-lean, commit
`72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC),
generalized to Mathlib's native `BDeRhamPlus`.
-/

public section

open Ideal WittVector

namespace TauCeti

variable {R S : Type*} [CommRing R] [CommRing S] (p : ℕ) [Fact p.Prime]
  [Fact ¬IsUnit (p : R)] [IsAdicComplete (span {(p : R)}) R]
  [Fact ¬IsUnit (p : S)] [IsAdicComplete (span {(p : S)}) S]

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

/-- Elements of `BDeRhamPlus R p` congruent modulo the `n`-th power of Fontaine's kernel have the
same image in the `n`-th Fontaine thickening. -/
theorem evalₐ_eq_of_sub_mem_ker_fontaineThetaBDeRhamPlus_pow {n : ℕ} {x y : BDeRhamPlus R p}
    (h : x - y ∈ RingHom.ker (fontaineThetaBDeRhamPlus R p) ^ n) :
    AdicCompletion.evalₐ (RingHom.ker (fontaineThetaInvertP R p)) n x =
      AdicCompletion.evalₐ (RingHom.ker (fontaineThetaInvertP R p)) n y := by
  -- `BDeRhamPlus R p` is by definition the adic completion on which `evalₐ` is defined.
  let e : BDeRhamPlus R p →+* fontaineThickening R p n :=
    (AdicCompletion.evalₐ (RingHom.ker (fontaineThetaInvertP R p)) n).toRingHom
  suffices e (x - y) = 0 by rwa [map_sub, sub_eq_zero] at this
  rcases eq_or_ne n 0 with rfl | hn
  · obtain ⟨z, hz⟩ := Ideal.Quotient.mk_surjective (e (x - y))
    rw [← hz, Ideal.Quotient.eq_zero_iff_mem, pow_zero, Ideal.one_eq_top]
    exact Submodule.mem_top
  have hle : (RingHom.ker (fontaineThetaBDeRhamPlus R p)).map e ≤
      RingHom.ker (fontaineThickeningProj R p n hn) :=
    Ideal.map_le_iff_le_comap.mpr fun z hz ↦ by
      rw [RingHom.mem_ker] at hz
      rw [Ideal.mem_comap, RingHom.mem_ker, ← hz, ← fontaineThickeningProj_evalₐ p n hn]
      rfl
  have h' := Ideal.pow_right_mono hle n (Ideal.map_pow e _ n ▸ Ideal.mem_map_of_mem e h)
  rwa [ker_fontaineThickeningProj_pow_eq_bot, Ideal.mem_bot] at h'

/-- The functorial ring homomorphism `BDeRhamPlus R p →+* BDeRhamPlus S p` induced by
`f : R →+* S`. -/
noncomputable def bDeRhamPlusMap (f : R →+* S) : BDeRhamPlus R p →+* BDeRhamPlus S p :=
  (AdicCompletion.mapₐ
    ({ Localization.awayNatCastMap p (WittVector.map (PreTilt.map p f)) with
        commutes' := fun z ↦ by simp } :
      Localization.Away (p : WittVector p (PreTilt R p)) →ₐ[ℤ]
        Localization.Away (p : WittVector p (PreTilt S p)))
    (ker_fontaineThetaInvertP_le_comap p f)).toRingHom

@[simp]
theorem evalₐ_bDeRhamPlusMap (f : R →+* S) (n : ℕ) (x : BDeRhamPlus R p) :
    AdicCompletion.evalₐ (RingHom.ker (fontaineThetaInvertP S p)) n (bDeRhamPlusMap p f x) =
      fontaineThickeningMap p n f
        (AdicCompletion.evalₐ (RingHom.ker (fontaineThetaInvertP R p)) n x) := by
  obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective
    (AdicCompletion.evalₐ (RingHom.ker (fontaineThetaInvertP R p)) n x)
  exact (AdicCompletion.evalₐ_mapₐ _ _ n x).trans (by
    rw [← hy, Ideal.quotientMap_mk, fontaineThickeningMap_mk])

@[simp]
theorem bDeRhamPlusMap_toBDeRhamPlus (f : R →+* S) (w : WittVector p (PreTilt R p)) :
    bDeRhamPlusMap p f (toBDeRhamPlus R p w) =
      toBDeRhamPlus S p (WittVector.map (PreTilt.map p f) w) := by
  rw [toBDeRhamPlus_eq_of, toBDeRhamPlus_eq_of]
  exact (AdicCompletion.mapₐ_of _ _ _).trans (by simp)

@[simp]
theorem bDeRhamPlusMap_id :
    bDeRhamPlusMap p (RingHom.id R) = RingHom.id (BDeRhamPlus R p) :=
  RingHom.ext fun x ↦ AdicCompletion.ext_evalₐ fun n ↦ by
    simp [evalₐ_bDeRhamPlusMap]

/-- `bDeRhamPlusMap` respects composition of ring homomorphisms. -/
theorem bDeRhamPlusMap_comp {T : Type*} [CommRing T] [Fact ¬IsUnit (p : T)]
    [IsAdicComplete (span {(p : T)}) T] (g : S →+* T) (f : R →+* S) :
    bDeRhamPlusMap p (g.comp f) = (bDeRhamPlusMap p g).comp (bDeRhamPlusMap p f) :=
  RingHom.ext fun x ↦ AdicCompletion.ext_evalₐ fun n ↦ by
    simp [evalₐ_bDeRhamPlusMap, fontaineThickeningMap_comp]

/-- `fontaineThetaBDeRhamPlus` is natural with respect to `bDeRhamPlusMap`. -/
@[simp]
theorem fontaineThetaBDeRhamPlus_bDeRhamPlusMap (f : R →+* S) (x : BDeRhamPlus R p) :
    fontaineThetaBDeRhamPlus S p (bDeRhamPlusMap p f x) =
      Localization.awayNatCastMap p f (fontaineThetaBDeRhamPlus R p x) := by
  rw [← fontaineThickeningProj_evalₐ p 1 one_ne_zero, evalₐ_bDeRhamPlusMap, ← RingHom.comp_apply,
    fontaineThickeningProj_comp_fontaineThickeningMap, RingHom.comp_apply,
    fontaineThickeningProj_evalₐ]

end TauCeti
