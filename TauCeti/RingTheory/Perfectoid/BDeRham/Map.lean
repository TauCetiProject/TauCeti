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
* `TauCeti.bDeRhamPlusMap`, `TauCeti.evalₐ_bDeRhamPlusMap`, `TauCeti.bDeRhamPlusMap_toBDeRhamPlus`,
  `TauCeti.bDeRhamPlusMap_id`, `TauCeti.bDeRhamPlusMap_comp`,
  `TauCeti.fontaineThetaBDeRhamPlus_bDeRhamPlusMap`: functoriality of `BDeRhamPlus` and naturality
  of `fontaineThetaBDeRhamPlus`.
* `TauCeti.bDeRhamPlusMapEquiv`, `TauCeti.bDeRhamPlusMapAut`: ring isomorphisms induce ring
  isomorphisms, giving a group homomorphism `RingAut R →* RingAut (BDeRhamPlus R p)`.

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

/-- The ring isomorphism `BDeRhamPlus R p ≃+* BDeRhamPlus S p` induced by `e : R ≃+* S`, with
inverse induced by `e.symm`. -/
noncomputable def bDeRhamPlusMapEquiv (e : R ≃+* S) :
    BDeRhamPlus R p ≃+* BDeRhamPlus S p :=
  RingEquiv.ofRingHom (bDeRhamPlusMap p e.toRingHom) (bDeRhamPlusMap p e.symm.toRingHom)
    (by rw [← bDeRhamPlusMap_comp, RingEquiv.toRingHom_comp_symm_toRingHom, bDeRhamPlusMap_id])
    (by rw [← bDeRhamPlusMap_comp, RingEquiv.symm_toRingHom_comp_toRingHom, bDeRhamPlusMap_id])

@[simp]
theorem bDeRhamPlusMapEquiv_apply (e : R ≃+* S) (x : BDeRhamPlus R p) :
    bDeRhamPlusMapEquiv p e x = bDeRhamPlusMap p e.toRingHom x :=
  (rfl)

/-- The inverse of the isomorphism induced by `e` is the isomorphism induced by `e.symm`. -/
@[simp]
theorem bDeRhamPlusMapEquiv_symm (e : R ≃+* S) :
    (bDeRhamPlusMapEquiv p e).symm = bDeRhamPlusMapEquiv p e.symm :=
  (rfl)

/-- The group homomorphism `RingAut R →* RingAut (BDeRhamPlus R p)` given by the functoriality of
`BDeRhamPlus`. -/
noncomputable def bDeRhamPlusMapAut : RingAut R →* RingAut (BDeRhamPlus R p) where
  toFun := bDeRhamPlusMapEquiv p
  map_one' := RingEquiv.ext fun x ↦ by
    rw [bDeRhamPlusMapEquiv_apply, RingAut.one_apply, RingAut.one_eq_refl,
      RingEquiv.toRingHom_refl', bDeRhamPlusMap_id, RingHom.id_apply]
  map_mul' e₁ e₂ := RingEquiv.ext fun x ↦ by
    -- Multiplication in `RingAut R` is composition: `e₁ * e₂ = e₂.trans e₁`.
    rw [RingAut.mul_apply, bDeRhamPlusMapEquiv_apply, bDeRhamPlusMapEquiv_apply,
      bDeRhamPlusMapEquiv_apply, show e₁ * e₂ = e₂.trans e₁ from rfl, RingEquiv.toRingHom_trans',
      bDeRhamPlusMap_comp, RingHom.comp_apply]

@[simp]
theorem bDeRhamPlusMapAut_apply (e : RingAut R) (x : BDeRhamPlus R p) :
    bDeRhamPlusMapAut p e x = bDeRhamPlusMap p e.toRingHom x :=
  (rfl)

/-- `fontaineThetaBDeRhamPlus` is natural with respect to `bDeRhamPlusMap`. -/
@[simp]
theorem fontaineThetaBDeRhamPlus_bDeRhamPlusMap (f : R →+* S) (x : BDeRhamPlus R p) :
    fontaineThetaBDeRhamPlus S p (bDeRhamPlusMap p f x) =
      Localization.awayNatCastMap p f (fontaineThetaBDeRhamPlus R p x) := by
  rw [← fontaineThickeningProj_evalₐ p 1 one_ne_zero, evalₐ_bDeRhamPlusMap, ← RingHom.comp_apply,
    fontaineThickeningProj_comp_fontaineThickeningMap, RingHom.comp_apply,
    fontaineThickeningProj_evalₐ]

end TauCeti
