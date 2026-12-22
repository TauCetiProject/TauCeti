/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.AdicCompletion.AlgHom
public import TauCeti.RingTheory.Perfectoid.BDeRham.Filtration
public import TauCeti.RingTheory.Perfectoid.BDeRham.Thickening
public import TauCeti.RingTheory.Perfectoid.BDeRham.Valuation

/-!
# Functoriality of `BDeRhamPlus` and `BDeRham`

For `p`-adically complete commutative rings `R` and `S` in which `p` is not a unit, we define the
functorial ring homomorphism `TauCeti.bDeRhamPlusMap p f : BDeRhamPlus R p →+* BDeRhamPlus S p`
induced by `f : R →+* S` and establish its compatibility with the infinitesimal Fontaine
thickenings, `toBDeRhamPlus`, and `fontaineThetaBDeRhamPlus`. Mathlib's `BDeRham R p` is the
localization of `BDeRhamPlus R p` at the generators of the kernel of `θ`. When the map
`W(R♭)[1/p] → W(S♭)[1/p]` induced by `f` carries the kernel of `θ` onto the kernel of `θ`, as it
does for a ring isomorphism, `bDeRhamPlusMap p f` extends to
`TauCeti.bDeRhamMap p f hf : BDeRham R p →+* BDeRham S p`.

## Main definitions and results

* `TauCeti.fontaineThickeningProj_evalₐ`: projecting from `BDeRhamPlus R p` to the `n`-th
  Fontaine thickening (`n ≠ 0`) and then to `R[1/p]` recovers `fontaineThetaBDeRhamPlus R p`.
* `TauCeti.bDeRhamPlusMap`, `TauCeti.evalₐ_bDeRhamPlusMap`, `TauCeti.bDeRhamPlusMap_toBDeRhamPlus`,
  `TauCeti.bDeRhamPlusMap_id`, `TauCeti.bDeRhamPlusMap_comp`,
  `TauCeti.fontaineThetaBDeRhamPlus_bDeRhamPlusMap`: functoriality of `BDeRhamPlus` and naturality
  of `fontaineThetaBDeRhamPlus`.
* `TauCeti.bDeRhamPlusMap_of`: `bDeRhamPlusMap p f` extends the map `W(R♭)[1/p] → W(S♭)[1/p]`.
* `TauCeti.map_ker_fontaineThetaInvertP_ringEquiv`,
  `TauCeti.ker_fontaineThetaBDeRhamPlus_eq_span_bDeRhamPlusMap`: a ring isomorphism carries the
  kernel of `θ` onto the kernel of `θ`, on `W(R♭)[1/p]` and on `BDeRhamPlus`.
* `TauCeti.bDeRhamMap`, `TauCeti.bDeRhamMap_algebraMap`, `TauCeti.bDeRhamMap_id`,
  `TauCeti.bDeRhamMap_comp`: functoriality of `BDeRham`.
* `TauCeti.bDeRhamMap_mem_bDeRhamFil`: `bDeRhamMap` respects the filtrations `bDeRhamFil` defined by
  `t` and by an associate of the image of `t`.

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

/-- `fontaineThetaBDeRhamPlus` is natural with respect to `bDeRhamPlusMap`. -/
@[simp]
theorem fontaineThetaBDeRhamPlus_bDeRhamPlusMap (f : R →+* S) (x : BDeRhamPlus R p) :
    fontaineThetaBDeRhamPlus S p (bDeRhamPlusMap p f x) =
      Localization.awayNatCastMap p f (fontaineThetaBDeRhamPlus R p x) := by
  rw [← fontaineThickeningProj_evalₐ p 1 one_ne_zero, evalₐ_bDeRhamPlusMap, ← RingHom.comp_apply,
    fontaineThickeningProj_comp_fontaineThickeningMap, RingHom.comp_apply,
    fontaineThickeningProj_evalₐ]

variable {T : Type*} [CommRing T] [Fact ¬IsUnit (p : T)] [IsAdicComplete (span {(p : T)}) T]

/-- `bDeRhamPlusMap p f` extends the map `W(R♭)[1/p] → W(S♭)[1/p]` induced by `f`. -/
@[simp]
theorem bDeRhamPlusMap_of (f : R →+* S) (x : Localization.Away (p : WittVector p (PreTilt R p))) :
    bDeRhamPlusMap p f (AdicCompletion.of (RingHom.ker (fontaineThetaInvertP R p)) _ x) =
      AdicCompletion.of (RingHom.ker (fontaineThetaInvertP S p)) _
        (Localization.awayNatCastMap p (WittVector.map (PreTilt.map p f)) x) :=
  AdicCompletion.ext_evalₐ fun n ↦ (evalₐ_bDeRhamPlusMap p f n _).trans <| by
    rw [AdicCompletion.evalₐ_of, AdicCompletion.evalₐ_of, fontaineThickeningMap_mk]

/-- A ring isomorphism carries the kernel of `θ` on `W(R♭)[1/p]` onto the kernel of `θ` on
`W(S♭)[1/p]`. -/
theorem map_ker_fontaineThetaInvertP_ringEquiv (e : R ≃+* S) :
    (RingHom.ker (fontaineThetaInvertP R p)).map
        (Localization.awayNatCastMap p (WittVector.map (PreTilt.map p e.toRingHom))) =
      RingHom.ker (fontaineThetaInvertP S p) := by
  refine le_antisymm (Ideal.map_le_iff_le_comap.mpr
    (ker_fontaineThetaInvertP_le_comap (R := R) (S := S) p e.toRingHom)) fun x hx ↦ ?_
  have h : (Localization.awayNatCastMap p (WittVector.map (p := p)
      (PreTilt.map p e.toRingHom))).comp (Localization.awayNatCastMap p
        (WittVector.map (p := p) (PreTilt.map p e.symm.toRingHom))) = RingHom.id _ := by
    rw [← Localization.awayNatCastMap_comp, ← WittVector.map_comp, ← PreTilt.map_comp,
      RingEquiv.toRingHom_comp_symm_toRingHom, PreTilt.map_id, WittVector.map_id,
      Localization.awayNatCastMap_id]
  rw [← RingHom.id_apply x, ← h, RingHom.comp_apply]
  exact mem_map_of_mem _ (ker_fontaineThetaInvertP_le_comap p e.symm.toRingHom hx)

/-- A ring isomorphism carries a generator of the kernel of `θ` on `B_dR⁺(R)` to a generator of the
kernel of `θ` on `B_dR⁺(S)`. -/
theorem ker_fontaineThetaBDeRhamPlus_eq_span_bDeRhamPlusMap (e : R ≃+* S) {t : BDeRhamPlus R p}
    (ht : RingHom.ker (fontaineThetaBDeRhamPlus R p) = span {t}) :
    RingHom.ker (fontaineThetaBDeRhamPlus S p) = span {bDeRhamPlusMap p e.toRingHom t} := by
  refine le_antisymm (fun x hx ↦ ?_) (span_le.mpr (Set.singleton_subset_iff.mpr ?_))
  · have hy : bDeRhamPlusMap p e.symm.toRingHom x ∈ span {t} := by
      rw [← ht, RingHom.mem_ker, fontaineThetaBDeRhamPlus_bDeRhamPlusMap, RingHom.mem_ker.mp hx,
        map_zero]
    obtain ⟨c, hc⟩ := mem_span_singleton'.mp hy
    have hx' : x = bDeRhamPlusMap p e.toRingHom (bDeRhamPlusMap p e.symm.toRingHom x) := by
      rw [← RingHom.comp_apply, ← bDeRhamPlusMap_comp, RingEquiv.toRingHom_comp_symm_toRingHom,
        bDeRhamPlusMap_id, RingHom.id_apply]
    rw [hx', ← hc, map_mul]
    exact mul_mem_left _ _ (mem_span_singleton_self _)
  · have h0 : t ∈ RingHom.ker (fontaineThetaBDeRhamPlus R p) := ht ▸ mem_span_singleton_self t
    rw [SetLike.mem_coe, RingHom.mem_ker, fontaineThetaBDeRhamPlus_bDeRhamPlusMap,
      RingHom.mem_ker.mp h0, map_zero]

section BDeRhamMap

variable (f : R →+* S)
  (hf : (RingHom.ker (fontaineThetaInvertP R p)).map
    (Localization.awayNatCastMap p (WittVector.map (PreTilt.map p f))) =
      RingHom.ker (fontaineThetaInvertP S p))

include hf in
/-- If `f` carries the kernel of `θ` onto the kernel of `θ`, then `bDeRhamPlusMap p f` carries the
elements inverted in `B_dR(R)` to elements inverted in `B_dR(S)`. -/
theorem bDeRhamSubmonoid_le_comap_bDeRhamPlusMap :
    bDeRhamSubmonoid R p ≤ (bDeRhamSubmonoid S p).comap (bDeRhamPlusMap p f) := by
  intro m hm
  rw [bDeRhamSubmonoid_def] at hm
  refine Submonoid.closure_induction
    (motive := fun y _ ↦ y ∈ (bDeRhamSubmonoid S p).comap (bDeRhamPlusMap p f)) ?_ (one_mem _)
    (fun _ _ _ _ ↦ mul_mem) hm
  rintro _ ⟨a, ha : _ = span {a}, rfl⟩
  refine Submonoid.mem_comap.mpr ?_
  exact (congrArg (· ∈ bDeRhamSubmonoid S p) (bDeRhamPlusMap_of p f a)).mpr
    (mem_bDeRhamSubmonoid_of_ker_eq_span S p
      (by rw [← hf, ha, map_span, Set.image_singleton]))

/-- The ring homomorphism `B_dR(R) → B_dR(S)` extending `bDeRhamPlusMap p f`, when the map
induced by `f` carries the kernel of `θ` onto the kernel of `θ`. -/
noncomputable def bDeRhamMap : BDeRham R p →+* BDeRham S p :=
  IsLocalization.map (M := bDeRhamSubmonoid R p) (T := bDeRhamSubmonoid S p) (BDeRham S p)
    (bDeRhamPlusMap p f) (bDeRhamSubmonoid_le_comap_bDeRhamPlusMap p f hf)

/-- `bDeRhamMap p f hf` extends `bDeRhamPlusMap p f`. -/
@[simp]
theorem bDeRhamMap_algebraMap (x : BDeRhamPlus R p) :
    bDeRhamMap p f hf (algebraMap (BDeRhamPlus R p) (BDeRham R p) x) =
      algebraMap (BDeRhamPlus S p) (BDeRham S p) (bDeRhamPlusMap p f x) :=
  IsLocalization.map_eq _ _

/-- `bDeRhamMap p f hf` carries the filtration defined by `t` into the filtration defined by any
associate of the image of `t`. -/
theorem bDeRhamMap_mem_bDeRhamFil {t : BDeRhamPlus R p} {t' : BDeRhamPlus S p}
    (ht : IsUnit (algebraMap (BDeRhamPlus R p) (BDeRham R p) t))
    (ht' : IsUnit (algebraMap (BDeRhamPlus S p) (BDeRham S p) t'))
    (h : Associated (bDeRhamPlusMap p f t) t') {n : ℤ} {x : BDeRham R p}
    (hx : x ∈ bDeRhamFil ht n) : bDeRhamMap p f hf x ∈ bDeRhamFil ht' n := by
  have ht'' : IsUnit (algebraMap (BDeRhamPlus S p) (BDeRham S p) (bDeRhamPlusMap p f t)) := by
    rw [← bDeRhamMap_algebraMap p f hf]
    exact ht.map _
  have hu : Units.map (bDeRhamMap p f hf : BDeRham R p →* BDeRham S p) ht.unit = ht''.unit :=
    Units.ext (by simp)
  obtain ⟨y, rfl⟩ := (mem_bDeRhamFil_iff ht).mp hx
  rw [← bDeRhamFil_eq_of_associated ht'' ht' h, mem_bDeRhamFil_iff]
  refine ⟨bDeRhamPlusMap p f y, ?_⟩
  rw [map_mul, bDeRhamMap_algebraMap, ← hu, ← map_zpow, Units.coe_map, MonoidHom.coe_ofClass]

end BDeRhamMap

/-- The map induced by the identity is the identity. -/
@[simp]
theorem bDeRhamMap_id (h : (RingHom.ker (fontaineThetaInvertP R p)).map
    (Localization.awayNatCastMap p (WittVector.map (PreTilt.map p (RingHom.id R)))) =
      RingHom.ker (fontaineThetaInvertP R p)) :
    bDeRhamMap p (RingHom.id R) h = RingHom.id (BDeRham R p) :=
  IsLocalization.ringHom_ext (bDeRhamSubmonoid R p) (RingHom.ext fun x ↦ by simp)

/-- `bDeRhamMap` respects composition. -/
theorem bDeRhamMap_comp (g : S →+* T) (f : R →+* S)
    (hg : (RingHom.ker (fontaineThetaInvertP S p)).map
      (Localization.awayNatCastMap p (WittVector.map (PreTilt.map p g))) =
        RingHom.ker (fontaineThetaInvertP T p))
    (hf : (RingHom.ker (fontaineThetaInvertP R p)).map
      (Localization.awayNatCastMap p (WittVector.map (PreTilt.map p f))) =
        RingHom.ker (fontaineThetaInvertP S p))
    (hgf : (RingHom.ker (fontaineThetaInvertP R p)).map
      (Localization.awayNatCastMap p (WittVector.map (PreTilt.map p (g.comp f)))) =
        RingHom.ker (fontaineThetaInvertP T p)) :
    bDeRhamMap p (g.comp f) hgf = (bDeRhamMap p g hg).comp (bDeRhamMap p f hf) :=
  IsLocalization.ringHom_ext (bDeRhamSubmonoid R p)
    (RingHom.ext fun x ↦ by simp [bDeRhamPlusMap_comp])

end TauCeti
