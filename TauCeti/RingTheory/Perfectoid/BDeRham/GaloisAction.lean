/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Padics.Complex.GaloisAction
public import TauCeti.NumberTheory.Padics.Complex.MaximalIdeal
public import TauCeti.RingTheory.Perfectoid.Padic
public import TauCeti.RingTheory.Perfectoid.BDeRham.Filtration
public import TauCeti.RingTheory.Perfectoid.BDeRham.Map
public import TauCeti.RingTheory.Perfectoid.BDeRham.Valuation

/-!
# Functoriality of `B_dR` and the Galois action on `B_dR⁺` and `B_dR`

A ring homomorphism `f : R → S` of `p`-adically complete rings induces a ring homomorphism
`bDeRhamPlusMap p f : B_dR⁺(R) → B_dR⁺(S)`. Mathlib's `B_dR(R)` is the localization of
`B_dR⁺(R)` at the generators of the kernel of `θ`. When the map `W(R♭)[1/p] → W(S♭)[1/p]` induced by
`f` carries the kernel of `θ` onto the kernel of `θ`, as it does for a ring isomorphism, the map
`bDeRhamPlusMap p f` extends to `B_dR(R) → B_dR(S)`.

For `R = 𝓞_ℂ_[p]` this gives the action of `Gal(PadicAlgCl p / K)` on `B_dR⁺` and on `B_dR`,
through its action `PadicComplexInt.galoisEquiv` on `𝓞_ℂ_[p]`. It carries a generator `t` of the
kernel of `θ` on `B_dR⁺` to an associate of `t`, so it preserves the filtration `Fil^n = t^n B_dR⁺`.

## Main definitions

* `TauCeti.bDeRhamMap`: the map `B_dR(R) → B_dR(S)` induced by `f : R →+* S`.
* `TauCeti.PadicComplexInt.bDeRhamPlusGaloisHom`, `TauCeti.PadicComplexInt.bDeRhamGaloisHom`: the
  actions of `Gal(PadicAlgCl p / K)` on `B_dR⁺` and `B_dR`, as monoid homomorphisms to ring
  endomorphisms.

## Main results

* `TauCeti.bDeRhamMap_algebraMap`, `TauCeti.bDeRhamMap_id`, `TauCeti.bDeRhamMap_comp`: the map
  extends `bDeRhamPlusMap` and is functorial.
* `TauCeti.map_ker_fontaineThetaInvertP_ringEquiv`: a ring isomorphism carries the kernel of `θ`
  onto the kernel of `θ`.
* `TauCeti.bDeRhamMap_mem_bDeRhamFil`: the map respects the filtrations `bDeRhamFil` defined by
  `t` and by an associate of the image of `t`.
* `TauCeti.PadicComplexInt.bDeRhamGaloisHom_algebraMap`: the map `B_dR⁺ → B_dR` is equivariant.
* `TauCeti.PadicComplexInt.associated_bDeRhamPlusGaloisHom`,
  `TauCeti.PadicComplexInt.bDeRhamGaloisHom_mem_bDeRhamFil`: the Galois group carries a generator of
  the kernel of `θ` to an associate, and preserves the filtration `bDeRhamFil` that it defines.

## Provenance

Corresponds to the actions `New.Period.actBdRPlus` and `New.Period.actBdR` in
`src/Lib/PadicHodge/PeriodRings/DeRhamPeriods.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
Copyright 2026 Anthropic, PBC), descending from `grh-lean`, https://github.com/lsernau/grh-lean.
Here it is constructed for Mathlib's `BDeRham`, from the functoriality `bDeRhamPlusMap`.
-/

public section

open Ideal

namespace TauCeti

variable (p : ℕ) [Fact p.Prime] {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]
  [Fact ¬IsUnit (p : R)] [IsAdicComplete (span {(p : R)}) R]
  [Fact ¬IsUnit (p : S)] [IsAdicComplete (span {(p : S)}) S]
  [Fact ¬IsUnit (p : T)] [IsAdicComplete (span {(p : T)}) T]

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
  rw [map_mul, bDeRhamMap_algebraMap, ← hu, ← map_zpow, Units.coe_map]
  rfl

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

namespace PadicComplexInt

variable {p} {K : Type*} [Field K] [Algebra ℚ_[p] K] [Algebra K (PadicAlgCl p)]
  [IsScalarTower ℚ_[p] K (PadicAlgCl p)]

variable (K) in
/-- The action of `Gal(PadicAlgCl p / K)` on `B_dR⁺ = BDeRhamPlus 𝓞_ℂ_[p] p`, through its action
`galoisEquiv` on `𝓞_ℂ_[p]`, as a monoid homomorphism to ring endomorphisms. -/
@[expose] noncomputable def bDeRhamPlusGaloisHom :
    (PadicAlgCl p ≃ₐ[K] PadicAlgCl p) →* (BDeRhamPlus 𝓞_ℂ_[p] p →+* BDeRhamPlus 𝓞_ℂ_[p] p) where
  toFun σ := bDeRhamPlusMap p (galoisEquiv σ).toRingHom
  map_one' := by simp; rfl
  map_mul' σ τ := by rw [galoisEquiv_mul_toRingHom, bDeRhamPlusMap_comp]; rfl

/-- `σ` acts on `B_dR⁺` by the map induced by `galoisEquiv σ`. -/
theorem bDeRhamPlusGaloisHom_apply (σ : PadicAlgCl p ≃ₐ[K] PadicAlgCl p) :
    bDeRhamPlusGaloisHom K σ = bDeRhamPlusMap p (galoisEquiv σ).toRingHom :=
  rfl

variable (K) in
/-- The action of `Gal(PadicAlgCl p / K)` on `B_dR = BDeRham 𝓞_ℂ_[p] p`, extending its action on
`B_dR⁺`, as a monoid homomorphism to ring endomorphisms. -/
@[expose] noncomputable def bDeRhamGaloisHom :
    (PadicAlgCl p ≃ₐ[K] PadicAlgCl p) →* (BDeRham 𝓞_ℂ_[p] p →+* BDeRham 𝓞_ℂ_[p] p) where
  toFun σ := bDeRhamMap p (galoisEquiv σ).toRingHom
    (map_ker_fontaineThetaInvertP_ringEquiv p (galoisEquiv σ))
  map_one' := IsLocalization.ringHom_ext (bDeRhamSubmonoid 𝓞_ℂ_[p] p)
    (RingHom.ext fun x ↦ by simp)
  map_mul' σ τ := IsLocalization.ringHom_ext (bDeRhamSubmonoid 𝓞_ℂ_[p] p)
    (RingHom.ext fun x ↦ by simp [bDeRhamPlusMap_comp])

/-- The map `B_dR⁺ → B_dR` is equivariant for `Gal(PadicAlgCl p / K)`. -/
@[simp]
theorem bDeRhamGaloisHom_algebraMap (σ : PadicAlgCl p ≃ₐ[K] PadicAlgCl p)
    (x : BDeRhamPlus 𝓞_ℂ_[p] p) :
    bDeRhamGaloisHom K σ (algebraMap (BDeRhamPlus 𝓞_ℂ_[p] p) (BDeRham 𝓞_ℂ_[p] p) x) =
      algebraMap (BDeRhamPlus 𝓞_ℂ_[p] p) (BDeRham 𝓞_ℂ_[p] p) (bDeRhamPlusGaloisHom K σ x) :=
  bDeRhamMap_algebraMap p _ (map_ker_fontaineThetaInvertP_ringEquiv p (galoisEquiv σ)) x

/-- `Gal(PadicAlgCl p / K)` preserves the kernel of `θ` on `B_dR⁺`. -/
theorem bDeRhamPlusGaloisHom_mem_ker (σ : PadicAlgCl p ≃ₐ[K] PadicAlgCl p)
    {x : BDeRhamPlus 𝓞_ℂ_[p] p} (hx : x ∈ RingHom.ker (fontaineThetaBDeRhamPlus 𝓞_ℂ_[p] p)) :
    bDeRhamPlusGaloisHom K σ x ∈ RingHom.ker (fontaineThetaBDeRhamPlus 𝓞_ℂ_[p] p) := by
  rw [RingHom.mem_ker] at hx ⊢
  rw [bDeRhamPlusGaloisHom_apply, fontaineThetaBDeRhamPlus_bDeRhamPlusMap, hx, map_zero]

/-- `Gal(PadicAlgCl p / K)` carries a generator `t` of the kernel of `θ` on `B_dR⁺` to an associate
of `t`. -/
theorem associated_bDeRhamPlusGaloisHom (σ : PadicAlgCl p ≃ₐ[K] PadicAlgCl p)
    {t : BDeRhamPlus 𝓞_ℂ_[p] p}
    (ht : RingHom.ker (fontaineThetaBDeRhamPlus 𝓞_ℂ_[p] p) = span {t}) :
    Associated (bDeRhamPlusGaloisHom K σ t) t := by
  have : IsDomain (BDeRhamPlus 𝓞_ℂ_[p] p) :=
    (bDeRhamPlus_isDiscreteValuationRing p ℂ_[p] 𝓞_ℂ_[p]).choose
  have hmem (τ : PadicAlgCl p ≃ₐ[K] PadicAlgCl p) : t ∣ bDeRhamPlusGaloisHom K τ t := by
    rw [← mem_span_singleton, ← ht]
    exact bDeRhamPlusGaloisHom_mem_ker τ (ht ▸ mem_span_singleton_self t)
  refine associated_of_dvd_dvd ?_ (hmem σ)
  obtain ⟨c, hc⟩ := hmem σ⁻¹
  have h := DFunLike.congr_fun ((bDeRhamPlusGaloisHom K).map_mul σ σ⁻¹) t
  rw [mul_inv_cancel, map_one] at h
  replace h : t = bDeRhamPlusGaloisHom K σ (bDeRhamPlusGaloisHom K σ⁻¹ t) := h
  rw [hc, map_mul] at h
  exact ⟨_, h⟩

/-- `Gal(PadicAlgCl p / K)` preserves the filtration of `B_dR` defined by a generator `t` of the
kernel of `θ` on `B_dR⁺`. -/
theorem bDeRhamGaloisHom_mem_bDeRhamFil (σ : PadicAlgCl p ≃ₐ[K] PadicAlgCl p)
    {t : BDeRhamPlus 𝓞_ℂ_[p] p}
    (ht : IsUnit (algebraMap (BDeRhamPlus 𝓞_ℂ_[p] p) (BDeRham 𝓞_ℂ_[p] p) t))
    (hker : RingHom.ker (fontaineThetaBDeRhamPlus 𝓞_ℂ_[p] p) = span {t}) {n : ℤ}
    {x : BDeRham 𝓞_ℂ_[p] p} (hx : x ∈ bDeRhamFil ht n) :
    bDeRhamGaloisHom K σ x ∈ bDeRhamFil ht n :=
  bDeRhamMap_mem_bDeRhamFil p _ (map_ker_fontaineThetaInvertP_ringEquiv p (galoisEquiv σ)) ht ht
    (associated_bDeRhamPlusGaloisHom σ hker) hx

end PadicComplexInt

end TauCeti
