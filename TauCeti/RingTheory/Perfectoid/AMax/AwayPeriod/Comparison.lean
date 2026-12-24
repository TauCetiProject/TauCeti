/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.PeriodRing.ChangeOfRing
public import TauCeti.RingTheory.Perfectoid.AMax.AwayPeriod.Action
public import TauCeti.RingTheory.Perfectoid.AMax.Galois

import TauCeti.RingTheory.Localization.Action

/-!
# Comparing `B⁺_cris[1/t]` with `B_max`

Let `t = log[ε]` be the cyclotomic period of `B⁺_cris` (`TauCeti.Perfectoid.bCrisPlusPeriod`). This
file studies the localization `B⁺_cris[1/t]`, the presentation of `B_cris` attached to `t`, next to
`B_max = B⁺_max[1/t]` (`TauCeti.Perfectoid.BMaxAwayPeriod`).

A monoid `G` acting on a `p`-adically complete untilt `O` acts on `B⁺_cris`
(`TauCeti.Perfectoid.BCrisPlus.galoisAction`). When every `g` carries `t` to a unit of
`B⁺_cris[1/t]`, the action extends uniquely to `B⁺_cris[1/t]`, commutes with Frobenius and is
`ℚ_p`-linear. For the Galois group of a field `K` between `ℚ_p` and `PadicAlgCl p`, acting on
`O = 𝓞_ℂ_[p]`, the condition holds because `σ t = χ(σ) t` for the cyclotomic character `χ`.

The comparison map `ι : B⁺_cris[1/t] → B_max` and the Frobenius factorization
`ψ : B_max → B⁺_cris[1/t]` (`TauCeti.Perfectoid.frobeniusToBCrisAway`) are maps of `ℚ_p`-algebras,
and both are equivariant for the Galois group. Since `ι ∘ ψ` and `ψ ∘ ι` are the Frobenius
endomorphisms, this realizes `φ(B_max) ⊆ B_cris ⊆ B_max` with equivariant maps. Consequently, for
a `ℚ_p`-linear action of a monoid `Γ` on `V` and the actions on the period rings through a
homomorphism `j` from `Γ` to the Galois group, the comparison map
`B ⊗ (B ⊗ V)^Γ → B ⊗ V` is surjective for `B = B⁺_cris[1/t]` if and only if it is for `B = B_max`.
This is the surjectivity half of the maximal-period criterion for crystalline representations;
the injectivity of the crystalline comparison map is a separate statement. No finiteness or
continuity is assumed of `V`.

## Main definitions

* `TauCeti.Perfectoid.BCrisAwayPeriod`: the localization `B⁺_cris[1/t]`.
* `TauCeti.Perfectoid.BCrisAwayPeriod.mapMonoidHom`,
  `TauCeti.Perfectoid.BCrisAwayPeriod.mulSemiringAction`,
  `TauCeti.Perfectoid.BCrisAwayPeriod.mulSemiringActionComp`: the action on `B⁺_cris[1/t]`, and
  the action of `Γ` through `j : Γ →* G`.
* `TauCeti.Perfectoid.toBMaxAwayPeriod`, `TauCeti.Perfectoid.frobeniusToBCrisAwayPeriod`: the maps
  `ι` and `ψ` as maps of `ℚ_p`-algebras.

## Main results

* `TauCeti.Perfectoid.BCrisAwayPeriod.mapMonoidHom_unique`: an action on `B⁺_cris[1/t]` by ring
  endomorphisms extending the action on `B⁺_cris` is `mapMonoidHom`.
* `TauCeti.Perfectoid.BCrisAwayPeriod.bCrisAwayFrobenius_mapMonoidHom`: the action commutes with
  Frobenius.
* `TauCeti.Perfectoid.BCrisAwayPeriod.smulCommClass_padic`: the action is `ℚ_p`-linear.
* `TauCeti.PadicComplexInt.isUnit_algebraMap_galoisAction_bCrisPlusPeriod`: the Galois group
  carries `t` to units of `B⁺_cris[1/t]`.
* `TauCeti.PadicComplexInt.awayMap_toBMaxPlus_mapMonoidHom`,
  `TauCeti.PadicComplexInt.frobeniusToBCrisAway_mapMonoidHom`: `ι` and `ψ` are equivariant.
* `TauCeti.PadicComplexInt.periodComparison_bCrisAwayPeriod_surjective_iff`: the comparison map
  of `B⁺_cris[1/t]` is surjective if and only if the comparison map of `B_max` is.

## References

* P. Colmez, *Théorie d'Iwasawa des représentations de de Rham d'un corps local*, Ann. of Math.
  **148** (1998), §III.2; author-posted copy, p. 24: `B_cris = B⁺_cris[1/t]`,
  `B_max = B⁺_max[1/t]` and `φ(B_max) ⊂ B_cris ⊂ B_max`.

## Provenance

Original formalization built on `TauCeti.RingTheory.Perfectoid.AMax.Invariants`,
`TauCeti.RingTheory.Perfectoid.AMax.Galois` and
`TauCeti.RepresentationTheory.PeriodRing.ChangeOfRing`.
-/

public section

open _root_.WittVector

open scoped TauCeti.Perfectoid.ACris

namespace TauCeti.Perfectoid

/-- The localization `B⁺_cris[1/t]` of `B⁺_cris` at its cyclotomic period `t = log[ε]`. -/
noncomputable abbrev BCrisAwayPeriod (p : ℕ) [Fact p.Prime] {S : Type*} [CommRing S] [CharP S p]
    [PerfectRing S p] [Algebra ℤ_[p] (WittVector p S)] (ε : S) :=
  Localization.Away (bCrisPlusPeriod p ε)

section AlgebraMaps

variable {p : ℕ} [Fact p.Prime] {O : Type*} [CommRing O] [Fact ¬IsUnit (p : O)]
  {ε : PreTilt O p}

variable (p ε) in
/-- The comparison map `B⁺_cris[1/t] → B_max`, as a map of `ℚ_p`-algebras. -/
noncomputable def toBMaxAwayPeriod : BCrisAwayPeriod p ε →ₐ[ℚ_[p]] BMaxAwayPeriod p ε :=
  { Localization.awayMap (toBMaxPlus p ε) (bCrisPlusPeriod p ε) with
    commutes' := fun c ↦ by
      refine RingHom.congr_fun (f := (Localization.awayMap (toBMaxPlus p ε)
          (bCrisPlusPeriod p ε)).comp (algebraMap ℚ_[p] (BCrisAwayPeriod p ε)))
        (g := algebraMap ℚ_[p] (BMaxAwayPeriod p ε))
        (IsLocalization.ringHom_ext (Submonoid.powers (p : ℤ_[p])) (RingHom.ext fun a ↦ ?_)) c
      simp only [RingHom.comp_apply, ← IsScalarTower.algebraMap_apply]
      rw [IsScalarTower.algebraMap_apply ℤ_[p] (BCrisPlus p (xi p ε)) (BCrisAwayPeriod p ε),
        IsScalarTower.algebraMap_apply ℤ_[p] (ACris p (xi p ε)) (BCrisPlus p (xi p ε)),
        IsScalarTower.algebraMap_apply ℤ_[p] (BMaxPlus p ε) (BMaxAwayPeriod p ε),
        IsScalarTower.algebraMap_apply ℤ_[p] (AMax p ε) (BMaxPlus p ε)]
      simp [Localization.awayMap] }

/-- `toBMaxAwayPeriod` is `Localization.awayMap (toBMaxPlus p ε) t`. -/
@[simp]
theorem toBMaxAwayPeriod_apply (x : BCrisAwayPeriod p ε) :
    toBMaxAwayPeriod p ε x = Localization.awayMap (toBMaxPlus p ε) (bCrisPlusPeriod p ε) x :=
  (rfl)

variable (p ε) in
/-- The Frobenius factorization `B_max → B⁺_cris[1/t]`, as a map of `ℚ_p`-algebras. -/
noncomputable def frobeniusToBCrisAwayPeriod : BMaxAwayPeriod p ε →ₐ[ℚ_[p]] BCrisAwayPeriod p ε :=
  { frobeniusToBCrisAway p ε (bCrisPlusPeriod p ε)
      (isUnit_algebraMap_frobenius_bCrisPlusPeriod p ε) with
    commutes' := fun c ↦ by
      refine RingHom.congr_fun (f := (frobeniusToBCrisAway p ε (bCrisPlusPeriod p ε)
          (isUnit_algebraMap_frobenius_bCrisPlusPeriod p ε)).comp
            (algebraMap ℚ_[p] (BMaxAwayPeriod p ε)))
        (g := algebraMap ℚ_[p] (BCrisAwayPeriod p ε))
        (IsLocalization.ringHom_ext (Submonoid.powers (p : ℤ_[p])) (RingHom.ext fun a ↦ ?_)) c
      simp only [RingHom.comp_apply, ← IsScalarTower.algebraMap_apply]
      rw [IsScalarTower.algebraMap_apply ℤ_[p] (BCrisPlus p (xi p ε)) (BCrisAwayPeriod p ε),
        IsScalarTower.algebraMap_apply ℤ_[p] (ACris p (xi p ε)) (BCrisPlus p (xi p ε)),
        IsScalarTower.algebraMap_apply ℤ_[p] (BMaxPlus p ε) (BMaxAwayPeriod p ε),
        IsScalarTower.algebraMap_apply ℤ_[p] (AMax p ε) (BMaxPlus p ε)]
      simp }

/-- `frobeniusToBCrisAwayPeriod` is `frobeniusToBCrisAway p ε t`. -/
@[simp]
theorem frobeniusToBCrisAwayPeriod_apply (y : BMaxAwayPeriod p ε) :
    frobeniusToBCrisAwayPeriod p ε y = frobeniusToBCrisAway p ε (bCrisPlusPeriod p ε)
      (isUnit_algebraMap_frobenius_bCrisPlusPeriod p ε) y :=
  (rfl)

end AlgebraMaps

namespace BCrisAwayPeriod

variable {p : ℕ} [Fact p.Prime] {O : Type*} [CommRing O] [Fact ¬IsUnit (p : O)]
  [IsAdicComplete (Ideal.span {(p : O)}) O] {ε : PreTilt O p}
  (hker : RingHom.ker (fontaineTheta O p) = Ideal.span {xi p ε})
  {G : Type*} [Monoid G] [MulSemiringAction G O]
  (ht : ∀ g : G, IsUnit (algebraMap (BCrisPlus p (xi p ε)) (BCrisAwayPeriod p ε)
    (BCrisPlus.galoisAction hker g (bCrisPlusPeriod p ε))))

/-- The action of `G` on `B⁺_cris[1/t]` by ring endomorphisms, extending its action on `B⁺_cris`,
when every `g` carries `t` to a unit of `B⁺_cris[1/t]`. -/
noncomputable def mapMonoidHom : G →* (BCrisAwayPeriod p ε →+* BCrisAwayPeriod p ε) :=
  letI := BCrisPlus.mulSemiringAction (G := G) hker
  TauCeti.IsLocalization.localizationRingEnd
    (S := Submonoid.powers (bCrisPlusPeriod p ε)) (BCrisAwayPeriod p ε) <| by
      rintro g ⟨_, n, rfl⟩
      simpa only [BCrisPlus.smul_def, map_pow] using (ht g).pow n

/-- On `B⁺_cris` the action on `B⁺_cris[1/t]` is the action on `B⁺_cris`. -/
@[simp]
theorem mapMonoidHom_algebraMap (g : G) (x : BCrisPlus p (xi p ε)) :
    mapMonoidHom hker ht g (algebraMap (BCrisPlus p (xi p ε)) (BCrisAwayPeriod p ε) x) =
      algebraMap (BCrisPlus p (xi p ε)) (BCrisAwayPeriod p ε)
        (BCrisPlus.galoisAction hker g x) := by
  let := BCrisPlus.mulSemiringAction (G := G) hker
  rw [mapMonoidHom, TauCeti.IsLocalization.localizationRingEnd_algebraMap, BCrisPlus.smul_def]

/-- An action of `G` on `B⁺_cris[1/t]` by ring endomorphisms extending the action on `B⁺_cris` is
`mapMonoidHom`. -/
theorem mapMonoidHom_unique (ρ : G →* (BCrisAwayPeriod p ε →+* BCrisAwayPeriod p ε))
    (hρ : ∀ (g : G) (x : BCrisPlus p (xi p ε)),
      ρ g (algebraMap (BCrisPlus p (xi p ε)) (BCrisAwayPeriod p ε) x) =
        algebraMap (BCrisPlus p (xi p ε)) (BCrisAwayPeriod p ε) (BCrisPlus.galoisAction hker g x)) :
    mapMonoidHom hker ht = ρ := by
  let := BCrisPlus.mulSemiringAction (G := G) hker
  exact TauCeti.IsLocalization.localizationRingEnd_unique _ _ ρ fun g x ↦ by
    rw [hρ, BCrisPlus.smul_def]

/-- The action on `B⁺_cris[1/t]` fixes the image of `ℚ_p`. -/
@[simp]
theorem mapMonoidHom_algebraMap_padic (g : G) (c : ℚ_[p]) :
    mapMonoidHom hker ht g (algebraMap ℚ_[p] (BCrisAwayPeriod p ε) c) =
      algebraMap ℚ_[p] (BCrisAwayPeriod p ε) c := by
  rw [IsScalarTower.algebraMap_apply ℚ_[p] (BCrisPlus p (xi p ε)) (BCrisAwayPeriod p ε),
    mapMonoidHom_algebraMap, AlgHom.commutes]

/-- The action commutes with the Frobenius endomorphism of `B⁺_cris[1/t]`. -/
@[simp]
theorem bCrisAwayFrobenius_mapMonoidHom (g : G) (x : BCrisAwayPeriod p ε) :
    bCrisAwayFrobenius p ε (bCrisPlusPeriod p ε) (isUnit_algebraMap_frobenius_bCrisPlusPeriod p ε)
        (mapMonoidHom hker ht g x) =
      mapMonoidHom hker ht g (bCrisAwayFrobenius p ε (bCrisPlusPeriod p ε)
        (isUnit_algebraMap_frobenius_bCrisPlusPeriod p ε) x) := by
  refine RingHom.congr_fun
    (f := (bCrisAwayFrobenius p ε _ (isUnit_algebraMap_frobenius_bCrisPlusPeriod p ε)).comp
      (mapMonoidHom hker ht g))
    (g := (mapMonoidHom hker ht g).comp
      (bCrisAwayFrobenius p ε _ (isUnit_algebraMap_frobenius_bCrisPlusPeriod p ε))) ?_ x
  exact IsLocalization.ringHom_ext (Submonoid.powers (bCrisPlusPeriod p ε))
    (RingHom.ext fun y ↦ by simp [BCrisPlus.galoisAction_wittFrobenius])

/-- The action of `G` on `B⁺_cris[1/t]` by ring endomorphisms extending its action on `B⁺_cris`. -/
@[instance_reducible]
noncomputable def mulSemiringAction : MulSemiringAction G (BCrisAwayPeriod p ε) :=
  MulSemiringAction.compHom (BCrisAwayPeriod p ε) (mapMonoidHom hker ht)

/-- The action on `B⁺_cris[1/t]` is given by `mapMonoidHom`. -/
theorem smul_def (g : G) (x : BCrisAwayPeriod p ε) :
    letI := mulSemiringAction hker ht
    g • x = mapMonoidHom hker ht g x :=
  (rfl)

/-- The action on `B⁺_cris[1/t]` is `ℚ_p`-linear. -/
theorem smulCommClass_padic :
    letI := mulSemiringAction hker ht
    SMulCommClass G ℚ_[p] (BCrisAwayPeriod p ε) :=
  letI := mulSemiringAction hker ht
  ⟨fun g c x ↦ by
    have h (y : BCrisAwayPeriod p ε) : c • y = algebraMap _ _ c * y := Algebra.smul_def c y
    rw [smul_def, smul_def, h, h, map_mul, mapMonoidHom_algebraMap_padic]⟩

section Comp

variable {Γ : Type*} [Monoid Γ] (j : Γ →* G)

/-- The action of `Γ` on `B⁺_cris[1/t]` through a homomorphism `j : Γ →* G`. -/
@[instance_reducible]
noncomputable def mulSemiringActionComp : MulSemiringAction Γ (BCrisAwayPeriod p ε) :=
  MulSemiringAction.compHom (BCrisAwayPeriod p ε) ((mapMonoidHom hker ht).comp j)

/-- `γ` acts on `B⁺_cris[1/t]` as `j γ`. -/
theorem mulSemiringActionComp_smul_def (γ : Γ) (x : BCrisAwayPeriod p ε) :
    letI := mulSemiringActionComp hker ht j
    γ • x = mapMonoidHom hker ht (j γ) x :=
  (rfl)

/-- The action on `B⁺_cris[1/t]` through `j` is `ℚ_p`-linear. -/
theorem smulCommClass_mulSemiringActionComp :
    letI := mulSemiringActionComp hker ht j
    SMulCommClass Γ ℚ_[p] (BCrisAwayPeriod p ε) :=
  letI := mulSemiringAction hker ht
  haveI := smulCommClass_padic hker ht
  letI := mulSemiringActionComp hker ht j
  ⟨fun γ ↦ smul_comm (j γ)⟩

end Comp

end BCrisAwayPeriod

end TauCeti.Perfectoid

namespace TauCeti.PadicComplexInt

open Perfectoid

variable {p : ℕ} [Fact p.Prime] {K : Type*} [Field K] [Algebra ℚ_[p] K]
  [Algebra K (PadicAlgCl p)] [IsScalarTower ℚ_[p] K (PadicAlgCl p)] {ε : PreTilt 𝓞_ℂ_[p] p}
  (hε : ε.IsPrimitiveRootSystem)

/-- Every `σ ∈ Gal(PadicAlgCl p / K)` carries `t` to a unit of `B⁺_cris[1/t]`, so the Galois group
acts on `B⁺_cris[1/t]` through `BCrisAwayPeriod.mapMonoidHom`. -/
theorem isUnit_algebraMap_galoisAction_bCrisPlusPeriod (σ : PadicAlgCl p ≃ₐ[K] PadicAlgCl p) :
    IsUnit (algebraMap (BCrisPlus p (xi p ε)) (BCrisAwayPeriod p ε)
      (BCrisPlus.galoisAction (ker_fontaineTheta_eq_span_xi hε) σ (bCrisPlusPeriod p ε))) := by
  rw [galoisAction_bCrisPlusPeriod hε, map_mul]
  exact (((cyclotomicCharacter (PadicAlgCl p) p σ.toRingEquiv).isUnit.map
    (algebraMap ℤ_[p] (BCrisPlus p (xi p ε)))).map _).mul
    (IsLocalization.Away.algebraMap_isUnit _)

/-- The comparison map `B⁺_cris[1/t] → B_max` is equivariant for `Gal(PadicAlgCl p / K)`. -/
@[simp]
theorem awayMap_toBMaxPlus_mapMonoidHom (σ : PadicAlgCl p ≃ₐ[K] PadicAlgCl p)
    (x : BCrisAwayPeriod p ε) :
    Localization.awayMap (toBMaxPlus p ε) (bCrisPlusPeriod p ε)
        (BCrisAwayPeriod.mapMonoidHom (ker_fontaineTheta_eq_span_xi hε)
          (isUnit_algebraMap_galoisAction_bCrisPlusPeriod hε) σ x) =
      BMaxAwayPeriod.mapMonoidHom (smul_xi_mem_span_pair (ker_fontaineTheta_eq_span_xi hε))
        (isUnit_algebraMap_mapMonoidHom_period hε) σ
        (Localization.awayMap (toBMaxPlus p ε) (bCrisPlusPeriod p ε) x) := by
  refine RingHom.congr_fun
    (f := (Localization.awayMap (toBMaxPlus p ε) (bCrisPlusPeriod p ε)).comp
      (BCrisAwayPeriod.mapMonoidHom (ker_fontaineTheta_eq_span_xi hε)
        (isUnit_algebraMap_galoisAction_bCrisPlusPeriod hε) σ))
    (g := (BMaxAwayPeriod.mapMonoidHom (smul_xi_mem_span_pair (ker_fontaineTheta_eq_span_xi hε))
        (isUnit_algebraMap_mapMonoidHom_period hε) σ).comp
      (Localization.awayMap (toBMaxPlus p ε) (bCrisPlusPeriod p ε))) ?_ x
  exact IsLocalization.ringHom_ext (Submonoid.powers (bCrisPlusPeriod p ε))
    (RingHom.ext fun y ↦ by simp [Localization.awayMap, toBMaxPlus_galoisAction])

/-- The Frobenius factorization `B_max → B⁺_cris[1/t]` is equivariant for
`Gal(PadicAlgCl p / K)`. -/
@[simp]
theorem frobeniusToBCrisAway_mapMonoidHom (σ : PadicAlgCl p ≃ₐ[K] PadicAlgCl p)
    (y : BMaxAwayPeriod p ε) :
    frobeniusToBCrisAway p ε (bCrisPlusPeriod p ε) (isUnit_algebraMap_frobenius_bCrisPlusPeriod p ε)
        (BMaxAwayPeriod.mapMonoidHom (smul_xi_mem_span_pair (ker_fontaineTheta_eq_span_xi hε))
          (isUnit_algebraMap_mapMonoidHom_period hε) σ y) =
      BCrisAwayPeriod.mapMonoidHom (ker_fontaineTheta_eq_span_xi hε)
        (isUnit_algebraMap_galoisAction_bCrisPlusPeriod hε) σ
        (frobeniusToBCrisAway p ε (bCrisPlusPeriod p ε)
          (isUnit_algebraMap_frobenius_bCrisPlusPeriod p ε) y) := by
  refine RingHom.congr_fun
    (f := (frobeniusToBCrisAway p ε (bCrisPlusPeriod p ε)
        (isUnit_algebraMap_frobenius_bCrisPlusPeriod p ε)).comp
      (BMaxAwayPeriod.mapMonoidHom (smul_xi_mem_span_pair (ker_fontaineTheta_eq_span_xi hε))
        (isUnit_algebraMap_mapMonoidHom_period hε) σ))
    (g := (BCrisAwayPeriod.mapMonoidHom (ker_fontaineTheta_eq_span_xi hε)
        (isUnit_algebraMap_galoisAction_bCrisPlusPeriod hε) σ).comp
      (frobeniusToBCrisAway p ε (bCrisPlusPeriod p ε)
        (isUnit_algebraMap_frobenius_bCrisPlusPeriod p ε))) ?_ y
  exact IsLocalization.ringHom_ext (Submonoid.powers (toBMaxPlus p ε (bCrisPlusPeriod p ε)))
    (RingHom.ext fun z ↦ by
      simp [frobeniusToBCrisPlus_mapMonoidHom (ker_fontaineTheta_eq_span_xi hε)])

section Comparison

variable {Γ : Type*} [Monoid Γ] (j : Γ →* (PadicAlgCl p ≃ₐ[K] PadicAlgCl p)) {V : Type*}
  [AddCommGroup V] [Module ℚ_[p] V]

/-- Surjectivity half of the maximal-period criterion: for a `ℚ_p`-linear action of `Γ` on `V`
and the actions on the period rings through `j`, the comparison map of `B⁺_cris[1/t]` is
surjective if and only if the comparison map of `B_max` is. -/
theorem periodComparison_bCrisAwayPeriod_surjective_iff (ρ : Representation ℚ_[p] Γ V) :
    letI := BCrisAwayPeriod.mulSemiringActionComp (ker_fontaineTheta_eq_span_xi hε)
      (isUnit_algebraMap_galoisAction_bCrisPlusPeriod hε) j
    haveI := BCrisAwayPeriod.smulCommClass_mulSemiringActionComp (ker_fontaineTheta_eq_span_xi hε)
      (isUnit_algebraMap_galoisAction_bCrisPlusPeriod hε) j
    letI := BMaxAwayPeriod.mulSemiringActionComp
      (smul_xi_mem_span_pair (ker_fontaineTheta_eq_span_xi hε))
      (isUnit_algebraMap_mapMonoidHom_period hε) j
    haveI := BMaxAwayPeriod.smulCommClass_mulSemiringActionComp_padic
      (smul_xi_mem_span_pair (ker_fontaineTheta_eq_span_xi hε))
      (isUnit_algebraMap_mapMonoidHom_period hε) j
    Function.Surjective (ρ.periodComparison (BCrisAwayPeriod p ε) ℚ_[p]) ↔
      Function.Surjective (ρ.periodComparison (BMaxAwayPeriod p ε) ℚ_[p]) := by
  let := BCrisAwayPeriod.mulSemiringActionComp (ker_fontaineTheta_eq_span_xi hε)
    (isUnit_algebraMap_galoisAction_bCrisPlusPeriod hε) j
  have := BCrisAwayPeriod.smulCommClass_mulSemiringActionComp (ker_fontaineTheta_eq_span_xi hε)
    (isUnit_algebraMap_galoisAction_bCrisPlusPeriod hε) j
  let := BMaxAwayPeriod.mulSemiringActionComp
    (smul_xi_mem_span_pair (ker_fontaineTheta_eq_span_xi hε))
    (isUnit_algebraMap_mapMonoidHom_period hε) j
  have := BMaxAwayPeriod.smulCommClass_mulSemiringActionComp_padic
    (smul_xi_mem_span_pair (ker_fontaineTheta_eq_span_xi hε))
    (isUnit_algebraMap_mapMonoidHom_period hε) j
  refine Representation.periodComparison_surjective_iff_of_algHom ρ (toBMaxAwayPeriod p ε)
    (fun γ b ↦ ?_) ℚ_[p] ℚ_[p] (frobeniusToBCrisAwayPeriod p ε) (fun γ y ↦ ?_)
  · rw [BMaxAwayPeriod.mulSemiringActionComp_smul_def,
      BCrisAwayPeriod.mulSemiringActionComp_smul_def, toBMaxAwayPeriod_apply,
      toBMaxAwayPeriod_apply, awayMap_toBMaxPlus_mapMonoidHom hε]
  · rw [BMaxAwayPeriod.mulSemiringActionComp_smul_def,
      BCrisAwayPeriod.mulSemiringActionComp_smul_def, frobeniusToBCrisAwayPeriod_apply,
      frobeniusToBCrisAwayPeriod_apply, frobeniusToBCrisAway_mapMonoidHom hε]

end Comparison

end TauCeti.PadicComplexInt
