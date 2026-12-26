/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Perfectoid.ACris.Galois
public import TauCeti.RingTheory.Perfectoid.AMax.ACris
public import TauCeti.RingTheory.Perfectoid.AMax.Action
public import TauCeti.RingTheory.Perfectoid.AMax.AwayPeriod
public import TauCeti.RingTheory.Perfectoid.AMax.MuUnit
public import TauCeti.RingTheory.Perfectoid.Cyclotomic.Logarithm.Galois

/-!
# The Galois action on `A_max` and `B⁺_max`: comparison with `A_cris` and the period

Let `G` be a monoid acting on a `p`-adically complete untilt `O`, and let `ε ∈ O♭` be such that the
element `ξ` attached to `ε` generates the kernel of Fontaine's map. Then `G` acts on `A_max` and
`B⁺_max` (`TauCeti.Perfectoid.AMax.mulSemiringAction`,
`TauCeti.Perfectoid.BMaxPlus.mulSemiringAction`), and this file proves that the comparison maps
`A_cris → A_max` and `B⁺_cris → B⁺_max` and the Frobenius factorizations `A_max → A_cris` and
`B⁺_max → B⁺_cris` are equivariant for these actions and the canonical actions
`ACris.galoisAction` and `BCrisPlus.galoisAction`, as well as their principal presentations
`ACris.Principal.galoisAction` and `BCrisPlus.Principal.galoisAction`.

Let `K` be a field between `ℚ_p` and `PadicAlgCl p`, let `G_K = Gal(PadicAlgCl p / K)`, and let `ε`
be a compatible system of primitive `p`-power roots of unity in `𝓞_ℂ_[p]`. Then `ξ` generates the
kernel of Fontaine's map, and the file deduces the action of `G_K` on the period `t = log[ε]`:
every `σ ∈ G_K` multiplies `t` by `χ(σ)`, where `χ` is the `p`-adic cyclotomic character of
`PadicAlgCl p`. Since `χ(σ)` is a unit of `ℤ_p`,
the action of `G_K` preserves the multiples of `t` by units, which is what is needed to extend it to
`B_max = B⁺_max[1/t]`: every `σ` carries `t` to a unit of `B_max`. Together with the Frobenius
rule and the presentation `log[ε] = μ · unit`, this gives `x ∈ A_max`, a unit multiple of `p μ`,
with `φ(x) = p x` and `σ(x) = χ(σ) x` for every `σ ∈ G_K`
(`TauCeti.PadicComplexInt.exists_aMax_period_cyclotomicCharacter`); the proof takes `x = p log[ε]`.

## Main results

* `ACris.toAMax_galoisAction` and `BCrisPlus.toBMaxPlus_galoisAction` give equivariance of
  the canonical comparisons.
* `frobeniusToACris_mapMonoidHom` and `frobeniusToBCrisPlus_mapMonoidHom` give equivariance
  of the Frobenius factorizations through the canonical carriers.

* `TauCeti.Perfectoid.toAMax_galoisAction`, `TauCeti.Perfectoid.toBMaxPlus_galoisAction`: the maps
  `A_cris → A_max` and `B⁺_cris → B⁺_max` are equivariant.
* `TauCeti.Perfectoid.frobeniusToACrisPrincipal_mapMonoidHom`,
  `TauCeti.Perfectoid.frobeniusToBCrisPlusPrincipal_mapMonoidHom`: the Frobenius factorizations
  `A_max → A_cris` and `B⁺_max → B⁺_cris` are equivariant.
* `TauCeti.PadicComplexInt.mapMonoidHom_toAMax_cyclotomicLogarithm`: `σ t = χ(σ) t` in `A_max`.
* `TauCeti.PadicComplexInt.exists_aMax_period_cyclotomicCharacter`: there is `x ∈ A_max`, a unit
  multiple of `p μ`, with `φ(x) = p x` and `σ(x) = χ(σ) x`.
* `TauCeti.PadicComplexInt.mapMonoidHom_toBMaxPlus_bCrisPlusPeriod`: `σ t = χ(σ) t` in `B⁺_max`.
* `TauCeti.PadicComplexInt.isUnit_algebraMap_mapMonoidHom_period`: every `σ` carries `t` to a unit
  of `B_max`, so `G_K` acts on `B_max` (`TauCeti.Perfectoid.BMaxAwayPeriod.mapMonoidHom`).

## Provenance

The statements correspond to `New.Period.smul_tPeriodAmax` in
`src/Lib/PadicHodge/PeriodRings/DeRhamPeriods.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
Copyright 2026 Anthropic, PBC), descending from `grh-lean`, https://github.com/lsernau/grh-lean.
Here they are deduced from the action on the period of `A_cris`.

## References

* P. Colmez, *Théorie d'Iwasawa des représentations de de Rham d'un corps local*, Ann. of Math.
  148 (1998), §III.
-/

public section

open _root_.WittVector

open scoped TauCeti.Perfectoid.ACris

namespace TauCeti

open Perfectoid

namespace Perfectoid

section Comparison

variable {p : ℕ} [Fact p.Prime] {O : Type*} [CommRing O] [Fact ¬IsUnit (p : O)]
  [IsAdicComplete (Ideal.span {(p : O)}) O] {ε : PreTilt O p} {G : Type*} [Monoid G]
  [MulSemiringAction G O] (hker : RingHom.ker (fontaineTheta O p) = Ideal.span {xi p ε})

/-- On the image of `A_cris`, `g ∈ G` acts on `A_max` through the map of divided power envelopes
induced by its action on `O`. -/
theorem AMax.mapMonoidHom_toAMax [Algebra ℤ_[p] (WittVector p (PreTilt O p))] (g : G)
    (x : periodPDEnvelopeCompletion p (WittVector p (PreTilt O p)) (xi p ε)) :
    mapMonoidHom (smul_xi_mem_span_pair hker) g (toAMax p ε x) =
      toAMax p ε (((WittVector.map (PreTilt.map p (MulSemiringAction.toRingHom G O g))
        ).mapPeriodPDEnvelope (_root_.WittVector.dvd_map_of_ker_fontaineTheta_eq_span p
          (PreTilt.fontaineTheta_xi_eq_zero_of_ker hker) hker _)
        ).mapPeriodPDEnvelopeCompletion x) := by
  rw [mapMonoidHom_apply, toAMax_mapPeriodPDEnvelopeCompletion]
  simp only [PreTilt.toRingHom_wittVector_eq_map]

/-- The comparison map `A_cris → A_max` is equivariant. -/
@[simp]
theorem toAMax_galoisAction (g : G) (x : ACris.Principal p (xi p ε)) :
    toAMax p ε (ACris.Principal.galoisAction hker g x) =
      AMax.mapMonoidHom (smul_xi_mem_span_pair hker) g (toAMax p ε x) := by
  rw [AMax.mapMonoidHom_toAMax hker, ACris.Principal.galoisAction_apply, ACris.Principal.map_def]

/-- The comparison map `B⁺_cris → B⁺_max` is equivariant. -/
@[simp]
theorem toBMaxPlus_galoisAction (g : G) (x : BCrisPlus.Principal p (xi p ε)) :
    toBMaxPlus p ε (BCrisPlus.Principal.galoisAction hker g x) =
      BMaxPlus.mapMonoidHom (smul_xi_mem_span_pair hker) g (toBMaxPlus p ε x) := by
  refine RingHom.congr_fun
    (f := (toBMaxPlus p ε).comp
      (BCrisPlus.Principal.galoisAction hker g : _ →+* BCrisPlus.Principal p (xi p ε)))
    (g := (BMaxPlus.mapMonoidHom (smul_xi_mem_span_pair hker) g).comp (toBMaxPlus p ε)) ?_ x
  exact IsLocalization.ringHom_ext (Submonoid.powers (p : ACris.Principal p (xi p ε)))
    (RingHom.ext fun a ↦ by simp)

/-- The Frobenius factorization `A_max → A_cris` is equivariant. -/
@[simp]
theorem frobeniusToACrisPrincipal_mapMonoidHom (g : G) (y : AMax p ε) :
    frobeniusToACrisPrincipal p ε (AMax.mapMonoidHom (smul_xi_mem_span_pair hker) g y) =
      ACris.Principal.galoisAction hker g (frobeniusToACrisPrincipal p ε y) := by
  have h : (frobeniusToACrisPrincipal p ε).comp (AMax.mapMonoidHom (smul_xi_mem_span_pair hker) g) =
      (ACris.Principal.galoisAction hker g).toRingHom.comp (frobeniusToACrisPrincipal p ε) := by
    refine AMax.ringHom_ext_of_isSMulRegular (R := ACris.Principal p (xi p ε)) p ε
      (periodPDEnvelopeCompletion.isSMulRegular_natCast p _ _) fun a ↦ ?_
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom]
    rw [← (toAMax p ε).commutes a, ← toAMax_galoisAction hker, frobeniusToACrisPrincipal_toAMax,
      frobeniusToACrisPrincipal_toAMax, ACris.Principal.galoisAction_wittFrobenius]
  exact RingHom.congr_fun h y

/-- The Frobenius factorization `B⁺_max → B⁺_cris` is equivariant. -/
@[simp]
theorem frobeniusToBCrisPlusPrincipal_mapMonoidHom (g : G) (y : BMaxPlus p ε) :
    frobeniusToBCrisPlusPrincipal p ε (BMaxPlus.mapMonoidHom (smul_xi_mem_span_pair hker) g y) =
      BCrisPlus.Principal.galoisAction hker g (frobeniusToBCrisPlusPrincipal p ε y) := by
  refine RingHom.congr_fun
    (f := (frobeniusToBCrisPlusPrincipal p ε).comp
      (BMaxPlus.mapMonoidHom (smul_xi_mem_span_pair hker) g))
    (g := (BCrisPlus.Principal.galoisAction hker g : _ →+* BCrisPlus.Principal p (xi p ε)).comp
      (frobeniusToBCrisPlusPrincipal p ε)) ?_ y
  exact IsLocalization.ringHom_ext (Submonoid.powers (p : AMax p ε))
    (RingHom.ext fun a ↦ by simp [frobeniusToACrisPrincipal_mapMonoidHom hker])

/-- The canonical integral comparison is equivariant. -/
@[simp]
theorem ACris.toAMax_galoisAction (g : G) (x : ACris p O) :
    ACris.toAMax p hker (ACris.galoisAction p O g x) =
      AMax.mapMonoidHom (smul_xi_mem_span_pair hker) g (ACris.toAMax p hker x) := by
  rw [ACris.toAMax_def, ACris.presentation_galoisAction, Perfectoid.toAMax_galoisAction,
    ACris.toAMax_def]

/-- The canonical rational comparison is equivariant. -/
@[simp]
theorem BCrisPlus.toBMaxPlus_galoisAction (g : G) (x : BCrisPlus p O) :
    BCrisPlus.toBMaxPlus p hker (BCrisPlus.galoisAction p O g x) =
      BMaxPlus.mapMonoidHom (smul_xi_mem_span_pair hker) g (BCrisPlus.toBMaxPlus p hker x) := by
  rw [BCrisPlus.toBMaxPlus_def, BCrisPlus.presentation_galoisAction,
    Perfectoid.toBMaxPlus_galoisAction, BCrisPlus.toBMaxPlus_def]

/-- The Frobenius factorization through the canonical integral ring is equivariant. -/
@[simp]
theorem frobeniusToACris_mapMonoidHom (g : G) (y : AMax p ε) :
    frobeniusToACris p hker (AMax.mapMonoidHom (smul_xi_mem_span_pair hker) g y) =
      ACris.galoisAction p O g (frobeniusToACris p hker y) := by
  apply (ACris.presentation p hker).injective
  rw [presentation_frobeniusToACris, ACris.presentation_galoisAction,
    presentation_frobeniusToACris, frobeniusToACrisPrincipal_mapMonoidHom hker]

/-- The Frobenius factorization through the canonical rational plus ring is equivariant. -/
@[simp]
theorem frobeniusToBCrisPlus_mapMonoidHom (g : G) (y : BMaxPlus p ε) :
    frobeniusToBCrisPlus p hker (BMaxPlus.mapMonoidHom (smul_xi_mem_span_pair hker) g y) =
      BCrisPlus.galoisAction p O g (frobeniusToBCrisPlus p hker y) := by
  apply (BCrisPlus.presentation p hker).injective
  rw [presentation_frobeniusToBCrisPlus, BCrisPlus.presentation_galoisAction,
    presentation_frobeniusToBCrisPlus, frobeniusToBCrisPlusPrincipal_mapMonoidHom hker]

end Comparison

end Perfectoid

namespace PadicComplexInt

variable {p : ℕ} [Fact p.Prime] {K : Type*} [Field K] [Algebra ℚ_[p] K]
  [Algebra K (PadicAlgCl p)] [IsScalarTower ℚ_[p] K (PadicAlgCl p)] {ε : PreTilt 𝓞_ℂ_[p] p}

variable [Algebra ℤ_[p] (WittVector p (PreTilt 𝓞_ℂ_[p] p))] (hε : ε.IsPrimitiveRootSystem)

/-- `σ ∈ Gal(PadicAlgCl p / K)` multiplies the period `t = log[ε]` of `A_max` by the cyclotomic
character `χ(σ)`. -/
theorem mapMonoidHom_toAMax_cyclotomicLogarithm (σ : PadicAlgCl p ≃ₐ[K] PadicAlgCl p) :
    AMax.mapMonoidHom (smul_xi_mem_span_pair (ker_fontaineTheta_eq_span_xi hε)) σ
        (toAMax p ε (cyclotomicLogarithm p ε)) =
      algebraMap ℤ_[p] (AMax p ε) (cyclotomicCharacter (PadicAlgCl p) p σ.toRingEquiv).val *
        toAMax p ε (cyclotomicLogarithm p ε) := by
  rw [AMax.mapMonoidHom_toAMax (ker_fontaineTheta_eq_span_xi hε), toRingHom_eq_galoisEquiv,
    map_cyclotomicLogarithm_galoisEquiv hε σ, map_mul,
    IsScalarTower.algebraMap_apply ℤ_[p] (WittVector p (PreTilt 𝓞_ℂ_[p] p))
      (periodPDEnvelopeCompletion p _ (xi p ε)), AlgHom.commutes,
    ← IsScalarTower.algebraMap_apply]

/-- There is `x ∈ A_max`, a unit multiple of `p μ`, with `φ(x) = p x` and `σ(x) = χ(σ) x` for
every `σ ∈ Gal(PadicAlgCl p / K)`. -/
theorem exists_aMax_period_cyclotomicCharacter :
    ∃ x : AMax p ε,
      Associated x (p * algebraMap (WittVector p (PreTilt 𝓞_ℂ_[p] p)) (AMax p ε) (mu p ε)) ∧
      AMax.frobenius p ε x = p * x ∧
      ∀ σ : PadicAlgCl p ≃ₐ[K] PadicAlgCl p,
        AMax.mapMonoidHom (smul_xi_mem_span_pair (ker_fontaineTheta_eq_span_xi hε)) σ x =
          algebraMap ℤ_[p] (AMax p ε) (cyclotomicCharacter (PadicAlgCl p) p σ.toRingEquiv).val *
            x := by
  refine ⟨p * toAMax p ε (cyclotomicLogarithm p ε),
    (associated_toAMax_cyclotomicLogarithm_mu p ε).mul_left _, by simp, fun σ ↦ ?_⟩
  rw [map_mul, map_natCast, mapMonoidHom_toAMax_cyclotomicLogarithm hε]
  ring

/-- `σ ∈ Gal(PadicAlgCl p / K)` multiplies the period `t = log[ε]` of `B⁺_max` by the cyclotomic
character `χ(σ)`. -/
theorem mapMonoidHom_toBMaxPlus_bCrisPlusPeriod (σ : PadicAlgCl p ≃ₐ[K] PadicAlgCl p) :
    BMaxPlus.mapMonoidHom (smul_xi_mem_span_pair (ker_fontaineTheta_eq_span_xi hε)) σ
        (toBMaxPlus p ε (bCrisPlusPeriod p ε)) =
      algebraMap ℤ_[p] (BMaxPlus p ε) (cyclotomicCharacter (PadicAlgCl p) p σ.toRingEquiv).val *
        toBMaxPlus p ε (bCrisPlusPeriod p ε) := by
  rw [bCrisPlusPeriod_def, toBMaxPlus_algebraMap, BMaxPlus.mapMonoidHom_algebraMap,
    mapMonoidHom_toAMax_cyclotomicLogarithm hε, map_mul,
    ← IsScalarTower.algebraMap_apply ℤ_[p] (AMax p ε) (BMaxPlus p ε)]

/-- Every `σ ∈ Gal(PadicAlgCl p / K)` carries the period `t = log[ε]` to a unit of `B_max`, so the
Galois group acts on `B_max` through `BMaxAwayPeriod.mapMonoidHom`. -/
theorem isUnit_algebraMap_mapMonoidHom_period (σ : PadicAlgCl p ≃ₐ[K] PadicAlgCl p) :
    IsUnit (algebraMap (BMaxPlus p ε) (BMaxAwayPeriod p ε)
      (BMaxPlus.mapMonoidHom (smul_xi_mem_span_pair (ker_fontaineTheta_eq_span_xi hε)) σ
        (toBMaxPlus p ε (bCrisPlusPeriod p ε)))) := by
  rw [mapMonoidHom_toBMaxPlus_bCrisPlusPeriod hε, map_mul]
  exact (((cyclotomicCharacter (PadicAlgCl p) p σ.toRingEquiv).isUnit.map
    (algebraMap ℤ_[p] (BMaxPlus p ε))).map _).mul (IsLocalization.Away.algebraMap_isUnit _)

end PadicComplexInt

end TauCeti
