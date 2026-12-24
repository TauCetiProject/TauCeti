/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Padics.Complex.PreTilt
public import TauCeti.RingTheory.Perfectoid.ACris.Galois
public import TauCeti.RingTheory.Perfectoid.AMax.ACris
public import TauCeti.RingTheory.Perfectoid.AMax.Action
public import TauCeti.RingTheory.Perfectoid.AMax.AwayPeriod
public import TauCeti.RingTheory.Perfectoid.AMax.MuUnit
public import TauCeti.RingTheory.Perfectoid.Cyclotomic.Logarithm.Galois

/-!
# The Galois action on `A_max` and `B⁺_max`: comparison with `A_cris` and the period

Let `K` be a field between `ℚ_p` and `PadicAlgCl p`, let `G_K = Gal(PadicAlgCl p / K)`, and let `ε`
be a compatible system of primitive `p`-power roots of unity in `𝓞_ℂ_[p]`. The element `ξ` attached
to `ε` generates the kernel of Fontaine's map, so `G_K` acts on `A_max` and `B⁺_max`
(`TauCeti.Perfectoid.AMax.mulSemiringAction`, `TauCeti.Perfectoid.BMaxPlus.mulSemiringAction`).

This file proves that the comparison maps `A_cris → A_max` and `B⁺_cris → B⁺_max` are equivariant
for these actions and the Galois actions `ACris.galoisAction` and `BCrisPlus.galoisAction`. It
deduces the action on the period `t = log[ε]`: every `σ ∈ G_K` multiplies `t` by `χ(σ)`, where `χ`
is the `p`-adic cyclotomic character of `PadicAlgCl p`. Since `χ(σ)` is a unit of `ℤ_p`,
the action of `G_K` preserves the multiples of `t` by units, which is what is needed to extend it to
`B_max = B⁺_max[1/t]`: every `σ` carries `t` to a unit of `B_max`. Together with the Frobenius
rule and the presentation `log[ε] = μ · unit`, this gives `x ∈ A_max`, a unit multiple of `p μ`,
with `φ(x) = p x` and `σ(x) = χ(σ) x` for every `σ ∈ G_K`
(`TauCeti.PadicComplexInt.exists_aMax_period_cyclotomicCharacter`); the proof takes `x = p log[ε]`.

## Main results

* `TauCeti.Perfectoid.toAMax_galoisAction`, `TauCeti.Perfectoid.toBMaxPlus_galoisAction`: the maps
  `A_cris → A_max` and `B⁺_cris → B⁺_max` are equivariant.
* `TauCeti.Perfectoid.frobeniusToACris_mapMonoidHom`,
  `TauCeti.Perfectoid.frobeniusToBCrisPlus_mapMonoidHom`: the Frobenius factorizations
  `A_max → A_cris` and `B⁺_max → B⁺_cris` are equivariant.
* `TauCeti.PadicComplexInt.mapMonoidHom_toAMax_cyclotomicLogarithm`: `σ t = χ(σ) t` in `A_max`.
* `TauCeti.PadicComplexInt.exists_aMax_period_cyclotomicCharacter`: there is `x ∈ A_max`, a unit
  multiple of `p μ`, with `φ(x) = p x` and `σ(x) = χ(σ) x`.
* `TauCeti.PadicComplexInt.mapMonoidHom_toBMaxPlus_bCrisPlusPeriod`: `σ t = χ(σ) t` in `B⁺_max`.
* `TauCeti.PadicComplexInt.galoisAction_bCrisPlusPeriod`: `σ t = χ(σ) t` in `B⁺_cris`.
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

variable {p : ℕ} [Fact p.Prime] {K : Type*} [Field K] [Algebra ℚ_[p] K]
  [Algebra K (PadicAlgCl p)] [IsScalarTower ℚ_[p] K (PadicAlgCl p)] {ε : PreTilt 𝓞_ℂ_[p] p}

namespace Perfectoid

section Comparison

variable (hker : RingHom.ker (fontaineTheta 𝓞_ℂ_[p] p) = Ideal.span {xi p ε})

/-- On the image of `A_cris`, `σ ∈ Gal(PadicAlgCl p / K)` acts on `A_max` through the map of
divided power envelopes induced by its action on `𝓞_ℂ_[p]`. -/
theorem AMax.mapMonoidHom_toAMax [Algebra ℤ_[p] (WittVector p (PreTilt 𝓞_ℂ_[p] p))]
    (σ : PadicAlgCl p ≃ₐ[K] PadicAlgCl p)
    (x : periodPDEnvelopeCompletion p (WittVector p (PreTilt 𝓞_ℂ_[p] p)) (xi p ε)) :
    mapMonoidHom (smul_xi_mem_span_pair hker) σ (toAMax p ε x) =
      toAMax p ε (((WittVector.map (PreTilt.map p (PadicComplexInt.galoisEquiv σ).toRingHom)
        ).mapPeriodPDEnvelope (ACris.dvd_map_generator p hker hker _)
        ).mapPeriodPDEnvelopeCompletion x) := by
  rw [mapMonoidHom_apply, toAMax_mapPeriodPDEnvelopeCompletion]
  simp only [PadicComplexInt.toRingHom_wittVector_eq_map]

/-- The comparison map `A_cris → A_max` is equivariant for `Gal(PadicAlgCl p / K)`. -/
@[simp]
theorem toAMax_galoisAction (σ : PadicAlgCl p ≃ₐ[K] PadicAlgCl p) (x : ACris p (xi p ε)) :
    toAMax p ε (ACris.galoisAction hker σ x) =
      AMax.mapMonoidHom (smul_xi_mem_span_pair hker) σ (toAMax p ε x) := by
  rw [AMax.mapMonoidHom_toAMax hker, ACris.galoisAction_apply,
    PadicComplexInt.toRingHom_eq_galoisEquiv, ACris.map_def]

/-- The comparison map `B⁺_cris → B⁺_max` is equivariant for `Gal(PadicAlgCl p / K)`. -/
@[simp]
theorem toBMaxPlus_galoisAction (σ : PadicAlgCl p ≃ₐ[K] PadicAlgCl p)
    (x : BCrisPlus p (xi p ε)) :
    toBMaxPlus p ε (BCrisPlus.galoisAction hker σ x) =
      BMaxPlus.mapMonoidHom (smul_xi_mem_span_pair hker) σ (toBMaxPlus p ε x) := by
  refine RingHom.congr_fun
    (f := (toBMaxPlus p ε).comp (BCrisPlus.galoisAction hker σ : _ →+* BCrisPlus p (xi p ε)))
    (g := (BMaxPlus.mapMonoidHom (smul_xi_mem_span_pair hker) σ).comp (toBMaxPlus p ε)) ?_ x
  exact IsLocalization.ringHom_ext (Submonoid.powers (p : ACris p (xi p ε)))
    (RingHom.ext fun a ↦ by simp)

/-- The Frobenius factorization `A_max → A_cris` is equivariant for `Gal(PadicAlgCl p / K)`. -/
@[simp]
theorem frobeniusToACris_mapMonoidHom (σ : PadicAlgCl p ≃ₐ[K] PadicAlgCl p) (y : AMax p ε) :
    frobeniusToACris p ε (AMax.mapMonoidHom (smul_xi_mem_span_pair hker) σ y) =
      ACris.galoisAction hker σ (frobeniusToACris p ε y) := by
  have h : (frobeniusToACris p ε).comp (AMax.mapMonoidHom (smul_xi_mem_span_pair hker) σ) =
      (ACris.galoisAction hker σ).toRingHom.comp (frobeniusToACris p ε) := by
    refine AMax.ringHom_ext_of_isSMulRegular (R := ACris p (xi p ε)) p ε
      (periodPDEnvelopeCompletion.isSMulRegular_natCast p _ _) fun a ↦ ?_
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom]
    rw [← (toAMax p ε).commutes a, ← toAMax_galoisAction hker, frobeniusToACris_toAMax,
      frobeniusToACris_toAMax, ACris.galoisAction_wittFrobenius]
  exact RingHom.congr_fun h y

/-- The Frobenius factorization `B⁺_max → B⁺_cris` is equivariant for `Gal(PadicAlgCl p / K)`. -/
@[simp]
theorem frobeniusToBCrisPlus_mapMonoidHom (σ : PadicAlgCl p ≃ₐ[K] PadicAlgCl p)
    (y : BMaxPlus p ε) :
    frobeniusToBCrisPlus p ε (BMaxPlus.mapMonoidHom (smul_xi_mem_span_pair hker) σ y) =
      BCrisPlus.galoisAction hker σ (frobeniusToBCrisPlus p ε y) := by
  refine RingHom.congr_fun
    (f := (frobeniusToBCrisPlus p ε).comp (BMaxPlus.mapMonoidHom (smul_xi_mem_span_pair hker) σ))
    (g := (BCrisPlus.galoisAction hker σ : BCrisPlus p (xi p ε) →+* BCrisPlus p (xi p ε)).comp
      (frobeniusToBCrisPlus p ε)) ?_ y
  exact IsLocalization.ringHom_ext (Submonoid.powers (p : AMax p ε))
    (RingHom.ext fun a ↦ by simp [frobeniusToACris_mapMonoidHom hker])

end Comparison

end Perfectoid

namespace PadicComplexInt

variable [Algebra ℤ_[p] (WittVector p (PreTilt 𝓞_ℂ_[p] p))] (hε : ε.IsPrimitiveRootSystem)

/-- `σ ∈ Gal(PadicAlgCl p / K)` multiplies the period `t = log[ε]` of `A_max` by the cyclotomic
character `χ(σ)`. -/
theorem mapMonoidHom_toAMax_cyclotomicLogarithm (σ : PadicAlgCl p ≃ₐ[K] PadicAlgCl p) :
    AMax.mapMonoidHom (smul_xi_mem_span_pair (ker_fontaineTheta_eq_span_xi hε)) σ
        (toAMax p ε (cyclotomicLogarithm p ε)) =
      algebraMap ℤ_[p] (AMax p ε) (cyclotomicCharacter (PadicAlgCl p) p σ.toRingEquiv).val *
        toAMax p ε (cyclotomicLogarithm p ε) := by
  rw [AMax.mapMonoidHom_toAMax (ker_fontaineTheta_eq_span_xi hε),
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

namespace PadicComplexInt

variable (hε : ε.IsPrimitiveRootSystem)

/-- `σ ∈ Gal(PadicAlgCl p / K)` multiplies the period `t = log[ε]` of `B⁺_cris` by the cyclotomic
character `χ(σ)`. -/
theorem galoisAction_bCrisPlusPeriod (σ : PadicAlgCl p ≃ₐ[K] PadicAlgCl p) :
    BCrisPlus.galoisAction (ker_fontaineTheta_eq_span_xi hε) σ (bCrisPlusPeriod p ε) =
      algebraMap ℤ_[p] (BCrisPlus p (xi p ε))
        (cyclotomicCharacter (PadicAlgCl p) p σ.toRingEquiv).val * bCrisPlusPeriod p ε := by
  rw [bCrisPlusPeriod_def, BCrisPlus.galoisAction_algebraMap, ACris.galoisAction_apply,
    toRingHom_eq_galoisEquiv, ACris.map_def, map_cyclotomicLogarithm_galoisEquiv hε σ, map_mul,
    ← IsScalarTower.algebraMap_apply]

end PadicComplexInt

end TauCeti
