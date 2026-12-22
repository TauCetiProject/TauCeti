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
`B_max = B⁺_max[1/t]`: every `σ` carries `t` to a unit of `B_max`.

## Main results

* `TauCeti.Perfectoid.toAMax_galoisAction`, `TauCeti.Perfectoid.toBMaxPlus_galoisAction`: the maps
  `A_cris → A_max` and `B⁺_cris → B⁺_max` are equivariant.
* `TauCeti.PadicComplexInt.mapMonoidHom_toAMax_cyclotomicLogarithm`: `σ t = χ(σ) t` in `A_max`.
* `TauCeti.PadicComplexInt.mapMonoidHom_toBMaxPlus_bCrisPlusPeriod`: `σ t = χ(σ) t` in `B⁺_max`.
* `TauCeti.PadicComplexInt.isUnit_algebraMap_mapMonoidHom_period`: every `σ` carries `t` to a unit
  of `B_max`, so `G_K` acts on `B_max` (`TauCeti.Perfectoid.BMaxAwayPeriod.mapMonoidHom`).
* `TauCeti.PadicComplexInt.nontrivial_bMaxAwayPeriod`: `B_max` is not the zero ring.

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

include hε in
/-- `B_max` is not the zero ring. -/
theorem nontrivial_bMaxAwayPeriod : Nontrivial (BMaxAwayPeriod p ε) := by
  have hker := ker_fontaineTheta_eq_span_xi hε
  have h1 : PreTilt.untilt ((_root_.frobeniusEquiv (PreTilt 𝓞_ℂ_[p] p) p).symm ε) ≠ 1 :=
    (hε.isPrimitiveRoot_untilt_iterate_frobeniusEquiv_symm 1).ne_one (by simpa using
      (Fact.out : p.Prime).one_lt)
  have hθ : fontaineTheta 𝓞_ℂ_[p] p (xi p ε) = 0 := by
    rw [← RingHom.mem_ker, hker]
    exact Ideal.mem_span_singleton_self _
  have := nontrivial_of_ne _ _ (toBMaxPlus_cyclotomicLogarithm_ne_zero p ε
    (ε.isSMulRegular_xi_of_untilt_ne_one h1) hθ h1)
  exact (BMaxAwayPeriod.algebraMap_injective p ε hker h1).nontrivial

end PadicComplexInt

end TauCeti
