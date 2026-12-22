/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Perfectoid.AMax.ACris
public import TauCeti.RingTheory.Perfectoid.AMax.Action
public import TauCeti.RingTheory.Perfectoid.Cyclotomic.Logarithm.Galois

/-!
# The Galois action on the period of `A_max` and `B⁺_max`

Let `K` be a field between `ℚ_p` and `PadicAlgCl p`, let `G_K = Gal(PadicAlgCl p / K)`, and let `ε`
be a compatible system of primitive `p`-power roots of unity in `𝓞_ℂ_[p]`. The element `ξ` attached
to `ε` generates the kernel of Fontaine's map, so `G_K` acts on `A_max` and `B⁺_max`
(`TauCeti.Perfectoid.AMax.mulSemiringAction`, `TauCeti.Perfectoid.BMaxPlus.mulSemiringAction`).

This file computes the action on the period `t = log[ε]`: every `σ ∈ G_K` multiplies `t` by `χ(σ)`,
where `χ` is the `p`-adic cyclotomic character of `PadicAlgCl p`. Since `χ(σ)` is a unit of `ℤ_p`,
the action of `G_K` preserves the multiples of `t` by units, which is what is needed to extend it to
`B_max = B⁺_max[1/t]`.

## Main results

* `TauCeti.PadicComplexInt.mapMonoidHom_toAMax_cyclotomicLogarithm`: `σ t = χ(σ) t` in `A_max`.
* `TauCeti.PadicComplexInt.mapMonoidHom_toBMaxPlus_bCrisPlusPeriod`: `σ t = χ(σ) t` in `B⁺_max`.

## Provenance

The statements correspond to `New.Period.smul_tPeriodAmax` in
`src/Lib/PadicHodge/PeriodRings/DeRhamPeriods.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0).
Here they are deduced from the action on the period of `A_cris`.

## References

* P. Colmez, *Théorie d'Iwasawa des représentations de de Rham d'un corps local*, Ann. of Math.
  148 (1998), §III.
-/

public section

open _root_.WittVector

namespace TauCeti.PadicComplexInt

open TauCeti.Perfectoid

variable {p : ℕ} [Fact p.Prime] {K : Type*} [Field K] [Algebra ℚ_[p] K]
  [Algebra K (PadicAlgCl p)] [IsScalarTower ℚ_[p] K (PadicAlgCl p)]
  [Algebra ℤ_[p] (WittVector p (PreTilt 𝓞_ℂ_[p] p))] {ε : PreTilt 𝓞_ℂ_[p] p}
  (hε : ε.IsPrimitiveRootSystem)

/-- `σ ∈ Gal(PadicAlgCl p / K)` multiplies the period `t = log[ε]` of `A_max` by the cyclotomic
character `χ(σ)`. -/
theorem mapMonoidHom_toAMax_cyclotomicLogarithm (σ : PadicAlgCl p ≃ₐ[K] PadicAlgCl p) :
    AMax.mapMonoidHom (smul_xi_mem_span_pair (ker_fontaineTheta_eq_span_xi hε)) σ
        (toAMax p ε (cyclotomicLogarithm p ε)) =
      algebraMap ℤ_[p] (AMax p ε) (cyclotomicCharacter (PadicAlgCl p) p σ.toRingEquiv).val *
        toAMax p ε (cyclotomicLogarithm p ε) := by
  have hσ : MulSemiringAction.toRingHom (PadicAlgCl p ≃ₐ[K] PadicAlgCl p)
      (WittVector p (PreTilt 𝓞_ℂ_[p] p)) σ =
        WittVector.map (PreTilt.map p (galoisEquiv σ).toRingHom) := by
    have h : MulSemiringAction.toRingHom (PadicAlgCl p ≃ₐ[K] PadicAlgCl p) 𝓞_ℂ_[p] σ =
        (galoisEquiv σ).toRingHom := RingHom.ext fun x ↦ smul_eq_galoisEquiv σ x
    ext1 x
    rw [MulSemiringAction.toRingHom_apply, WittVector.smul_def, PreTilt.toRingHom_eq_map, h]
  have hker := ker_fontaineTheta_eq_span_xi hε
  rw [AMax.mapMonoidHom_apply]
  simp only [hσ]
  rw [← toAMax_mapPeriodPDEnvelopeCompletion _
      (ACris.dvd_map_generator p hker hker (galoisEquiv σ).toRingHom),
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

end TauCeti.PadicComplexInt
