/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Perfectoid.AMax.Action
public import TauCeti.RingTheory.Perfectoid.AMax.Galois
public import TauCeti.RingTheory.Perfectoid.AMax.AwayPeriod

import TauCeti.RingTheory.Localization.Action

/-!
# Group actions on `B_max`

Let a monoid `G` act on a perfect ring `S` of characteristic `p`, and let `ε : S` be such that `G`
acts on `B⁺_max` (`TauCeti.Perfectoid.BMaxPlus.mapMonoidHom`). When every `g` carries the period
`t = log[ε]` of `B⁺_max` to a unit of `B_max = B⁺_max[1/t]`, the action extends uniquely to
`B_max`. The extended action is `ℤ_p`-linear and commutes with Frobenius.

The main example is `S = 𝓞_ℂ_[p]♭` with the action of `Gal(PadicAlgCl p / K)`, for `ε` a compatible
system of primitive `p`-power roots of unity: `σ` multiplies `t` by the value `χ(σ)` of the
cyclotomic character.

## Main definitions

* `TauCeti.Perfectoid.BMaxAwayPeriod.mapMonoidHom`: the action on `B_max`, as a monoid homomorphism
  to its ring endomorphisms.
* `TauCeti.Perfectoid.BMaxAwayPeriod.mulSemiringAction`: the same action as a `MulSemiringAction`.

## Main results

* `TauCeti.Perfectoid.BMaxAwayPeriod.smulDistribClass`: the map `B⁺_max → B_max` is equivariant.
* `TauCeti.Perfectoid.BMaxAwayPeriod.smulCommClass_padicInt`: the action is `ℤ_p`-linear.
* `TauCeti.Perfectoid.BMaxAwayPeriod.frobenius_mapMonoidHom`: the action commutes with Frobenius.
* `TauCeti.PadicComplexInt.isUnit_algebraMap_mapMonoidHom_period`: the Galois group carries `t` to
  units of `B_max`.

## Provenance

The action corresponds to `New.Period.actBmax` in
`src/Lib/PadicHodge/PeriodRings/CrystallineRings.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
Copyright 2026 Anthropic, PBC), descending from `grh-lean`, https://github.com/lsernau/grh-lean.

## References

* P. Colmez, *Théorie d'Iwasawa des représentations de de Rham d'un corps local*, Ann. of Math.
  148 (1998), §III.
-/

public section

open _root_.WittVector

namespace TauCeti.Perfectoid.BMaxAwayPeriod

variable {p : ℕ} [Fact p.Prime] {S : Type*} [CommRing S] [CharP S p] [PerfectRing S p]
  [Algebra ℤ_[p] (WittVector p S)] {G : Type*} [Monoid G] [MulSemiringAction G S] {ε : S}
  (hG : ∀ g : G, g • xi p ε ∈ Ideal.span {(p : WittVector p S), xi p ε})
  (ht : ∀ g : G, IsUnit (algebraMap (BMaxPlus p ε) (BMaxAwayPeriod p ε)
    (BMaxPlus.mapMonoidHom hG g (toBMaxPlus p ε (bCrisPlusPeriod p ε)))))

/-- The action of `G` on `B_max = B⁺_max[1/t]` by ring endomorphisms, extending its action on
`B⁺_max`, when every `g` carries `t` to a unit of `B_max`. -/
noncomputable def mapMonoidHom : G →* (BMaxAwayPeriod p ε →+* BMaxAwayPeriod p ε) :=
  letI := BMaxPlus.mulSemiringAction hG
  TauCeti.IsLocalization.localizationRingEnd
    (S := Submonoid.powers (toBMaxPlus p ε (bCrisPlusPeriod p ε))) (BMaxAwayPeriod p ε) <| by
      rintro g ⟨_, n, rfl⟩
      simpa only [BMaxPlus.smul_def, map_pow] using (ht g).pow n

/-- On `B⁺_max` the action on `B_max` is the action on `B⁺_max`. -/
@[simp]
theorem mapMonoidHom_algebraMap (g : G) (x : BMaxPlus p ε) :
    mapMonoidHom hG ht g (algebraMap (BMaxPlus p ε) (BMaxAwayPeriod p ε) x) =
      algebraMap (BMaxPlus p ε) (BMaxAwayPeriod p ε) (BMaxPlus.mapMonoidHom hG g x) := by
  let := BMaxPlus.mulSemiringAction hG
  rw [mapMonoidHom, TauCeti.IsLocalization.localizationRingEnd_algebraMap, BMaxPlus.smul_def]

/-- The action on `B_max` commutes with Frobenius. -/
@[simp]
theorem frobenius_mapMonoidHom (g : G) (x : BMaxAwayPeriod p ε) :
    frobenius p ε (mapMonoidHom hG ht g x) = mapMonoidHom hG ht g (frobenius p ε x) := by
  refine RingHom.congr_fun (f := (frobenius p ε).comp (mapMonoidHom hG ht g))
    (g := (mapMonoidHom hG ht g).comp (frobenius p ε)) ?_ x
  exact IsLocalization.ringHom_ext (Submonoid.powers (toBMaxPlus p ε (bCrisPlusPeriod p ε)))
    (RingHom.ext fun y ↦ by simp)

/-- The action on `B_max` fixes the image of `ℤ_p`. -/
@[simp]
theorem mapMonoidHom_algebraMap_padicInt (g : G) (c : ℤ_[p]) :
    mapMonoidHom hG ht g (algebraMap ℤ_[p] (BMaxAwayPeriod p ε) c) =
      algebraMap ℤ_[p] (BMaxAwayPeriod p ε) c := by
  rw [IsScalarTower.algebraMap_apply ℤ_[p] (BMaxPlus p ε) (BMaxAwayPeriod p ε),
    mapMonoidHom_algebraMap, BMaxPlus.mapMonoidHom_algebraMap_padicInt]

/-- The action of `G` on `B_max` by ring endomorphisms extending its action on `B⁺_max`, when every
`g` carries `t` to a unit of `B_max`. -/
@[instance_reducible]
noncomputable def mulSemiringAction : MulSemiringAction G (BMaxAwayPeriod p ε) :=
  MulSemiringAction.compHom (BMaxAwayPeriod p ε) (mapMonoidHom hG ht)

/-- The action on `B_max` is given by `mapMonoidHom`. -/
theorem smul_def (g : G) (x : BMaxAwayPeriod p ε) :
    letI := mulSemiringAction hG ht
    g • x = mapMonoidHom hG ht g x :=
  (rfl)

/-- The map `B⁺_max → B_max` is equivariant. -/
theorem smulDistribClass :
    letI := BMaxPlus.mulSemiringAction hG
    letI := mulSemiringAction hG ht
    SMulDistribClass G (BMaxPlus p ε) (BMaxAwayPeriod p ε) :=
  letI := BMaxPlus.mulSemiringAction hG
  letI := mulSemiringAction hG ht
  ⟨fun g a x ↦ by
    have h (b : BMaxPlus p ε) (y : BMaxAwayPeriod p ε) : b • y = algebraMap _ _ b * y :=
      Algebra.smul_def b y
    rw [smul_def, smul_def, BMaxPlus.smul_def, h, h, map_mul, mapMonoidHom_algebraMap]⟩

/-- The action on `B_max` is `ℤ_p`-linear. -/
theorem smulCommClass_padicInt :
    letI := mulSemiringAction hG ht
    SMulCommClass G ℤ_[p] (BMaxAwayPeriod p ε) :=
  letI := mulSemiringAction hG ht
  ⟨fun g c x ↦ by
    have h (y : BMaxAwayPeriod p ε) : c • y = algebraMap _ _ c * y := Algebra.smul_def c y
    rw [smul_def, smul_def, h, h, map_mul, mapMonoidHom_algebraMap_padicInt]⟩

end TauCeti.Perfectoid.BMaxAwayPeriod

namespace TauCeti.PadicComplexInt

open TauCeti.Perfectoid

variable {p : ℕ} [Fact p.Prime] {K : Type*} [Field K] [Algebra ℚ_[p] K]
  [Algebra K (PadicAlgCl p)] [IsScalarTower ℚ_[p] K (PadicAlgCl p)]
  [Algebra ℤ_[p] (WittVector p (PreTilt 𝓞_ℂ_[p] p))] {ε : PreTilt 𝓞_ℂ_[p] p}

/-- Every `σ ∈ Gal(PadicAlgCl p / K)` carries the period `t = log[ε]` to a unit of `B_max`, so the
Galois group acts on `B_max` through `BMaxAwayPeriod.mapMonoidHom`. -/
theorem isUnit_algebraMap_mapMonoidHom_period (hε : ε.IsPrimitiveRootSystem)
    (σ : PadicAlgCl p ≃ₐ[K] PadicAlgCl p) :
    IsUnit (algebraMap (BMaxPlus p ε) (BMaxAwayPeriod p ε)
      (BMaxPlus.mapMonoidHom (smul_xi_mem_span_pair (ker_fontaineTheta_eq_span_xi hε)) σ
        (toBMaxPlus p ε (bCrisPlusPeriod p ε)))) := by
  rw [mapMonoidHom_toBMaxPlus_bCrisPlusPeriod hε, map_mul]
  exact (((cyclotomicCharacter (PadicAlgCl p) p σ.toRingEquiv).isUnit.map
    (algebraMap ℤ_[p] (BMaxPlus p ε))).map _).mul (IsLocalization.Away.algebraMap_isUnit _)

end TauCeti.PadicComplexInt
