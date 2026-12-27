/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Perfectoid.ACris.AwayPeriod.Mu
public import TauCeti.RingTheory.Perfectoid.ACris.BDeRhamPlus

/-!
# The rational period square `A_inf[1/μ] → B_cris → B_dR`

Let `O` be a `p`-adically complete domain with `p ≠ 0`, whose `B_dR⁺ = BDeRhamPlus O p` is a
local ring with maximal ideal the kernel of `θ`, and let `ε ∈ O♭` be such that `ξ = xi p ε`
generates the kernel of Fontaine's map `θ : W(O♭) → O`. This holds for the ring of integers of a
complete algebraically closed extension `C` of `ℚ_p` when `ε` is a compatible system of primitive
`p`-power roots of unity. The map `B⁺_cris → B_dR⁺`
(`TauCeti.Perfectoid.BCrisPlus.toBDeRhamPlus`, extending `A_cris → B_dR⁺`) sends the cyclotomic
period `t = log[ε]` of `B⁺_cris` (`TauCeti.Perfectoid.bCrisPlusPeriod`) to the de Rham period
`log[ε]`, which is a unit in `B_dR`, so it extends to `B_cris → B_dR`, where
`B_cris = B⁺_cris[1/t]` (`TauCeti.Perfectoid.BCrisAwayPeriod`). With `μ = [ε] - 1` and the map
`A_inf[1/μ] → B_cris` (`TauCeti.Perfectoid.BCrisAwayPeriod.ofAwayMu`), the composite
`A_inf[1/μ] → B_cris → B_dR` is the canonical map `A_inf → B_dR⁺ → B_dR` with `μ` inverted:
this is the rational square of the coefficient maps of integral `p`-adic Hodge theory.

## Main definitions

* `TauCeti.Perfectoid.BCrisAwayPeriod.toBDeRham`: the map `B_cris → B_dR` extending
  `B⁺_cris → B_dR⁺`.

## Main results

* `TauCeti.Perfectoid.BCrisPlus.isUnit_algebraMap_toBDeRhamPlus_bCrisPlusPeriod`: the image of `t`
  in `B_dR` is a unit.
* `TauCeti.Perfectoid.BCrisAwayPeriod.toBDeRham_algebraMap_bCrisPlusPeriod`: `B_cris → B_dR` sends
  the crystalline period `t` to the de Rham period `log[ε]`.
* `TauCeti.Perfectoid.BCrisAwayPeriod.eq_toBDeRham`: `B_cris → B_dR` is the only ring homomorphism
  extending `B⁺_cris → B_dR⁺`.
* `TauCeti.Perfectoid.BCrisAwayPeriod.toBDeRham_ofAwayMu_algebraMap`,
  `TauCeti.Perfectoid.BCrisAwayPeriod.toBDeRham_comp_ofAwayMu`: the square commutes.

## References

* B. Bhatt, M. Morrow, P. Scholze, *Integral `p`-adic Hodge theory*, Publ. Math. IHÉS 128 (2018),
  §§1.2 and 4.3.
* J.-M. Fontaine, *Le corps des périodes p-adiques*, Astérisque 223 (1994), §§2.3–2.4.
* P. Colmez, *Théorie d'Iwasawa des représentations de de Rham d'un corps local*, Ann. of Math.
  **148** (1998), §III.2: `B_cris = B⁺_cris[1/t]`.
-/

public section

open _root_.WittVector Ideal

open scoped TauCeti.Perfectoid.ACris

namespace TauCeti.Perfectoid

section BDeRham

variable {p : ℕ} [Fact p.Prime] {O : Type*} [CommRing O] [IsDomain O] [Fact ¬IsUnit (p : O)]
  [IsAdicComplete (span {(p : O)}) O] (hp : (p : O) ≠ 0) {ε : PreTilt O p}
  (hker : RingHom.ker (fontaineTheta O p) = span {xi p ε})

local notation "W" => WittVector p (PreTilt O p)

local notation "ι" => BCrisPlus.toBDeRhamPlus (PreTilt.fontaineTheta_xi_eq_zero_of_ker hker)
  (isWeaklyRegular_natCast_xi p ε (PreTilt.isSMulRegular_xi_of_ker hp hker))

variable [IsLocalRing (BDeRhamPlus O p)]
  (hmax : IsLocalRing.maximalIdeal (BDeRhamPlus O p) = RingHom.ker (fontaineThetaBDeRhamPlus O p))

include hp hker hmax

/-- Let `ξ = xi p ε` generate the kernel of `θ` and let `p ≠ 0` in `O`. If `B_dR⁺` is a local ring
whose maximal ideal is the kernel of `θ`, then the image in `B_dR` of the period `t` of `B⁺_cris`
is a unit. -/
theorem BCrisPlus.isUnit_algebraMap_toBDeRhamPlus_bCrisPlusPeriod :
    IsUnit (algebraMap (BDeRhamPlus O p) (BDeRham O p) (ι (bCrisPlusPeriod p ε))) := by
  -- `t ↦ log[ε]`, which is associated to `μ`, and `μ` is a unit of `B_dR`
  have := isAdicComplete_bDeRhamPlus_of_fg O p
    (ker_fontaineThetaInvertP_eq_span O p hker ▸ Submodule.fg_span_singleton _)
  rw [BCrisPlus.toBDeRhamPlus_bCrisPlusPeriod hker]
  exact ((PreTilt.associated_bDeRhamLogarithm_mu ε _).map _).isUnit_iff.mpr
    (PreTilt.isUnit_algebraMap_toBDeRhamPlus_mu hp hker hmax)

namespace BCrisAwayPeriod

/-- **The map `B_cris → B_dR`** that extends `B⁺_cris → B_dR⁺`
(`TauCeti.Perfectoid.BCrisPlus.toBDeRhamPlus`): the period `t` of `B⁺_cris` becomes a unit in
`B_dR`. -/
noncomputable def toBDeRham : BCrisAwayPeriod p ε →+* BDeRham O p :=
  IsLocalization.Away.lift (bCrisPlusPeriod p ε) (g := (algebraMap _ (BDeRham O p)).comp ι)
    (BCrisPlus.isUnit_algebraMap_toBDeRhamPlus_bCrisPlusPeriod hp hker hmax)

/-- The map `B_cris → B_dR` extends `B⁺_cris → B_dR⁺`. -/
@[simp]
theorem toBDeRham_algebraMap (y : BCrisPlus p (xi p ε)) :
    toBDeRham hp hker hmax (algebraMap _ _ y) = algebraMap (BDeRhamPlus O p) _ (ι y) :=
  IsLocalization.Away.lift_eq _ _ y

/-- The map `B_cris → B_dR` is the only ring homomorphism that extends `B⁺_cris → B_dR⁺`. -/
theorem eq_toBDeRham {f : BCrisAwayPeriod p ε →+* BDeRham O p}
    (hf : ∀ y, f (algebraMap (BCrisPlus p (xi p ε)) _ y) = algebraMap (BDeRhamPlus O p) _ (ι y)) :
    f = toBDeRham hp hker hmax :=
  IsLocalization.ringHom_ext (Submonoid.powers (bCrisPlusPeriod p ε))
    (RingHom.ext fun y ↦ by simp [hf])

/-- The map `B_cris → B_dR` sends the crystalline period `t` to the de Rham period `log[ε]`. -/
theorem toBDeRham_algebraMap_bCrisPlusPeriod
    [IsAdicComplete (RingHom.ker (fontaineThetaBDeRhamPlus O p)) (BDeRhamPlus O p)] :
    toBDeRham hp hker hmax (algebraMap _ _ (bCrisPlusPeriod p ε)) =
      algebraMap _ _ (PreTilt.bDeRhamLogarithm ε (PreTilt.untilt_eq_one_of_fontaineTheta_xi_eq_zero
        (PreTilt.fontaineTheta_xi_eq_zero_of_ker hker))) := by
  rw [toBDeRham_algebraMap, BCrisPlus.toBDeRhamPlus_bCrisPlusPeriod hker]

/-- On `A_inf`, the map `B_cris → B_dR` is the canonical map `A_inf → B_dR⁺ → B_dR`. -/
@[simp]
theorem toBDeRham_algebraMap_wittVector (a : W) :
    toBDeRham hp hker hmax (algebraMap W _ a) = algebraMap _ _ (TauCeti.toBDeRhamPlus O p a) := by
  rw [IsScalarTower.algebraMap_apply W (ACris p (xi p ε)) (BCrisAwayPeriod p ε),
    IsScalarTower.algebraMap_apply (ACris p (xi p ε)) (BCrisPlus p (xi p ε)),
    toBDeRham_algebraMap, BCrisPlus.toBDeRhamPlus_algebraMap, ACris.toBDeRhamPlus_algebraMap]

/-- **The rational period square.** The composite `A_inf[1/μ] → B_cris → B_dR` agrees on `A_inf`
with the canonical map `A_inf → B_dR⁺ → B_dR`. -/
theorem toBDeRham_ofAwayMu_algebraMap (a : W) :
    toBDeRham hp hker hmax (ofAwayMu p ε (algebraMap W _ a)) =
      algebraMap _ _ (TauCeti.toBDeRhamPlus O p a) := by
  rw [AlgHom.commutes, toBDeRham_algebraMap_wittVector]

/-- **The rational period square**, as an equality of ring homomorphisms: `A_inf[1/μ] → B_cris →
B_dR` is the canonical map `A_inf → B_dR⁺ → B_dR` with `μ` inverted. -/
theorem toBDeRham_comp_ofAwayMu :
    (toBDeRham hp hker hmax).comp (ofAwayMu p ε : Localization.Away (mu p ε) →+* _) =
      IsLocalization.Away.lift (mu p ε)
        (g := (algebraMap (BDeRhamPlus O p) (BDeRham O p)).comp (TauCeti.toBDeRhamPlus O p))
        (PreTilt.isUnit_algebraMap_toBDeRhamPlus_mu hp hker hmax) :=
  IsLocalization.ringHom_ext (Submonoid.powers (mu p ε)) (RingHom.ext fun a ↦ by
    simp only [RingHom.comp_apply, RingHom.coe_coe, toBDeRham_ofAwayMu_algebraMap,
      IsLocalization.Away.lift_eq])

end BCrisAwayPeriod

end BDeRham

end TauCeti.Perfectoid
