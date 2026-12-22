/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Perfectoid.AMax.AwayPeriod
public import TauCeti.RingTheory.Perfectoid.AMax.BDeRhamPlus
public import TauCeti.RingTheory.Perfectoid.BDeRham.Logarithm

import TauCeti.RingTheory.AdicCompletion.Algebra
import TauCeti.RingTheory.Perfectoid.AMax.CyclotomicLogarithm
import TauCeti.RingTheory.Perfectoid.AMax.Reduction

/-!
# The map from `B_max` to `B_dR`

Let `A` be a `p`-adically complete domain in which `p` is neither zero nor a unit, such that
Mathlib's `B_dR⁺ = BDeRhamPlus A p` is a discrete valuation ring whose maximal ideal is the kernel
of `θ`, and let `ε ∈ A♭` be such that `ξ = xi p ε` generates the kernel of Fontaine's map
`θ : W(A♭) → A`. This holds for the ring of integers `𝒪_C` of a complete nonarchimedean perfectoid
field `C` of characteristic zero (main's `maximalIdeal_bDeRhamPlus_integer`), and for a `p`-adically
complete valuation subring of an algebraically closed field of characteristic zero, such as
`𝓞_ℂ_[p]` (main's `bDeRhamPlus_isDiscreteValuationRing`). The period `t = log[ε]` of `B⁺_max`
becomes a uniformizer of `B_dR⁺`, so `B⁺_max → B_dR⁺` extends to a map from
`B_max = B⁺_max[1/t]` to `B_dR`. This map is injective, so `B_max` is an integral domain, and
`B_dR = B_max + B_dR⁺`.

## Main definitions

* `TauCeti.Perfectoid.BMaxAwayPeriod.toBDeRham`: the map `B_max → B_dR`.

## Main results

* `TauCeti.Perfectoid.isSMulRegular_xi_of_ker`: `ξ` is regular modulo `p`.
* `TauCeti.Perfectoid.isUnit_toBDeRhamPlus_frobeniusEquiv_symm_mu`: the image of `φ⁻¹([ε] - 1)`
  in `B_dR⁺` is a unit.
* `TauCeti.Perfectoid.BMaxPlus.exists_toBDeRhamPlus_period_eq`: over any `p`-adically complete ring
  `A`, the image of `t` in `B_dR⁺` is `ξ u` with `θ(u) = θ(φ⁻¹([ε] - 1))`.
* `TauCeti.Perfectoid.BMaxPlus.exists_xi_pow_dvd_sub_toBDeRhamPlus`: every element of `B_dR⁺` is
  congruent modulo `ξ ^ n` to the image of an element of `B⁺_max`.
* `TauCeti.Perfectoid.BMaxPlus.associated_toBDeRhamPlus_period_xi`,
  `TauCeti.Perfectoid.BMaxPlus.irreducible_toBDeRhamPlus_period`,
  `TauCeti.Perfectoid.BMaxPlus.isUnit_algebraMap_toBDeRhamPlus_period`: the image of `t` in
  `B_dR⁺` is a unit multiple of `ξ`, a uniformizer, and a unit in `B_dR`.
* `TauCeti.Perfectoid.BMaxAwayPeriod.eq_toBDeRham`,
  `TauCeti.Perfectoid.BMaxAwayPeriod.toBDeRham_injective`: uniqueness and injectivity.
* `TauCeti.Perfectoid.algebraMap_bDeRhamPlus_injective`: the map `B_dR⁺ → B_dR` is injective.
* `TauCeti.Perfectoid.BMaxPlus.isDomain`, `TauCeti.Perfectoid.BMaxAwayPeriod.isDomain`: `B⁺_max` and
  `B_max` are integral domains.
* `TauCeti.Perfectoid.BMaxAwayPeriod.exists_toBDeRham_sub_eq_algebraMap`: every element of `B_dR` is
  the sum of an element of `B_max` and an element of `B_dR⁺`.

## Provenance

Adapted from `New.Period.Bmax.exists_coe_eq_sub` and the map from `New.Period.Bmax` to
`New.Period.BdR` in `src/Lib/PadicHodge/PeriodRings/DeRhamPeriods.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
Copyright 2026 Anthropic, PBC), descending from `grh-lean`, https://github.com/lsernau/grh-lean.
There `B_max` is `B⁺_max[1/μ]` for `μ = [ε] - 1`; here it is `B⁺_max[1/t]`.

## References

* P. Colmez, *Théorie d'Iwasawa des représentations de de Rham d'un corps local*, Ann. of Math.
  **148** (1998), 485–571.
-/

public section

open _root_.WittVector Ideal

namespace TauCeti.Perfectoid

section General

variable (p : ℕ) [Fact p.Prime] {A : Type*} [CommRing A] [Fact ¬IsUnit (p : A)]
  [IsAdicComplete (span {(p : A)}) A] [Algebra ℤ_[p] (WittVector p (PreTilt A p))]
  {ε : PreTilt A p}
  (hξ : IsSMulRegular (WittVector p (PreTilt A p) ⧸ span {(p : WittVector p (PreTilt A p))})
    (xi p ε))
  (hker : RingHom.ker (fontaineTheta A p) = span {xi p ε})

/-- The image in `B_dR⁺` of the period `t = log[ε]` of `B⁺_max` is `ξ u`, where
`θ(u) = θ(φ⁻¹(μ))` for `μ = [ε] - 1`. -/
theorem BMaxPlus.exists_toBDeRhamPlus_period_eq :
    ∃ u, toBDeRhamPlus p hξ hker (toBMaxPlus p ε (bCrisPlusPeriod p ε)) =
        TauCeti.toBDeRhamPlus A p (xi p ε) * u ∧
      fontaineThetaBDeRhamPlus A p u = algebraMap A (Localization.Away (p : A))
        (fontaineTheta A p ((frobeniusEquiv p (PreTilt A p)).symm (mu p ε))) := by
  have hθ : fontaineTheta A p (xi p ε) = 0 := by
    rw [← RingHom.mem_ker, hker]
    exact mem_span_singleton_self _
  obtain ⟨w, hw⟩ := exists_toAMax_cyclotomicLogarithm_eq_xiDivP_mul p ε
  obtain ⟨v, hv⟩ := isUnit_natCast p ε
  have hv' : (p : BMaxPlus p ε) * ↑v⁻¹ = 1 := hv ▸ v.mul_inv
  have hX := congrArg (algebraMap (AMax p ε) (BMaxPlus p ε)) (AMax.natCast_mul_xiDivP p ε)
  rw [map_mul, map_natCast, ← IsScalarTower.algebraMap_apply] at hX
  -- `t = (ξ / p) (p φ⁻¹(μ) + (ξ / p) w) = ξ (φ⁻¹(μ) + (ξ / p) w / p)`
  refine ⟨toBDeRhamPlus p hξ hker (algebraMap _ _ ((frobeniusEquiv p (PreTilt A p)).symm (mu p ε)) +
    algebraMap (AMax p ε) _ (AMax.xiDivP p ε * w) * ↑v⁻¹), ?_, ?_⟩
  · rw [← toBDeRhamPlus_algebraMap p hξ hker, ← map_mul, bCrisPlusPeriod_def, toBMaxPlus_algebraMap,
      hw, ← hX]
    congr 1
    simp only [map_mul, map_add, map_natCast, ← IsScalarTower.algebraMap_apply]
    linear_combination -(algebraMap (AMax p ε) (BMaxPlus p ε) (AMax.xiDivP p ε)) ^ 2 *
      algebraMap (AMax p ε) (BMaxPlus p ε) w * hv'
  · rw [fontaineThetaBDeRhamPlus_toBDeRhamPlus p hξ hker hθ]
    simp

omit [Algebra ℤ_[p] (WittVector p (PreTilt A p))] in
/-- Every element of `B_dR⁺` is congruent modulo `ξ ^ n` to the image of an element of `B⁺_max`. -/
theorem BMaxPlus.exists_xi_pow_dvd_sub_toBDeRhamPlus (n : ℕ) (b : BDeRhamPlus A p) :
    ∃ y, TauCeti.toBDeRhamPlus A p (xi p ε) ^ n ∣ b - toBDeRhamPlus p hξ hker y := by
  have hI := ker_fontaineThetaInvertP_eq_span A p hker
  obtain ⟨x, hx⟩ := AdicCompletion.exists_sub_algebraMap_mem_map_pow
    (I := RingHom.ker (fontaineThetaInvertP A p)) (hI ▸ Submodule.fg_span_singleton _) n b
  have hy : toBDeRhamPlus p hξ hker (ofInvertP p ε x) =
      AdicCompletion.of (RingHom.ker (fontaineThetaInvertP A p)) _ x :=
    (bDeRhamPlusEquiv p hξ hker).injective (by
      rw [bDeRhamPlusEquiv_toBDeRhamPlus, bDeRhamPlusEquiv_of])
  refine ⟨ofInvertP p ε x, ?_⟩
  rw [toBDeRhamPlus_eq_of, hy, ← mem_span_singleton]
  refine Ideal.map_le_iff_le_comap.mpr (fun c hc ↦ ?_) hx
  rw [hI, span_singleton_pow, mem_span_singleton] at hc
  have h := map_dvd (algebraMap _ (AdicCompletion (RingHom.ker (fontaineThetaInvertP A p))
    (Localization.Away (p : WittVector p (PreTilt A p))))) hc
  rw [map_pow, AdicCompletion.algebraMap_apply _ (algebraMap _ _ (xi p ε)),
    Algebra.algebraMap_self, RingHom.id_apply] at h
  exact mem_span_singleton.mpr h

end General

section Domain

variable {p : ℕ} [Fact p.Prime] {A : Type*} [CommRing A] [IsDomain A] [Fact ¬IsUnit (p : A)]
  [IsAdicComplete (span {(p : A)}) A] (hp : (p : A) ≠ 0) {ε : PreTilt A p}
  (hker : RingHom.ker (fontaineTheta A p) = span {xi p ε})

omit [IsDomain A] in
include hp hker in
/-- If `ξ` generates the kernel of `θ : W(A♭) → A` and `p ≠ 0` in `A`, then `ε ^ (1 / p)` does
not untilt to `1`. -/
theorem untilt_frobeniusEquiv_symm_ne_one_of_ker :
    PreTilt.untilt ((_root_.frobeniusEquiv (PreTilt A p) p).symm ε) ≠ 1 := by
  refine PreTilt.untilt_frobeniusEquiv_symm_ne_one hp ?_
  rw [← RingHom.mem_ker, hker]
  exact mem_span_singleton_self _

include hp hker in
/-- If `ξ` generates the kernel of `θ : W(A♭) → A` and `p ≠ 0` in `A`, then `ξ` is regular modulo
`p`. -/
theorem isSMulRegular_xi_of_ker : IsSMulRegular (WittVector p (PreTilt A p) ⧸
    span {(p : WittVector p (PreTilt A p))}) (xi p ε) :=
  ε.isSMulRegular_xi_of_untilt_ne_one (untilt_frobeniusEquiv_symm_ne_one_of_ker hp hker)

variable [IsDomain (BDeRhamPlus A p)] [IsDiscreteValuationRing (BDeRhamPlus A p)]
  (hmax : IsLocalRing.maximalIdeal (BDeRhamPlus A p) = RingHom.ker (fontaineThetaBDeRhamPlus A p))

include hmax hp in
/-- If `ε ^ (1 / p)` does not untilt to `1`, then the image of `φ⁻¹([ε] - 1)` is a unit of
`B_dR⁺`. -/
theorem isUnit_toBDeRhamPlus_frobeniusEquiv_symm_mu
    (hζ : PreTilt.untilt ((_root_.frobeniusEquiv (PreTilt A p) p).symm ε) ≠ 1) :
    IsUnit (TauCeti.toBDeRhamPlus A p
      ((_root_.WittVector.frobeniusEquiv p (PreTilt A p)).symm (mu p ε))) := by
  rw [isUnit_iff_fontaineThetaBDeRhamPlus_ne_zero _ _ hmax,
    TauCeti.fontaineThetaBDeRhamPlus_toBDeRhamPlus]
  have hinj := IsLocalization.injective (Localization.Away (p : A))
    (Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero hp))
  exact fun h ↦ PreTilt.fontaineTheta_frobeniusEquiv_symm_mu_ne_zero ε hζ
    (hinj (by simpa only [map_zero] using h))

omit [IsDiscreteValuationRing (BDeRhamPlus A p)] in
include hp hker in
/-- `B⁺_max` is an integral domain. -/
theorem BMaxPlus.isDomain : IsDomain (BMaxPlus p ε) :=
  (toBDeRhamPlus_injective p (isSMulRegular_xi_of_ker hp hker) hker).isDomain _

variable [Algebra ℤ_[p] (WittVector p (PreTilt A p))]

include hp hker hmax

local notation "ι" => BMaxPlus.toBDeRhamPlus p (isSMulRegular_xi_of_ker hp hker) hker

/-- The image in `B_dR⁺` of the period `t` of `B⁺_max` is a unit multiple of `ξ`. -/
theorem BMaxPlus.associated_toBDeRhamPlus_period_xi :
    Associated (ι (toBMaxPlus p ε (bCrisPlusPeriod p ε)))
      (TauCeti.toBDeRhamPlus A p (xi p ε)) := by
  obtain ⟨u, hu, hθ⟩ := exists_toBDeRhamPlus_period_eq p (isSMulRegular_xi_of_ker hp hker) hker
  have hunit := isUnit_toBDeRhamPlus_frobeniusEquiv_symm_mu hp hmax
    (untilt_frobeniusEquiv_symm_ne_one_of_ker hp hker)
  rw [isUnit_iff_fontaineThetaBDeRhamPlus_ne_zero _ _ hmax,
    TauCeti.fontaineThetaBDeRhamPlus_toBDeRhamPlus, ← hθ,
    ← isUnit_iff_fontaineThetaBDeRhamPlus_ne_zero _ _ hmax] at hunit
  exact hu ▸ associated_mul_unit_left _ _ hunit

/-- The image in `B_dR⁺` of the period `t` of `B⁺_max` is a uniformizer. -/
theorem BMaxPlus.irreducible_toBDeRhamPlus_period :
    Irreducible (ι (toBMaxPlus p ε (bCrisPlusPeriod p ε))) := by
  rw [IsDiscreteValuationRing.irreducible_iff_uniformizer, hmax,
    ker_fontaineThetaBDeRhamPlus_eq_span _ _ hker, span_singleton_eq_span_singleton]
  exact (associated_toBDeRhamPlus_period_xi hp hker hmax).symm

/-- The image in `B_dR` of the period `t` of `B⁺_max` is a unit. -/
theorem BMaxPlus.isUnit_algebraMap_toBDeRhamPlus_period :
    IsUnit (algebraMap (BDeRhamPlus A p) (BDeRham A p)
      (ι (toBMaxPlus p ε (bCrisPlusPeriod p ε)))) :=
  ((associated_toBDeRhamPlus_period_xi hp hker hmax).map (algebraMap _ _)).isUnit_iff.mpr
    (TauCeti.isUnit_algebraMap_toBDeRhamPlus _ _ hker)

/-- If some `ξ = xi p ε` generates the kernel of `θ : W(A♭) → A`, then the map `B_dR⁺ → B_dR` is
injective. -/
theorem algebraMap_bDeRhamPlus_injective :
    Function.Injective (algebraMap (BDeRhamPlus A p) (BDeRham A p)) := by
  have hξ₀ : TauCeti.toBDeRhamPlus A p (xi p ε) ≠ 0 :=
    ((BMaxPlus.associated_toBDeRhamPlus_period_xi hp hker hmax).ne_zero_iff).mp
      (BMaxPlus.irreducible_toBDeRhamPlus_period hp hker hmax).ne_zero
  rw [toBDeRhamPlus_eq_of] at hξ₀
  have := isLocalization_away_bDeRham A p (ker_fontaineThetaInvertP_eq_span A p hker)
  exact IsLocalization.injective _ (Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero hξ₀))

namespace BMaxAwayPeriod

/-- The map `B_max → B_dR` that extends `B⁺_max → B_dR⁺`. -/
noncomputable def toBDeRham : BMaxAwayPeriod p ε →+* BDeRham A p :=
  IsLocalization.Away.lift (toBMaxPlus p ε (bCrisPlusPeriod p ε))
    (g := (algebraMap (BDeRhamPlus A p) (BDeRham A p)).comp ι)
    (BMaxPlus.isUnit_algebraMap_toBDeRhamPlus_period hp hker hmax)

/-- The map `B_max → B_dR` extends `B⁺_max → B_dR⁺`. -/
@[simp]
theorem toBDeRham_algebraMap (y : BMaxPlus p ε) :
    toBDeRham hp hker hmax (algebraMap _ _ y) = algebraMap _ _ (ι y) :=
  IsLocalization.Away.lift_eq _ _ _

/-- The map `B_max → B_dR` is the only ring homomorphism that extends `B⁺_max → B_dR⁺`. -/
theorem eq_toBDeRham {f : BMaxAwayPeriod p ε →+* BDeRham A p}
    (hf : ∀ y, f (algebraMap _ _ y) = algebraMap _ _ (ι y)) : f = toBDeRham hp hker hmax :=
  IsLocalization.ringHom_ext (Submonoid.powers (toBMaxPlus p ε (bCrisPlusPeriod p ε)))
    (RingHom.ext fun y ↦ by simp [hf])

/-- The map `B_max → B_dR` is injective. -/
theorem toBDeRham_injective : Function.Injective (toBDeRham hp hker hmax) := by
  refine (IsLocalization.lift_injective_iff _).mpr fun x y ↦ ?_
  rw [(algebraMap_injective p ε hker (untilt_frobeniusEquiv_symm_ne_one_of_ker hp hker)).eq_iff]
  exact ((algebraMap_bDeRhamPlus_injective hp hker hmax).comp (BMaxPlus.toBDeRhamPlus_injective p
    (isSMulRegular_xi_of_ker hp hker) hker)).eq_iff.symm

/-- `B_max` is an integral domain. -/
theorem isDomain : IsDomain (BMaxAwayPeriod p ε) := by
  have := BMaxPlus.isDomain hp hker
  refine IsLocalization.isDomain_localization (Submonoid.powers_le.mpr
    (mem_nonZeroDivisors_of_ne_zero fun h ↦ ?_))
  exact (BMaxPlus.irreducible_toBDeRhamPlus_period hp hker hmax).ne_zero (by rw [h, map_zero])

/-- `B_dR = B_max + B_dR⁺`: every element of `B_dR` differs from the image of an element of `B_max`
by an element of `B_dR⁺`. -/
theorem exists_toBDeRham_sub_eq_algebraMap (β : BDeRham A p) :
    ∃ y z, toBDeRham hp hker hmax y - β = algebraMap (BDeRhamPlus A p) _ z := by
  have : IsLocalization.Away (TauCeti.toBDeRhamPlus A p (xi p ε)) (BDeRham A p) :=
    toBDeRhamPlus_eq_of A p (xi p ε) ▸ isLocalization_away_bDeRham A p
      (ker_fontaineThetaInvertP_eq_span A p hker)
  -- write `β = b / ξ ^ n` and `ξ v = t`, so that `β = v ^ n b / t ^ n`
  obtain ⟨n, b, hb⟩ :=
    IsLocalization.Away.surj (TauCeti.toBDeRhamPlus A p (xi p ε)) β
  obtain ⟨v, hv⟩ := (BMaxPlus.associated_toBDeRhamPlus_period_xi hp hker hmax).symm
  obtain ⟨y, z, hz⟩ := BMaxPlus.exists_xi_pow_dvd_sub_toBDeRhamPlus p
    (isSMulRegular_xi_of_ker hp hker) hker n (b * v ^ n)
  -- `t` is a unit of `B_max`, with inverse `s`
  obtain ⟨s, hs⟩ := isUnit_iff_exists_inv.mp (IsLocalization.Away.algebraMap_isUnit
    (S := BMaxAwayPeriod p ε) (toBMaxPlus p ε (bCrisPlusPeriod p ε)))
  have hs' := congrArg (toBDeRham hp hker hmax) hs
  rw [map_mul, toBDeRham_algebraMap, ← hv, map_one, map_mul] at hs'
  have hsn := congrArg (· ^ n) hs'
  have hz' := congrArg (algebraMap (BDeRhamPlus A p) (BDeRham A p)) hz
  refine ⟨algebraMap _ _ y * s ^ n, -(z * (↑v⁻¹ : BDeRhamPlus A p) ^ n), ?_⟩
  have hvn := congrArg (fun x ↦ algebraMap (BDeRhamPlus A p) (BDeRham A p) (x ^ n))
    v.mul_inv
  simp only [map_mul, map_pow, map_sub, map_neg, map_one, mul_pow, one_pow, toBDeRham_algebraMap]
    at hb hz' hsn hvn ⊢
  linear_combination (-toBDeRham hp hker hmax s ^ n) * hz' -
    toBDeRham hp hker hmax s ^ n * algebraMap (BDeRhamPlus A p) _ v ^ n * hb +
    (β - algebraMap _ _ z * algebraMap (BDeRhamPlus A p) _ ↑v⁻¹ ^ n) * hsn +
    algebraMap _ _ z * toBDeRham hp hker hmax s ^ n *
      algebraMap _ _ (TauCeti.toBDeRhamPlus A p (xi p ε)) ^ n * hvn

end BMaxAwayPeriod

end Domain

end TauCeti.Perfectoid
