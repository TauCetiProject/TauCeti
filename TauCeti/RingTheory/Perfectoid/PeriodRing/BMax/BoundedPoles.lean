/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Perfectoid.Cyclotomic.Period.PadicComplex
public import TauCeti.RingTheory.Perfectoid.PeriodRing.BDeRham.Basic

import TauCeti.NumberTheory.Padics.FractionField
import TauCeti.NumberTheory.Padics.RingHoms
import TauCeti.RingTheory.Localization.Away.FiltrationDescent
import TauCeti.RingTheory.Perfectoid.Cyclotomic.Specialization.Kernel
import TauCeti.RingTheory.Perfectoid.PeriodRing.FrobeniusEquation
import TauCeti.RingTheory.Perfectoid.PeriodRing.Theta
import TauCeti.RingTheory.WittVector.PadicConstants

/-!
# Bounded poles and Frobenius-fixed elements of `B_max`

Let `B_max` be the period ring `TauCeti.Perfectoid.BMax p 𝓞_ℂ_[p]` of the ring of integers of
`ℂ_p`, with its Frobenius `φ`, its injective map `ι : B_max → B_dR` and the Hodge filtration
`Filⁿ = tⁿ B_dR⁺` defined by any generator `t` of the kernel of `θ` on `B_dR⁺`. Recall that
`B_max = B⁺_max[1/μ]` with `μ = [ε] - 1`.

## Main results

* `TauCeti.PadicComplexInt.algebraMap_mu_dvd_of_forall_theta_iterate_frobenius_eq_zero`: `μ`
  divides every element of `B⁺_max` killed by `θ ∘ φⁿ` for all `n ≥ 0`.
* `TauCeti.PadicComplexInt.exists_algebraMap_eq_pow_mul_of_forall_toBDeRham_iterate_mem`:
  *bounded poles*. If `y ∈ B_max`, `a ≥ 0` and `ι(φⁿ y) ∈ Fil^{-a}` for every `n ≥ 0`, then
  `ν ^ a y ∈ B⁺_max` for every `ν ∈ A_inf` divisible by `μ`.
* `TauCeti.PadicComplexInt.exists_algebraMap_eq_of_frobenius_eq_of_toBDeRham_eq_algebraMap`:
  an element `y ∈ B_max` with `φ y = y` and `ι y ∈ B_dR⁺` lies in `ℚ_p`.

## Implementation notes

Bounded poles is the abstract statement
`IsLocalization.Away.exists_algebraMap_eq_pow_smul_of_mem_filtration` for `B⁺_max → B_max → B_dR`
and the filtration restricted to `B⁺_max`; its divisibility hypothesis is that `μ` divides every
element of `B⁺_max` killed by all `θ ∘ φⁿ`, which holds over `𝓞_ℂ_[p]`. For the second statement,
`IsLocalization.Away.exists_algebraMap_eq_and_fixed_of_mem_filtration` gives a Frobenius-fixed
`c ∈ B⁺_max` with image `y`. Some `p ^ m c`
lies in `A_max`, contraction puts `p ^ (m + 1) c` in `A_inf`, and the Frobenius-fixed elements of
`A_inf` are the `p`-adic integers.

## Provenance

Specialises `TauCeti/RingTheory/Localization/Away/FiltrationDescent.lean` to `B_max` over
`𝓞_ℂ_[p]`; adapted from `grh-lean` (https://github.com/lsernau/grh-lean at commit
`72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC), file
`src/Lib/PadicHodge/Crystalline/FixedRatios.lean` (`New.Period.pow_smul_mem_range_BPlus` and
`New.Period.Bmax.exists_padic_eq_of_frobEnd_fixed`).
-/

public section

open _root_.WittVector Ideal

open scoped TauCeti.Perfectoid.ACris

namespace TauCeti.PadicComplexInt

open Perfectoid

variable {p : ℕ} [Fact p.Prime]

local notation "O" => 𝓞_ℂ_[p]
local notation "W" => WittVector p (PreTilt 𝓞_ℂ_[p] p)
local notation "B₀" => BMaxPlus p 𝓞_ℂ_[p]
local notation "B" => BMax p 𝓞_ℂ_[p]
local notation "D₀" => BDeRhamPlus 𝓞_ℂ_[p] p
local notation "D" => BDeRham 𝓞_ℂ_[p] p
local notation "ι" => BMax.toBDeRham p (exists_ker_fontaineTheta_eq_span p)
local notation "φ" => BMax.frobenius p 𝓞_ℂ_[p]

/-- Over `𝓞_ℂ_[p]`, `μ = [ε] - 1` divides every element of `B⁺_max` killed by `θ ∘ φⁿ` for all
`n ≥ 0`. -/
theorem algebraMap_mu_dvd_of_forall_theta_iterate_frobenius_eq_zero {ε : PreTilt O p}
    (hε : ε.IsPrimitiveRootSystem) (hp : IsSMulRegular O (p : O)) {c : B₀}
    (hc : ∀ n : ℕ, BMaxPlus.theta p hp ((BMaxPlus.frobenius p O)^[n] c) = 0) :
    algebraMap W B₀ (mu p ε) ∣ c := by
  have hfr : ⇑(frobeniusEquiv p (PreTilt O p)) = ⇑(WittVector.frobenius (p := p)) :=
    WittVector.frobeniusEquiv_apply p _
  have hker := ker_fontaineTheta_eq_span_xi hε
  exact BMaxPlus.dvd_of_forall_theta_iterate_frobenius_eq_zero p hp hker (s := id)
    (fun b hb ↦ PreTilt.mu_dvd_of_forall_fontaineTheta_iterate_eq_zero_of_forall_exists_dvd_pow
      (fun _ _ ↦ (_root_.PadicComplexInt.integers_normedFieldValuation p)
        |>.exists_dvd_pow_of_not_isUnit) ε hker
      hε.isPrimitiveRoot_untilt_frobeniusEquiv_symm (by simpa only [hfr, id_eq] using hb)) hc

section Descent

/-- `B_dR⁺` as a `B⁺_max`-algebra. -/
private noncomputable abbrev algebraBDeRhamPlus : Algebra B₀ D₀ :=
  (BMaxPlus.toBDeRhamPlus p (exists_ker_fontaineTheta_eq_span p)).toAlgebra

attribute [local instance] algebraBDeRhamPlus

/-- `B_dR` as a `B⁺_max`-algebra, through `B_dR⁺`. -/
private noncomputable abbrev algebraPlusBDeRham : Algebra B₀ D :=
  ((algebraMap D₀ D).comp (algebraMap B₀ D₀)).toAlgebra

/-- `B_dR` as a `B_max`-algebra. -/
private noncomputable abbrev algebraBDeRham : Algebra B D := (ι).toAlgebra

attribute [local instance] algebraPlusBDeRham algebraBDeRham

private theorem isScalarTower_bDeRhamPlus : IsScalarTower B₀ D₀ D :=
  .of_algebraMap_eq fun _ ↦ rfl

private theorem isScalarTower_bDeRham : IsScalarTower B₀ B D := ⟨fun x b d ↦ by
  change ι (x • b) * d = algebraMap D₀ D (BMaxPlus.toBDeRhamPlus p _ x) * (ι b * d)
  rw [Algebra.smul_def, map_mul, BMax.toBDeRham_algebraMap, mul_assoc]⟩

attribute [local instance] isScalarTower_bDeRhamPlus isScalarTower_bDeRham

/-- The inputs of the filtration descent for `B⁺_max → B_max → B_dR`: every `φⁿ μ` lies in `Fil¹`,
and `μ` divides every `c ∈ B⁺_max` whose iterates `φⁿ c` all lie in `Fil¹`. -/
private theorem forall_iterate_mu_mem_bDeRhamFil_one_and_mu_dvd {ε : PreTilt O p}
    (hε : ε.IsPrimitiveRootSystem) {t : D₀} (ht : IsUnit (algebraMap D₀ D t))
    (htker : RingHom.ker (fontaineThetaBDeRhamPlus O p) = span {t}) :
    (∀ n : ℕ, algebraMap B₀ D ((BMaxPlus.frobenius p O)^[n] (algebraMap W B₀ (mu p ε))) ∈
      bDeRhamFil ht 1) ∧
    ∀ c : B₀, (∀ n : ℕ, algebraMap B₀ D ((BMaxPlus.frobenius p O)^[n] c) ∈ bDeRhamFil ht 1) →
      algebraMap W B₀ (mu p ε) ∣ c := by
  have hp : IsSMulRegular O (p : O) := IsSMulRegular.of_ne_zero (NeZero.ne _)
  have hfil (c : B₀) : algebraMap B₀ D c ∈ bDeRhamFil ht 1 ↔ BMaxPlus.theta p hp c = 0 :=
    BMaxPlus.algebraMap_toBDeRhamPlus_mem_bDeRhamFil_one_iff_theta_eq_zero p _ hp ht htker c
  have hfr : ⇑(frobeniusEquiv p (PreTilt O p)) = ⇑(WittVector.frobenius (p := p)) :=
    WittVector.frobeniusEquiv_apply p _
  refine ⟨fun n ↦ (hfil _).mpr ?_, fun c hc ↦
    algebraMap_mu_dvd_of_forall_theta_iterate_frobenius_eq_zero hε hp fun n ↦ (hfil _).mp (hc n)⟩
  rw [BMaxPlus.iterate_frobenius_algebraMap_wittVector, BMaxPlus.theta_algebraMap_wittVector,
    ← hfr, PreTilt.fontaineTheta_iterate_frobeniusEquiv_mu_eq_zero ε hε.untilt_eq_one, map_zero]

/-- **Bounded poles.** Let `t` generate the kernel of `θ` on `B_dR⁺`. If `y ∈ B_max` and the image
of `φⁿ(y)` in `B_dR` lies in `Fil^{-a} = t ^ (-a) B_dR⁺` for every `n ≥ 0`, then `ν ^ a y ∈ B⁺_max`
for every `ν ∈ A_inf` divisible by `μ = [ε] - 1`. -/
theorem exists_algebraMap_eq_pow_mul_of_forall_toBDeRham_iterate_mem {ε : PreTilt O p}
    (hε : ε.IsPrimitiveRootSystem) {t : D₀} (ht : IsUnit (algebraMap D₀ D t))
    (htker : RingHom.ker (fontaineThetaBDeRhamPlus O p) = span {t}) {ν : W} (hν : mu p ε ∣ ν)
    {a : ℕ} {y : B} (hy : ∀ n : ℕ, ι (φ^[n] y) ∈ bDeRhamFil ht (-(a : ℤ))) :
    ∃ c : B₀, algebraMap B₀ B c = algebraMap W B ν ^ a * y := by
  have := BMax.isLocalization_away_mu p isPrincipal_ker_fontaineTheta hε
  obtain ⟨hμ, hdvd⟩ := forall_iterate_mu_mem_bDeRhamFil_one_and_mu_dvd hε ht htker
  obtain ⟨c, hc⟩ := IsLocalization.Away.exists_algebraMap_eq_pow_smul_of_mem_filtration
    (K := D) (φR := (BMaxPlus.frobenius p O : B₀ →+* B₀)) (φS := (φ : B →+* B))
    (F := fun n ↦ (bDeRhamFil ht n).restrictScalars B₀) (BMax.frobenius_algebraMap p)
    (fun _ _ _ hx _ hz ↦ mul_mem_bDeRhamFil ht hx hz) hμ hdvd (map_dvd (algebraMap W B₀) hν) hy
  refine ⟨c, hc.trans ?_⟩
  rw [Algebra.smul_def, map_pow, ← IsScalarTower.algebraMap_apply]

/-- **Frobenius-fixed elements of `B_max` in `B_dR⁺`.** An element `y ∈ B_max` with `φ y = y`
whose image in `B_dR` lies in `B_dR⁺` belongs to `ℚ_p`. -/
theorem exists_algebraMap_eq_of_frobenius_eq_of_toBDeRham_eq_algebraMap {y : B} (hfix : φ y = y)
    {z : D₀} (hz : ι y = algebraMap D₀ D z) : ∃ q : ℚ_[p], algebraMap ℚ_[p] B q = y := by
  obtain ⟨ε, hε⟩ := PreTilt.exists_isPrimitiveRootSystem (A := O) (p := p)
  have hker := ker_fontaineTheta_eq_span_xi hε
  have := BMax.isLocalization_away_mu p isPrincipal_ker_fontaineTheta hε
  have ht := isUnit_algebraMap_toBDeRhamPlus O p hker
  obtain ⟨hμ, hdvd⟩ := forall_iterate_mu_mem_bDeRhamFil_one_and_mu_dvd hε ht
    (ker_fontaineThetaBDeRhamPlus_eq_span O p hker)
  -- filtration descent with `F 0 = B_dR⁺` gives a Frobenius-fixed `c ∈ B⁺_max` with image `y`
  obtain ⟨c, rfl, hcfix⟩ := IsLocalization.Away.exists_algebraMap_eq_and_fixed_of_mem_filtration
    (K := D) (φR := (BMaxPlus.frobenius p O : B₀ →+* B₀)) (φS := (φ : B →+* B))
    (F := fun n ↦ (bDeRhamFil ht n).restrictScalars B₀) (BMax.frobenius_algebraMap p)
    (fun _ _ _ hx _ hz ↦ mul_mem_bDeRhamFil ht hx hz) hμ hdvd
    (BMax.algebraMap_injective p isPrincipal_ker_fontaineTheta) hfix
    (by rw [Submodule.restrictScalars_mem, bDeRhamFil_zero]; exact ⟨z, hz.symm⟩)
  replace hcfix : BMaxPlus.frobenius p O c = c := hcfix
  -- `p ^ m c` lies in `A_max`, so contraction puts `p ^ (m + 1) c` in `A_inf`
  obtain ⟨m, x, hx⟩ := IsLocalization.Away.surj (p : AMax p O) c
  obtain ⟨w, hw⟩ := BMaxPlus.exists_algebraMap_eq_natCast_pow_mul_of_frobenius p hker
    (PreTilt.isSMulRegular_xi_of_ker (NeZero.ne _) hker) (n := 0) (u := 1)
    (V := {(p : B₀) ^ m * c}) (by rintro _ rfl; exact ⟨x, by rw [← hx, map_natCast, mul_comm]⟩)
    (by rintro _ rfl; exact ⟨_, rfl, by simp [hcfix]⟩) rfl
  obtain ⟨q, hq⟩ := IsLocalization.Away.exists_algebraMap_eq_of_pow_mul_mem_range_fixed
    (K₀ := ℚ_[p]) (p : ℤ_[p]) (φA := (WittVector.frobenius : W →+* W))
    (φR := (BMaxPlus.frobenius p O : B₀ →+* B₀))
    (BMaxPlus.frobenius_algebraMap_wittVector p) (by simp)
    (BMaxPlus.algebraMap_wittVector_injective p (exists_ker_fontaineTheta_eq_span p))
    (fun v hv ↦ by
      obtain ⟨b, rfl⟩ := TauCeti.WittVector.frobenius_eq_self_iff.mp hv
      exact ⟨b, by rw [PadicInt.ringHom_eq_of_isHausdorff (algebraMap ℤ_[p] W)]⟩)
    hcfix (m := m + 1) (a := w) (by rw [hw, map_natCast]; ring)
  exact ⟨q, by rw [IsScalarTower.algebraMap_apply ℚ_[p] B₀ B, hq]⟩

end Descent

end TauCeti.PadicComplexInt
