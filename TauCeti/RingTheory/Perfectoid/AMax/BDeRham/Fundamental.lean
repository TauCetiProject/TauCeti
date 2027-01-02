/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Perfectoid.AMax.BDeRham.Basic
public import TauCeti.RingTheory.Perfectoid.AMax.Frobenius.Equation

import TauCeti.RingTheory.Perfectoid.AMax.MuUnit

/-!
# The fundamental period equation on `B_max`

When the tilt is absolutely integrally closed, the Frobenius difference `φ - 1` on `B_max`
is surjective even on elements mapping into `B_dR⁺`. Consequently one can prescribe both a
Frobenius difference and a principal part in `B_dR / B_dR⁺`.

The denominator calculation follows `New.Period.Bmax.exists_frobEnd_sub_eq_and_coe_eq` in
`grh/src/Lib/PadicHodge/PeriodRings/DeRhamPeriods.lean` of `grh-lean`
(https://github.com/lsernau/grh-lean at commit `72fead102f663d5c7a407964a13dc0cf9d977207`,
Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

open _root_.WittVector Ideal

namespace TauCeti.Perfectoid.BMaxAwayPeriod

variable {p : ℕ} [Fact p.Prime] {A : Type*} [CommRing A] [IsDomain A] [Fact ¬IsUnit (p : A)]
  [IsAdicComplete (span {(p : A)}) A] [IsLocalRing (BDeRhamPlus A p)]
  [Algebra ℤ_[p] (WittVector p (PreTilt A p))] [IsAbsolutelyIntegrallyClosed (PreTilt A p)]
  (hp : (p : A) ≠ 0) {ε : PreTilt A p}
  (hker : RingHom.ker (fontaineTheta A p) = span {xi p ε})
  (hmax : IsLocalRing.maximalIdeal (BDeRhamPlus A p) =
    RingHom.ker (fontaineThetaBDeRhamPlus A p))

local notation "W" => WittVector p (PreTilt A p)
local notation "B₀" => BMaxPlus p ε
local notation "B" => BMaxAwayPeriod p ε
local notation "D₀" => BDeRhamPlus A p
local notation "D" => BDeRham A p
local notation "φ" => BMaxAwayPeriod.frobenius p ε
local notation "i" => algebraMap W B
local notation "j" => algebraMap B₀ B
local notation "k" => algebraMap D₀ D
local notation "ι" => toBDeRham hp hker hmax
local notation "s" => BMaxPlus.toBDeRhamPlus p (PreTilt.isSMulRegular_xi_of_ker hp hker) hker
local notation "μ" => mu p ε
local notation "ξ" => xi p ε
local notation "τ" => RingEquiv.symm (WittVector.frobeniusEquiv p (PreTilt A p)) μ

omit [IsDomain A] [IsAdicComplete (span {(p : A)}) A] [IsLocalRing D₀] in
/-- After multiplying by a power of `p`, the Frobenius difference is realized using only
powers of `τ` in the denominator of its Witt-vector term. -/
private theorem exists_frobenius_sub_eq_natCast_pow_mul (a : B) :
    IsUnit (i τ) ∧ ∃ (n m : ℕ) (c : W) (d : B₀),
      let y := i c * Ring.inverse (i τ) ^ m - i μ * j d
      φ y - y = (p : B) ^ n * a := by
  obtain ⟨m, b, hb⟩ := IsLocalization.Away.surj (algebraMap W B₀ μ) a
  have hclear : a * i μ ^ m = j b := by
    simpa only [← IsScalarTower.algebraMap_apply] using hb
  obtain ⟨n, c, d, h⟩ := BMaxPlus.exists_natCast_pow_mul_eq_frobenius_sub p ε m b
  have hnum := congrArg j h
  simp only [map_mul, map_pow, map_sub, map_add, map_natCast,
    ← IsScalarTower.algebraMap_apply] at hnum
  have hμ : IsUnit (i μ) := by
    simpa only [← IsScalarTower.algebraMap_apply] using
      IsLocalization.Away.algebraMap_isUnit (S := B) (algebraMap W B₀ μ)
  have hmul : i μ = i ξ * i τ := by
    rw [← map_mul, ← mu_eq_xi_mul_frobeniusEquiv_symm]
  have hτ : IsUnit (i τ) := isUnit_of_mul_isUnit_right (hmul ▸ hμ)
  have hφτ : φ (i τ) = i μ := by
    rw [frobenius_algebraMap_wittVector, ← WittVector.frobeniusEquiv_apply,
      RingEquiv.apply_symm_apply]
  have hφμ : φ (i μ) = i (WittVector.frobenius ξ) * i μ := by
    simpa only [frobenius_algebraMap_wittVector, xiTilde_eq, WittVector.frobeniusEquiv_apply,
      map_mul] using congrArg i (frobeniusEquiv_mu_eq_xiTilde_mul p ε)
  set u := Ring.inverse (i τ) with hu
  have huμ : u * i μ = i ξ := by
    rw [hu, hmul, mul_left_comm, Ring.inverse_mul_cancel _ hτ, mul_one]
  have hφuμ : φ u * i μ = 1 := by
    rw [hu, ← hφτ, ← map_mul, Ring.inverse_mul_cancel _ hτ, map_one]
  have huμm := congrArg (· ^ m) huμ
  have hφuμm := congrArg (· ^ m) hφuμ
  rw [mul_pow] at huμm
  rw [mul_pow, one_pow] at hφuμm
  have hφd : φ (j d) = j (BMaxPlus.frobenius p ε d) :=
    bMaxAwayFrobenius_algebraMap p ε _ _ d
  let y := i c * u ^ m - i μ * j d
  have hy : φ y - y = (p : B) ^ n * a := by
    refine (hμ.pow m).mul_right_cancel ?_
    calc
      _ = i (WittVector.frobenius c) * (φ u ^ m * i μ ^ m) -
            i c * (u ^ m * i μ ^ m) + i μ ^ (m + 1) *
              (j d - i (WittVector.frobenius ξ) * j (BMaxPlus.frobenius p ε d)) := by
        simp only [y, map_sub, map_mul, map_pow, hφμ, hφd,
          frobenius_algebraMap_wittVector, pow_succ]
        ring
      _ = _ := by
        rw [huμm, hφuμm, mul_one]
        linear_combination -hnum - (p : B) ^ n * hclear
  exact ⟨hτ, n, m, c, d, hy⟩

/-- Every Frobenius difference in `B_max` can be realized by an element whose image in `B_dR`
belongs to `B_dR⁺`. -/
theorem exists_frobenius_sub_eq_and_toBDeRham_eq_algebraMap (a : B) :
    ∃ y : B, ∃ z : D₀, φ y - y = a ∧ ι y = k z := by
  obtain ⟨hτ, n, m, c, d, hy⟩ := exists_frobenius_sub_eq_natCast_pow_mul a
  let y := i c * Ring.inverse (i τ) ^ m - i μ * j d
  set q := IsLocalization.Away.invSelf (S := B₀) (p : AMax p ε)
  have hqp : (p : B) * j q = 1 := by
    rw [← map_natCast j p, ← map_natCast (algebraMap (AMax p ε) B₀) p, ← map_mul,
      IsLocalization.Away.mul_invSelf, map_one]
  have hφq : φ (j q) = j q := by
    rw [bMaxAwayFrobenius_algebraMap, BMaxPlus.frobenius_invSelf]
  set τD := TauCeti.toBDeRhamPlus A p τ with hτDdef
  have hτD : IsUnit τD := PreTilt.isUnit_toBDeRhamPlus_frobeniusEquiv_symm_mu ε hp hmax
    (PreTilt.untilt_frobeniusEquiv_symm_ne_one_of_ker hp hker)
  have hiτ : ι (i τ) = k τD := by
    rw [hτDdef, IsScalarTower.algebraMap_apply W B₀ B, toBDeRham_algebraMap,
      BMaxPlus.toBDeRhamPlus_algebraMap]
  have hinv : ι (Ring.inverse (i τ)) = k (Ring.inverse τD) := by
    rw [hτ.map_ringInverse ι, hτD.map_ringInverse k, hiτ]
  refine ⟨y * j q ^ n,
    (TauCeti.toBDeRhamPlus A p c * Ring.inverse τD ^ m -
      TauCeti.toBDeRhamPlus A p μ * s d) * s q ^ n, ?_, ?_⟩
  · calc
      _ = (φ y - y) * j q ^ n := by rw [map_mul, map_pow, hφq, ← sub_mul]
      _ = a * ((p : B) * j q) ^ n := by rw [hy, mul_pow, mul_comm ((p : B) ^ n), mul_assoc]
      _ = a := by rw [hqp, one_pow, mul_one]
  · simp only [y, map_mul, map_pow, map_sub, hinv]
    simp only [IsScalarTower.algebraMap_apply W B₀ B, toBDeRham_algebraMap,
      BMaxPlus.toBDeRhamPlus_algebraMap]

/-- The fundamental period equation allows one to prescribe the Frobenius difference in `B_max`
and the image modulo `B_dR⁺` independently. -/
theorem exists_frobenius_sub_eq_and_toBDeRham_sub_eq_algebraMap (a : B) (β : D) :
    ∃ y : B, ∃ z : D₀, φ y - y = a ∧ ι y - β = k z := by
  obtain ⟨x, b, hb⟩ := exists_toBDeRham_sub_eq_algebraMap hp hker hmax β
  obtain ⟨y, c, hy, hc⟩ := exists_frobenius_sub_eq_and_toBDeRham_eq_algebraMap hp hker hmax
    (a - (φ x - x))
  refine ⟨y + x, c + b, ?_, ?_⟩
  · rw [map_add]
    linear_combination hy
  · simp only [map_add]
    linear_combination hc + hb

end TauCeti.Perfectoid.BMaxAwayPeriod
