/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.RingTheory.Perfectoid.BDeRham.CompletionEquiv
public import TauCeti.RingTheory.PowerSeries.Quotient.Linear
import TauCeti.RingTheory.AdicCompletion.Localization.RegularPair
import TauCeti.RingTheory.AdicCompletion.Regular.Pair
import TauCeti.RingTheory.Regular.Pair

/-!
# The separated series ring inside the positive de Rham period ring

For a generator `ξ` of the kernel of Fontaine's `θ` forming a weakly regular pair with `p`,
we embed `A_inf⟦X⟧ / (ξ - pX)` in `B_dR⁺` by sending `X` to `ξ / p`. As for the comparison
for `B_max⁺` in `TauCeti.RingTheory.Perfectoid.AMax.BDeRham.Plus`, we compare completions
using `AlgHom.bDeRhamPlusEquiv`. Here separation is established on the formal series quotient
itself, independently of the comparison.

This is the auxiliary series construction of Fontaine–Ouyang, *Theory of p-adic Galois
representations*, Lemma 6.12, pp. 119–121.
-/

public section

open Ideal WittVector RingTheory.Sequence

namespace PowerSeries.LinearQuotient

variable {R : Type*} [CommRing R] {p : ℕ} [Fact p.Prime] [Fact ¬IsUnit (p : R)]
  [IsAdicComplete (span {(p : R)}) R]

variable {ξ : WittVector p (PreTilt R p)} (hker : RingHom.ker (fontaineTheta R p) = span {ξ})
  (hreg : IsWeaklyRegular (WittVector p (PreTilt R p)) [(p : WittVector p (PreTilt R p)), ξ])

local notation "W" => WittVector p (PreTilt R p)
local notation "S" => LinearQuotient (p : W) ξ
local notation "B" => Localization.Away (algebraMap W S (p : W))
local notation "T" => Ideal.Quotient.mk (span {C ξ - C (p : W) * X}) X

/-- Evaluation of integral series in `ξ / p` in the positive de Rham period ring. -/
noncomputable def toBDeRhamPlus : S →+* BDeRhamPlus R p :=
  let e := (ofAway (p : W) ξ).bDeRhamPlusEquiv
    (TauCeti.ker_fontaineThetaInvertP_eq_span R p hker) (exists_dvd_sub_ofAway _ _)
    (fun _ _ hd ↦ (pow_dvd_ofAway_iff hreg.swap_of_isHausdorff).mp hd)
  e.symm.toRingHom.comp ((algebraMap B _).comp (algebraMap S B))

/-- Evaluation agrees with the canonical map on `A_inf`. -/
@[simp]
theorem toBDeRhamPlus_algebraMap (a : W) :
    toBDeRhamPlus hker hreg (algebraMap W S a) = TauCeti.toBDeRhamPlus R p a := by
  unfold toBDeRhamPlus
  rw [RingHom.comp_apply, RingHom.comp_apply,
    ← IsScalarTower.algebraMap_apply W S B,
    ← (ofAway (p : W) ξ).commutes, TauCeti.toBDeRhamPlus_eq_of]
  exact AlgHom.bDeRhamPlusEquiv_symm_of _ _ _ _ _

/-- The image of the variable is `ξ / p`, expressed without choosing an inverse. -/
theorem p_mul_toBDeRhamPlus_mk_X :
    (p : BDeRhamPlus R p) * toBDeRhamPlus hker hreg T = TauCeti.toBDeRhamPlus R p ξ := by
  rw [← toBDeRhamPlus_algebraMap hker hreg, algebraMap_eq_mul_mk_X, map_mul]
  rw [map_natCast (algebraMap W S), map_natCast (toBDeRhamPlus hker hreg)]

/-- The de Rham filtration pulls back to the powers of the series variable. -/
theorem evalₐ_toBDeRhamPlus_eq_zero_iff (n : ℕ) (x : S) :
    AdicCompletion.evalₐ (RingHom.ker (fontaineThetaInvertP R p)) n
      (toBDeRhamPlus hker hreg x) = 0 ↔ T ^ n ∣ x := by
  rw [← (ofAway (p : W) ξ).evalₐ_bDeRhamPlusEquiv_eq_zero_iff
    (TauCeti.ker_fontaineThetaInvertP_eq_span R p hker) (exists_dvd_sub_ofAway _ _)
    (fun _ _ hd ↦ (pow_dvd_ofAway_iff hreg.swap_of_isHausdorff).mp hd)]
  simp only [toBDeRhamPlus, RingHom.comp_apply, RingEquiv.coe_toRingHom,
    RingEquiv.apply_symm_apply, AlgHom.commutes]
  rw [Ideal.Quotient.algebraMap_eq, Ideal.Quotient.eq_zero_iff_mem,
    span_ofAway_eq_span_mk_X, span_singleton_pow, mem_span_singleton]
  exact (isWeaklyRegular_mk_X_algebraMap (f := C ξ - C (p : W) * X)
    (by simp) hreg.swap_of_isHausdorff).algebraMap_pow_dvd_algebraMap_iff B

/-- Integral series in `ξ / p` embed in `B_dR⁺`. The two injections before the completion
comparison use regularity of `p` in the quotient and separation after inverting `p`. -/
theorem toBDeRhamPlus_injective : Function.Injective (toBDeRhamPlus hker hreg) := by
  have hf : constantCoeff (C ξ - C (p : W) * X) = ξ := by simp
  have hr := (isWeaklyRegular_C_of_constantCoeff hf hreg).isSMulRegular_mk_quotient_span_pow 1
  rw [pow_one] at hr
  have hi : Function.Injective (algebraMap S B) :=
    (IsLocalization.Away.injective_iff_isRegular (algebraMap W S (p : W))).mpr
      (isLeftRegular_iff_isRegular.mp hr)
  have := isHausdorff_ofAway hreg.swap_of_isHausdorff
  intro x y hxy
  apply hi
  apply AdicCompletion.of_injective (span {ofAway (p : W) ξ (algebraMap W _ ξ)}) B
  dsimp only [toBDeRhamPlus, RingHom.comp_apply, RingEquiv.coe_toRingHom] at hxy
  exact RingEquiv.injective _ hxy

end PowerSeries.LinearQuotient
