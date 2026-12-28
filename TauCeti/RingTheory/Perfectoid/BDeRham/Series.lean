/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.RingTheory.Perfectoid.BDeRham.CompletionEquiv
public import TauCeti.RingTheory.PowerSeries.Quotient.Linear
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

open Ideal PowerSeries WittVector RingTheory.Sequence

namespace TauCeti.PowerSeries.LinearQuotient

variable {R : Type*} [CommRing R] {p : ℕ} [Fact p.Prime] [Fact ¬IsUnit (p : R)]
  [IsAdicComplete (span {(p : R)}) R]

variable {ξ : _root_.WittVector p (PreTilt R p)} (hker : RingHom.ker (fontaineTheta R p) = span {ξ})
  (hreg : IsWeaklyRegular (_root_.WittVector p (PreTilt R p))
    [(p : _root_.WittVector p (PreTilt R p)), ξ])

local notation "W" => _root_.WittVector p (PreTilt R p)
local notation "S" => LinearQuotient (p : W) ξ
local notation "B" => Localization.Away (algebraMap W S (p : W))
local notation "T" => Ideal.Quotient.mk (span {C ξ - C (p : W) * X}) X

/-- Evaluation of integral series in `ξ / p` in the positive de Rham period ring. -/
noncomputable def toBDeRhamPlus : S →+* BDeRhamPlus R p :=
  toAdicCompletion (ker_fontaineThetaInvertP_eq_span R p hker)

/-- Read the value in Mathlib's `BDeRhamPlus` as an element of its defining completion. -/
theorem toBDeRhamPlus_eq_toAdicCompletion (x : S) :
    toBDeRhamPlus hker x =
      toAdicCompletion (ker_fontaineThetaInvertP_eq_span R p hker) x := (rfl)

/-- The de Rham comparison sends an evaluated series to its canonical completion class. -/
@[simp]
theorem bDeRhamPlusEquiv_toBDeRhamPlus (x : S) :
    (ofAway (p : W) ξ).bDeRhamPlusEquiv (ker_fontaineThetaInvertP_eq_span R p hker)
      (exists_dvd_sub_ofAway _ _) (fun _ _ hd ↦ pow_dvd_ofAway_iff.mp hd)
      (toBDeRhamPlus hker x) = AdicCompletion.of _ B (algebraMap S B x) := by
  rw [AlgHom.bDeRhamPlusEquiv_apply, toBDeRhamPlus_eq_toAdicCompletion,
    mapEquivOfSpanSingleton_toAdicCompletion]

/-- Evaluation agrees with the canonical map on `A_inf`. -/
@[simp]
theorem toBDeRhamPlus_algebraMap (a : W) :
    toBDeRhamPlus hker (algebraMap W S a) = TauCeti.toBDeRhamPlus R p a := by
  rw [toBDeRhamPlus_eq_toAdicCompletion, toAdicCompletion_algebraMap, TauCeti.toBDeRhamPlus_eq_of]

/-- The image of the variable is `ξ / p`, expressed without choosing an inverse. -/
theorem p_mul_toBDeRhamPlus_mk_X :
    (p : BDeRhamPlus R p) * toBDeRhamPlus hker T = TauCeti.toBDeRhamPlus R p ξ := by
  rw [← toBDeRhamPlus_algebraMap hker, algebraMap_eq_mul_mk_X, map_mul]
  rw [map_natCast (algebraMap W S), map_natCast (toBDeRhamPlus hker)]

include hreg

/-- The de Rham filtration pulls back to the powers of the series variable. -/
theorem evalₐ_toBDeRhamPlus_eq_zero_iff (n : ℕ) (x : S) :
    AdicCompletion.evalₐ (RingHom.ker (fontaineThetaInvertP R p)) n
      (toBDeRhamPlus hker x) = 0 ↔ T ^ n ∣ x := by
  rw [toBDeRhamPlus_eq_toAdicCompletion]
  exact evalₐ_toAdicCompletion_eq_zero_iff _ hreg.swap_of_isHausdorff n x

/-- Integral series in `ξ / p` embed in `B_dR⁺`. The two injections before the completion
comparison use regularity of `p` in the quotient and separation after inverting `p`. -/
theorem toBDeRhamPlus_injective : Function.Injective (toBDeRhamPlus hker) := by
  have hf : PowerSeries.constantCoeff (C ξ - C (p : W) * X) = ξ := by simp
  have hr := (isWeaklyRegular_C_of_constantCoeff hf hreg).isSMulRegular_mk_quotient_span_pow 1
  rw [pow_one, C_eq_algebraMap (r := (p : W)), Ideal.Quotient.mk_algebraMap] at hr
  have hi : Function.Injective (algebraMap S B) :=
    (IsLocalization.Away.injective_iff_isRegular (algebraMap W S (p : W))).mpr
      (isLeftRegular_iff_isRegular.mp hr)
  have := isHausdorff_ofAway hreg.swap_of_isHausdorff
  intro x y hxy
  apply hi
  apply AdicCompletion.of_injective (span {ofAway (p : W) ξ (algebraMap W _ ξ)}) B
  rw [← bDeRhamPlusEquiv_toBDeRhamPlus hker, ← bDeRhamPlusEquiv_toBDeRhamPlus hker, hxy]

end TauCeti.PowerSeries.LinearQuotient
