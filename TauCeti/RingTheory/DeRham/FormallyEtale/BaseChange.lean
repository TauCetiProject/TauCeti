/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Etale.Basic
public import TauCeti.RingTheory.DeRham.Pullback
import Mathlib.RingTheory.Etale.Kaehler

/-!
# Differential forms along a formally étale algebra

For `A → B → C` with `B → C` formally étale, pullback identifies `C ⊗[B] Ωⁿ_(B/A)` with
`Ωⁿ_(C/A)`. In particular differential forms commute with localization. No freeness or finiteness
of `Ω[B⁄A]` is needed.
-/

public section

namespace TauCeti.DeRham

open _root_.KaehlerDifferential _root_.exteriorPower

variable (A B C : Type*) [CommRing A] [CommRing B] [CommRing C] [Algebra A B] [Algebra A C]
  [Algebra B C] [IsScalarTower A B C]

/-- **Differential forms along a formally étale algebra**: pullback `Ωⁿ_(B/A) → Ωⁿ_(C/A)` exhibits
`Ωⁿ_(C/A)` as the base change of `Ωⁿ_(B/A)` along `B → C`. -/
theorem isBaseChange_pullbackTowerLinear [Algebra.FormallyEtale B C] (n : ℕ) :
    IsBaseChange C (pullbackTowerLinear A B C n) := by
  refine IsBaseChange.of_equiv
    ((exteriorPower.baseChangeEquiv B Ω[B⁄A] C n).trans
      ((KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale A B C).exteriorPower n)) fun ω ↦ ?_
  have h : (tensorKaehlerEquivOfFormallyEtale A B C).toLinearMap = mapBaseChange A B C :=
    LinearMap.ext (tensorKaehlerEquivOfFormallyEtale_apply A B C)
  rw [LinearEquiv.trans_apply, pullbackTowerLinear_apply,
    ← exteriorPower_map_mapBaseChange_baseChangeEquiv C ω, ← LinearEquiv.coe_toLinearMap,
    LinearEquiv.exteriorPower_toLinearMap, h]

/-- **Differential forms commute with localization.** -/
instance isLocalizedModule_pullbackTowerLinear (S : Submonoid B) [IsLocalization S C] (n : ℕ) :
    IsLocalizedModule S (pullbackTowerLinear A B C n) :=
  have := Algebra.FormallyEtale.of_isLocalization (Rₘ := C) S
  (isLocalizedModule_iff_isBaseChange S C _).2 (isBaseChange_pullbackTowerLinear A B C n)

open scoped TensorProduct in
/-- For a formally étale `B`-algebra `C`, the base-change isomorphism
`C ⊗[B] Forms A B n ≃ₗ[C] Forms A C n` induced by `isBaseChange_pullbackTowerLinear`. -/
noncomputable def baseChangeEquivOfFormallyEtale [Algebra.FormallyEtale B C] (n : ℕ) :
    C ⊗[B] Forms A B n ≃ₗ[C] Forms A C n :=
  (isBaseChange_pullbackTowerLinear A B C n).equiv

open scoped TensorProduct in
/-- `baseChangeEquivOfFormallyEtale` sends `c ⊗ₜ ω` to `c • pullback _ n ω`. -/
@[simp]
theorem baseChangeEquivOfFormallyEtale_tmul [Algebra.FormallyEtale B C] (n : ℕ) (c : C)
    (ω : Forms A B n) :
    baseChangeEquivOfFormallyEtale A B C n (c ⊗ₜ[B] ω) =
      c • pullback (IsScalarTower.toAlgHom A B C) n ω := by
  rw [baseChangeEquivOfFormallyEtale, IsBaseChange.equiv_tmul, pullbackTowerLinear_apply]

open scoped TensorProduct in
/-- On `1 ⊗ₜ ω`, `baseChangeEquivOfFormallyEtale` is pullback along `B → C`. -/
theorem baseChangeEquivOfFormallyEtale_one_tmul [Algebra.FormallyEtale B C] (n : ℕ)
    (ω : Forms A B n) :
    baseChangeEquivOfFormallyEtale A B C n ((1 : C) ⊗ₜ[B] ω) =
      pullback (IsScalarTower.toAlgHom A B C) n ω := by
  rw [baseChangeEquivOfFormallyEtale_tmul, one_smul]

end TauCeti.DeRham
