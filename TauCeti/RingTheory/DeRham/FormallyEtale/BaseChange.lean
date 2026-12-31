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
of `Ω[B⁄A]` is needed. The only input is that `C ⊗[B] Ω[B⁄A] → Ω[C⁄A]` is bijective
(`TauCeti.DeRham.isBaseChange_pullbackTowerLinear_of_bijective`).
-/

public section

namespace TauCeti.DeRham

open _root_.KaehlerDifferential _root_.exteriorPower

variable (A B C : Type*) [CommRing A] [CommRing B] [CommRing C] [Algebra A B] [Algebra A C]
  [Algebra B C] [IsScalarTower A B C]

variable {A B C} in
/-- If the comparison `C ⊗[B] Ω[B⁄A] → Ω[C⁄A]` is bijective, pullback `Ωⁿ_(B/A) → Ωⁿ_(C/A)` exhibits
`Ωⁿ_(C/A)` as the base change of `Ωⁿ_(B/A)` along `B → C`, for every `n`. -/
theorem isBaseChange_pullbackTowerLinear_of_bijective
    (h : Function.Bijective (mapBaseChange A B C)) (n : ℕ) :
    IsBaseChange C (pullbackTowerLinear A B C n) := by
  refine IsBaseChange.of_equiv ((exteriorPower.baseChangeEquiv B Ω[B⁄A] C n).trans
    ((LinearEquiv.ofBijective _ h).exteriorPower n)) fun ω ↦ ?_
  have h' : (LinearEquiv.ofBijective _ h).toLinearMap = mapBaseChange A B C :=
    LinearMap.ext fun x ↦ LinearEquiv.ofBijective_apply _ x
  rw [LinearEquiv.trans_apply, pullbackTowerLinear_apply,
    ← exteriorPower_map_mapBaseChange_baseChangeEquiv C ω, ← LinearEquiv.coe_toLinearMap,
    LinearEquiv.exteriorPower_toLinearMap, h']

/-- **Differential forms along a formally étale algebra**: pullback `Ωⁿ_(B/A) → Ωⁿ_(C/A)` exhibits
`Ωⁿ_(C/A)` as the base change of `Ωⁿ_(B/A)` along `B → C`. -/
theorem isBaseChange_pullbackTowerLinear [Algebra.FormallyEtale B C] (n : ℕ) :
    IsBaseChange C (pullbackTowerLinear A B C n) :=
  isBaseChange_pullbackTowerLinear_of_bijective (by
    rw [← funext (tensorKaehlerEquivOfFormallyEtale_apply A B C)]
    exact (tensorKaehlerEquivOfFormallyEtale A B C).bijective) n

/-- **Differential forms commute with localization.** -/
instance isLocalizedModule_pullbackTowerLinear (S : Submonoid B) [IsLocalization S C] (n : ℕ) :
    IsLocalizedModule S (pullbackTowerLinear A B C n) :=
  have := Algebra.FormallyEtale.of_isLocalization (Rₘ := C) S
  (isLocalizedModule_iff_isBaseChange S C _).2 (isBaseChange_pullbackTowerLinear A B C n)

end TauCeti.DeRham
