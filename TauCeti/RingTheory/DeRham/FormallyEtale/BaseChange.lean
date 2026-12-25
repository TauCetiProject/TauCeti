/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Etale.Basic
public import Mathlib.RingTheory.Localization.BaseChange
public import TauCeti.RingTheory.DeRham.Pullback
import Mathlib.RingTheory.Etale.Kaehler
import TauCeti.LinearAlgebra.ExteriorPower.Basic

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
    IsBaseChange C (pullbackTowerLinear A B C n) :=
  .of_equiv ((exteriorPower.baseChangeEquiv B Ω[B⁄A] C n).trans
    ((tensorKaehlerEquivOfFormallyEtale A B C).exteriorPower n)) fun ω ↦ by
      have h : (tensorKaehlerEquivOfFormallyEtale A B C).toLinearMap = mapBaseChange A B C :=
        LinearMap.ext fun x ↦ tensorKaehlerEquivOfFormallyEtale_apply A B C x
      rw [LinearEquiv.trans_apply, ← LinearEquiv.coe_toLinearMap,
        LinearEquiv.exteriorPower_toLinearMap, h, pullbackTowerLinear_apply]
      exact exteriorPower_map_mapBaseChange_baseChangeEquiv C ω

/-- **Differential forms commute with localization.** -/
instance isLocalizedModule_pullbackTowerLinear (S : Submonoid B) [IsLocalization S C] (n : ℕ) :
    IsLocalizedModule S (pullbackTowerLinear A B C n) :=
  have := Algebra.FormallyEtale.of_isLocalization (Rₘ := C) S
  (isLocalizedModule_iff_isBaseChange S C _).2 (isBaseChange_pullbackTowerLinear A B C n)

end TauCeti.DeRham
