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
import TauCeti.LinearAlgebra.ExteriorPower.Localization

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
  have h := isBaseChange_of_formallyEtale A B C
  convert h.exteriorPower n using 1
  refine exteriorPower.linearMap_ext (AlternatingMap.ext fun v ↦ ?_)
  simp only [LinearMap.compAlternatingMap_apply, pullbackTowerLinear_apply, pullback_ιMulti,
    LinearMap.comp_apply, TensorProduct.mk_apply, LinearMap.coe_restrictScalars,
    LinearEquiv.coe_toLinearMap, h.exteriorPowerEquiv_tmul_ιMulti, one_smul]
  congr 1
  ext i
  exact mapSemilinear_toAlgHom_apply (v i)

/-- **Differential forms commute with localization.** -/
theorem isLocalizedModule_pullbackTowerLinear (S : Submonoid B) [IsLocalization S C] (n : ℕ) :
    IsLocalizedModule S (pullbackTowerLinear A B C n) :=
  have := Algebra.FormallyEtale.of_isLocalization (Rₘ := C) S
  (isLocalizedModule_iff_isBaseChange S C _).2 (isBaseChange_pullbackTowerLinear A B C n)

end TauCeti.DeRham
