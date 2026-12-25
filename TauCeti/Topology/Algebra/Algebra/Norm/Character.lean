/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import TauCeti.RingTheory.Norm.Character
import TauCeti.RepresentationTheory.Continuous.ContinuousRep.Basic
import TauCeti.Topology.Algebra.ContinuousMonoidHom.Basic

/-!
# Complex norm characters

For an algebra whose norm character is continuous, `Continuous.normCharacterComplex` is this
character with its signs read in `ℂˣ`, as a continuous homomorphism. The norm character is
continuous for a finite separable extension of a nonarchimedean local field
(`TauCeti.continuous_normCharacter_of_isSeparable`) and for `ℂ/ℝ`
(`TauCeti.continuous_normCharacter_real_complex`).
-/

public noncomputable section

namespace TauCeti

variable {K L : Type*} [CommRing K] [TopologicalSpace Kˣ] [Ring L] [Algebra K L]

/-- The norm character of a `K`-algebra `L`, with its signs read in `ℂˣ`, if it is continuous.
As for `normCharacter`, the character is trivial if the norm index does not divide two. -/
def _root_.Continuous.normCharacterComplex (h : Continuous (normCharacter K L)) : Kˣ →ₜ* ℂˣ :=
  ContinuousRep.unitsMapCharacter ℂ ⟨normCharacter K L, h⟩

/-- Evaluation of the complex norm character. -/
@[simp]
theorem _root_.Continuous.normCharacterComplex_apply (h : Continuous (normCharacter K L)) (a : Kˣ) :
    h.normCharacterComplex a = Units.map (Int.castRingHom ℂ).toMonoidHom (normCharacter K L a) :=
  Units.ext <| by simp [Continuous.normCharacterComplex]

/-- The complex norm character is the norm character followed by the map of signs into `ℂˣ`. -/
theorem _root_.Continuous.toMonoidHom_normCharacterComplex (h : Continuous (normCharacter K L)) :
    (h.normCharacterComplex : Kˣ →* ℂˣ) =
      (Units.map (Int.castRingHom ℂ).toMonoidHom).comp (normCharacter K L) :=
  MonoidHom.ext fun a ↦ by
    rw [MonoidHom.coe_ofClass, h.normCharacterComplex_apply, MonoidHom.comp_apply]

/-- Reading the signs of the norm character in `ℂˣ` preserves its kernel. -/
@[simp]
theorem _root_.Continuous.ker_normCharacterComplex (h : Continuous (normCharacter K L)) :
    (h.normCharacterComplex : Kˣ →* ℂˣ).ker = (normCharacter K L).ker := by
  rw [h.toMonoidHom_normCharacterComplex]
  exact MonoidHom.ker_comp_of_injective _ _ (Units.map_injective Int.cast_injective)

end TauCeti
