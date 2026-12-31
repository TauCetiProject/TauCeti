/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Center.Rational
public import TauCeti.RepresentationTheory.Continuous.Unitary.EquivariantL2.RightTranslation
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Basic

/-!
# Right translation on square integrable functions on `GLₙ(A)` with a central character

Let `A` be a commutative algebra over a field `F`, and let `ω` be a unitary character of `Aˣ` that
is trivial on `Fˣ`. It extends to the unitary character `z γ ↦ ω z` of the group `Z(A) GLₙ(F)` of
products of an invertible scalar matrix over `A` and an invertible matrix over `F`. This file shows
that scalar matrices act through `ω`, by right translation, on the space `TauCeti.EquivariantL2` of
functions on `GLₙ(A)` that transform under this character and are square integrable on
`Z(A) GLₙ(F) \ GLₙ(A)`. The functions that represent its elements are described in
`TauCeti/MeasureTheory/Function/EquivariantL2/GeneralLinearGroup.lean`.

The main case is that of the adele ring `A` of a global field `F`.

## Main results

* `TauCeti.EquivariantL2.rightTranslation_scalar`: scalar matrices act through `ω`.
-/

public section

open Matrix MeasureTheory MulAction Matrix.GeneralLinearGroup

namespace TauCeti

variable {𝕜 F A n E : Type*} [RCLike 𝕜] [Field F] [CommRing A] [Algebra F A] [Fintype n]
  [DecidableEq n] [Nonempty n] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [MeasurableSpace (GL n A)] {ω : Aˣ →* unitary 𝕜}
  (hω : ∀ x : Fˣ, ω (Units.map (algebraMap F A) x) = 1)
  {ρ : Measure (orbitRel.Quotient (centerMulRange n F A) (GL n A))}

/-- **The central character**: a scalar matrix `u` over `A` acts by right translation on the space
of square integrable functions with character `z γ ↦ ω z` as the scalar `ω u`. -/
@[simp]
theorem EquivariantL2.rightTranslation_scalar [MeasurableMul (GL n A)]
    [SMulInvariantMeasure (GL n A)ᵐᵒᵖ (orbitRel.Quotient (centerMulRange n F A) (GL n A)) ρ]
    (u : Aˣ) (v : EquivariantL2 (centerMulRangeCharacter (n := n) ω hω) ρ E) :
    rightTranslation (GL n A) E (centerMulRangeCharacter ω hω) ρ
      (GeneralLinearGroup.scalar n u) v = (ω u : 𝕜) • v := by
  simpa only [centerMulRangeCharacter_scalar] using
    rightTranslation_apply_of_mem_center (ω := centerMulRangeCharacter (n := n) ω hω)
      ⟨_, scalar_mem_centerMulRange u⟩ (scalar_mem_center u) v

end TauCeti
