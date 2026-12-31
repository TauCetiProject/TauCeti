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
# Square integrable functions on `GLₙ(A)` with a central character

Let `A` be a commutative algebra over a field `F`, and let `ω` be a unitary character of `Aˣ` that
is trivial on `Fˣ`. It extends to the unitary character `z γ ↦ ω z` of the group `Z(A) GLₙ(F)` of
products of an invertible scalar matrix over `A` and an invertible matrix over `F`. This file
describes the space `TauCeti.EquivariantL2` of functions on `GLₙ(A)` that transform under this
character and are square integrable on `Z(A) GLₙ(F) \ GLₙ(A)`: its elements are represented
by functions that transform under `ω` for scalar matrices and are invariant under `GLₙ(F)`, and
scalar matrices act on the space by right translation through `ω`.

The main case is that of the adele ring `A` of a global field `F`.

## Main results

* `TauCeti.isEquivariantL2_centerMulRangeCharacter_iff`: the functions that represent the elements
  of the space.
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

/-- A function on `GLₙ(A)` is square integrable modulo `Z(A) GLₙ(F)` with character `z γ ↦ ω z`
exactly when it is strongly measurable, transforms under `ω` for scalar matrices, is invariant under
`GLₙ(F)`, and has square integrable norm on the orbit space. -/
theorem isEquivariantL2_centerMulRangeCharacter_iff {f : GL n A → E} :
    IsEquivariantL2 (centerMulRangeCharacter (n := n) ω hω) ρ f ↔
      StronglyMeasurable f ∧
        (∀ u g, f (GeneralLinearGroup.scalar n u * g) = (ω u : 𝕜) • f g) ∧
        (∀ (γ : GL n F) g, f (map (algebraMap F A) γ * g) = f g) ∧
        MemLp (fun q ↦ ‖f q.out‖) 2 ρ := by
  constructor
  · refine fun hf ↦ ⟨hf.stronglyMeasurable, fun u g ↦ ?_, fun γ g ↦ ?_, hf.memLp_norm⟩
    · simpa only [centerMulRangeCharacter_scalar, Subgroup.smul_def, smul_eq_mul] using
        hf.map_smul ⟨_, scalar_mem_centerMulRange u⟩ g
    · simpa only [centerMulRangeCharacter_map, Subgroup.smul_def, smul_eq_mul,
        OneMemClass.coe_one, one_smul] using hf.map_smul ⟨_, map_mem_centerMulRange γ⟩ g
  · rintro ⟨hf, hfz, hfγ, hf2⟩
    refine ⟨hf, fun ⟨h, hh⟩ g ↦ ?_, hf2⟩
    obtain ⟨u, γ, rfl⟩ := mem_centerMulRange_iff_exists.1 hh
    rw [centerMulRangeCharacter_scalar_mul_map, Subgroup.smul_def, smul_eq_mul, mul_assoc, hfz, hfγ]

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
