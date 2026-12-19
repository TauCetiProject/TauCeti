/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.FDRep.Continuous
public import TauCeti.RepresentationTheory.LinearCharacter.Basic

/-!
# The continuous representation of a continuous linear character

For a topological monoid `G` over a topological field `k`, a linear character `χ : G →* kˣ` whose
values `g ↦ (χ g : k)` depend continuously on `g` gives a continuous one-dimensional
representation: the matrix coefficients of `FDRep.ofLinearCharacter χ` are multiples of
`g ↦ χ g`. This file records it as an object of `TauCeti.ContFDRep k G`.

## Main definitions

* `TauCeti.ContFDRep.ofLinearCharacter`: the line of a continuous linear character, as a continuous
  representation.

## Main statements

* `TauCeti.ContFDRep.ofLinearCharacter_obj`: its underlying representation is
  `FDRep.ofLinearCharacter χ`.
-/

public section

universe u v

namespace TauCeti

variable {k : Type u} [Field k] [TopologicalSpace k] [ContinuousMul k]
  {G : Type v} [Monoid G] [TopologicalSpace G]

/-- The one-dimensional representation `FDRep.ofLinearCharacter χ` of a continuous linear character
`χ`, as a continuous representation: its only matrix coefficients are multiples of `g ↦ χ g`. -/
noncomputable def ContFDRep.ofLinearCharacter (χ : G →* kˣ) (hχc : Continuous fun g => (χ g : k)) :
    ContFDRep k G :=
  ⟨FDRep.ofLinearCharacter χ, by
    rw [FDRep.ofLinearCharacter_def]
    refine FDRep.isContinuous_iff.mpr fun f v => ?_
    simp only [FDRep.of_ρ', Representation.ofLinearCharacter_apply, ← smul_eq_mul, map_smul]
    exact hχc.smul continuous_const⟩

/-- The underlying representation of `TauCeti.ContFDRep.ofLinearCharacter χ hχc` is
`FDRep.ofLinearCharacter χ`. -/
@[simp]
theorem ContFDRep.ofLinearCharacter_obj (χ : G →* kˣ) (hχc : Continuous fun g => (χ g : k)) :
    (ContFDRep.ofLinearCharacter χ hχc).obj = FDRep.ofLinearCharacter χ :=
  (rfl)

end TauCeti
