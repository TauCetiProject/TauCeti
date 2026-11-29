/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Semisimple
public import TauCeti.RepresentationTheory.Character.Twist
import TauCeti.RepresentationTheory.Subrepresentation.Semisimple

/-!
# Semisimplicity under a linear character twist

A unit-valued character rescales the operators without changing which subspaces they preserve,
so twisting preserves and reflects semisimplicity. The tensor product of the one-dimensional
character representation with `ρ` has the same semisimplicity criterion, since it is equivalent
to `charTwist χ ρ` via `Representation.tprodEquivCharTwist`.
-/

public section

namespace Representation

variable {k G V : Type*} [Monoid G]

section Field

variable [Field k] [AddCommGroup V] [Module k V]

/-- Twisting by a linear character preserves and reflects semisimplicity. -/
@[simp] theorem isSemisimpleRepresentation_charTwist_iff (χ : G →* kˣ)
    (ρ : Representation k G V) :
    (charTwist χ ρ).IsSemisimpleRepresentation ↔ ρ.IsSemisimpleRepresentation :=
  (subrepresentationCharTwistOrderIso χ ρ).complementedLattice_iff

/-- The twist of a semisimple representation is semisimple. -/
instance isSemisimpleRepresentation_charTwist (χ : G →* kˣ) (ρ : Representation k G V)
    [ρ.IsSemisimpleRepresentation] : (charTwist χ ρ).IsSemisimpleRepresentation :=
  (isSemisimpleRepresentation_charTwist_iff χ ρ).mpr ‹_›

/-- Tensoring with a unit-valued character on the coefficient line preserves and reflects
semisimplicity. -/
@[simp] theorem isSemisimpleRepresentation_ofLinearCharacter_tprod_iff (χ : G →* kˣ)
    (ρ : Representation k G V) :
    ((ofLinearCharacter χ).tprod ρ).IsSemisimpleRepresentation ↔
      ρ.IsSemisimpleRepresentation := by
  let e := tprodEquivCharTwist χ ρ
  rw [← isSemisimpleRepresentation_charTwist_iff χ ρ]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · exact e.toIntertwiningMap.isSemisimpleRepresentation_of_surjective e.surjective
  · exact e.symm.toIntertwiningMap.isSemisimpleRepresentation_of_surjective e.symm.surjective

end Field

end Representation
