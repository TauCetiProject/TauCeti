/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Character.Twist

/-!
# Semisimplicity under a linear character twist

A unit-valued character rescales the operators without changing which subspaces they preserve,
so twisting preserves and reflects semisimplicity. The tensor product of the one-dimensional
character representation with `ρ` has the same semisimplicity criterion, since it is equivalent
to `charTwist χ ρ` via `Representation.tprodEquivCharTwist`, and likewise for the tensor product
on the other side via `Representation.tprodOfLinearCharacterEquivCharTwist`.
-/

public section

namespace Representation

/-- An equivalence of representations preserves and reflects semisimplicity. -/
theorem Equiv.isSemisimpleRepresentation_iff {k G V W : Type*} [Field k] [Monoid G]
    [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W] {ρ : Representation k G V}
    {σ : Representation k G W} (e : ρ.Equiv σ) :
    ρ.IsSemisimpleRepresentation ↔ σ.IsSemisimpleRepresentation :=
  ⟨fun _ ↦ e.toIntertwiningMap.isSemisimpleRepresentation_of_surjective e.surjective,
    fun _ ↦ e.symm.toIntertwiningMap.isSemisimpleRepresentation_of_surjective e.symm.surjective⟩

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
  rw [(tprodEquivCharTwist χ ρ).isSemisimpleRepresentation_iff,
    isSemisimpleRepresentation_charTwist_iff]

/-- Tensoring with a unit-valued character on the coefficient line, on the right, preserves and
reflects semisimplicity. -/
@[simp] theorem isSemisimpleRepresentation_tprod_ofLinearCharacter_iff (χ : G →* kˣ)
    (ρ : Representation k G V) :
    (ρ.tprod (ofLinearCharacter χ)).IsSemisimpleRepresentation ↔
      ρ.IsSemisimpleRepresentation := by
  rw [(tprodOfLinearCharacterEquivCharTwist χ ρ).isSemisimpleRepresentation_iff,
    isSemisimpleRepresentation_charTwist_iff]

/-- The tensor product of a unit-valued character with a semisimple representation is
semisimple. -/
instance isSemisimpleRepresentation_ofLinearCharacter_tprod (χ : G →* kˣ)
    (ρ : Representation k G V) [ρ.IsSemisimpleRepresentation] :
    ((ofLinearCharacter χ).tprod ρ).IsSemisimpleRepresentation :=
  (isSemisimpleRepresentation_ofLinearCharacter_tprod_iff χ ρ).mpr ‹_›

/-- The tensor product of a semisimple representation with a unit-valued character is
semisimple. -/
instance isSemisimpleRepresentation_tprod_ofLinearCharacter (χ : G →* kˣ)
    (ρ : Representation k G V) [ρ.IsSemisimpleRepresentation] :
    (ρ.tprod (ofLinearCharacter χ)).IsSemisimpleRepresentation :=
  (isSemisimpleRepresentation_tprod_ofLinearCharacter_iff χ ρ).mpr ‹_›

end Field

end Representation
