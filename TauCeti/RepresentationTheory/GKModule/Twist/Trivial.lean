/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.GKModule.Trivial
public import TauCeti.RepresentationTheory.GKModule.Twist.PairCharacter

/-!
# The one-dimensional `(𝔤, K)`-module of a character

A character `χ` of the pair `(𝔤, K)` defines a `(𝔤, K)`-module of dimension one, on which `𝔤` and
`K` act through `χ`. It is the twist by `χ` of the trivial module on the field. This file computes
the two actions and gives the coordinate on this line.

## Main definitions

* `TauCeti.GKModule.trivialTwistCoord`: the coordinate on the one-dimensional `(𝔤, K)`-module
  of `χ`.

## Main statements

* `TauCeti.GKModule.lie_trivial_twist` and `TauCeti.GKModule.trivial_twist_ρ_apply`: `𝔤` and `K`
  act on the module of `χ` through `χ`.
* `TauCeti.GKModule.finrank_trivial_twist`: this module has dimension one.
-/

public section

noncomputable section

namespace TauCeti.GKModule

open Module Representation LieCharacterTwist

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] isLieAbelian_of_commRing

variable {k 𝔤 K : Type*} [Field k] [LieRing 𝔤] [LieAlgebra k 𝔤] [Monoid K]
  {Ad : Representation k K 𝔤} {χ : PairCharacter Ad}

/-- The Lie algebra acts on the one-dimensional module of `χ` through `χ`. -/
@[simp]
theorem lie_trivial_twist (x : 𝔤)
    (w : LieCharacterTwist χ.toLieCharacter (TrivialLieModule k 𝔤 k)) :
    ⁅x, w⁆ = χ.toLieCharacter x • w :=
  ofTwist_injective (by simp [trivial_lie_zero])

/-- `K` acts on the one-dimensional module of `χ` through `χ`. -/
@[simp]
theorem trivial_twist_ρ_apply [IsLieAction Ad] (a : K)
    (w : LieCharacterTwist χ.toLieCharacter (TrivialLieModule k 𝔤 k)) :
    ((GKModule.trivial Ad k).twist χ).ρ a w = (χ.toMonoidHom a : k) • w :=
  ofTwist_injective (by simp)

variable (χ) in
/-- The one-dimensional module of `χ` has dimension one. -/
theorem finrank_trivial_twist :
    finrank k (LieCharacterTwist χ.toLieCharacter (TrivialLieModule k 𝔤 k)) = 1 := by
  rw [(LieCharacterTwist.linearEquiv χ.toLieCharacter _).finrank_eq,
    (TrivialLieModule.equiv k 𝔤 k).finrank_eq, finrank_self]

variable (χ) in
/-- The coordinate on the one-dimensional module of `χ`. -/
def trivialTwistCoord :
    LieCharacterTwist χ.toLieCharacter (TrivialLieModule k 𝔤 k) ≃ₗ[k] k :=
  (LieCharacterTwist.linearEquiv χ.toLieCharacter _).trans (TrivialLieModule.equiv k 𝔤 k)

@[simp]
theorem trivialTwistCoord_apply (w : LieCharacterTwist χ.toLieCharacter (TrivialLieModule k 𝔤 k)) :
    trivialTwistCoord χ w = TrivialLieModule.equiv k 𝔤 k (ofTwist w) := by
  simp [trivialTwistCoord]

@[simp]
theorem trivialTwistCoord_symm_apply (c : k) :
    (trivialTwistCoord χ).symm c =
      toTwist χ.toLieCharacter ((TrivialLieModule.equiv k 𝔤 k).symm c) := by
  simp [trivialTwistCoord]

end TauCeti.GKModule
