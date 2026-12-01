/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Unramified.Pi

/-!
# Products of formally unramified algebras

Mathlib proves that a finite product `Π i, A i` of formally unramified `R`-algebras is formally
unramified (`Algebra.FormallyUnramified.pi_iff`). This file records the binary product `A × B`
as an instance, transported from the product over `Bool` of `A` and `B` lifted to a common
universe. For instance, a product of number fields, such as a CM algebra, is formally unramified
over `ℚ`.
-/

public section

namespace Algebra.FormallyUnramified

universe u v

variable {R : Type*} {A : Type u} {B : Type v} [CommRing R] [CommRing A] [CommRing B]
  [Algebra R A] [Algebra R B]

/-- **A product of two formally unramified algebras is formally unramified.** -/
instance prod [FormallyUnramified R A] [FormallyUnramified R B] :
    FormallyUnramified R (A × B) := by
  -- The factors `A` and `B`, lifted to the common universe `max u v` and indexed by `Bool`.
  let f (b : Bool) : Type (max u v) := cond b (ULift.{v} A) (ULift.{u} B)
  let _ (b : Bool) : CommRing (f b) := by cases b <;> exact ULift.commRing
  let _ (b : Bool) : Algebra R (f b) := by cases b <;> exact ULift.algebra
  have (b : Bool) : FormallyUnramified R (f b) := by
    cases b <;> exact .of_equiv ULift.algEquiv.symm
  -- `Π b, f b ≃ A × B`, evaluating at `true` and `false`.
  let e : (Π b, f b) ≃+* A × B :=
    { toFun g := ((g true).down, (g false).down)
      invFun p b := by cases b; exacts [ULift.up p.2, ULift.up p.1]
      left_inv g := funext fun b ↦ by cases b <;> rfl
      right_inv _ := rfl
      map_mul' _ _ := rfl
      map_add' _ _ := rfl }
  exact .of_equiv (AlgEquiv.ofRingEquiv (f := e) fun _ ↦ rfl)

end Algebra.FormallyUnramified
