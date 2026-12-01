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
  -- The instances on `f b` are defined by matching on `b`, so at `true` and `false` they unfold
  -- to `ULift.commRing` and `ULift.algebra`, whose operations and `algebraMap` are those of `A`
  -- and `B` under `ULift.down`. This is why the ring and algebra compatibilities of `e` below
  -- hold by `rfl`.
  let instRing : (b : Bool) → CommRing (f b)
    | true => ULift.commRing
    | false => ULift.commRing
  let instAlg : (b : Bool) → Algebra R (f b)
    | true => ULift.algebra
    | false => ULift.algebra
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
