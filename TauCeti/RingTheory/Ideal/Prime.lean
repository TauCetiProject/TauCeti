/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Logic.Function.Basic
public import Mathlib.RingTheory.Ideal.Prime

/-!
# Families of prime ideals

Changing one member of a family of prime ideals to another prime ideal gives a family of prime
ideals (`Ideal.isPrime_update`).
-/

public section

namespace Ideal

/-- Updating a family of prime ideals at one point by a prime ideal gives prime ideals. -/
instance isPrime_update {V R : Type*} [Semiring R] [DecidableEq V] (Q : V → Ideal R)
    [∀ v, (Q v).IsPrime] (P : V) (Q' : Ideal R) [Q'.IsPrime] (v : V) :
    (Function.update Q P Q' v).IsPrime := by
  by_cases h : v = P
  · rw [h, Function.update_self]; infer_instance
  · rw [Function.update_of_ne h]; infer_instance

end Ideal
