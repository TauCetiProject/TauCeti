/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Defs
public import Mathlib.Algebra.Module.Submodule.Lattice
public import Mathlib.Basic.Finite.Defs
public import Mathlib.Logic.Function.Basic
public import Mathlib.RingTheory.Ideal.Defs
public import Mathlib.RingTheory.Ideal.Prime
import Mathlib.Data.Set.Finite.Basic

/-!
# Basic facts on ideals

* In an infinite ring without zero divisors, every nonzero ideal is infinite
  (`Ideal.infinite_of_ne_bot`): right multiplication by a nonzero element of the ideal embeds the
  ring into it.
* Changing one member of a family of prime ideals to another prime ideal gives a family of prime
  ideals (`Ideal.isPrime_update`).
* An element `t` of an algebra over a field `k` is congruent to at most one constant `ε : k` modulo
  a proper left ideal (`Ideal.subsingleton_setOf_sub_algebraMap_mem`).
-/

public section

namespace Ideal

/-- In an infinite ring without zero divisors, every nonzero ideal is infinite. -/
theorem infinite_of_ne_bot {R : Type*} [Ring R] [NoZeroDivisors R] [Infinite R] {I : Ideal R}
    (hI : I ≠ ⊥) : (I : Set R).Infinite := by
  -- Right multiplication by a nonzero `x ∈ I` embeds `R` into `I`.
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
  exact Set.infinite_of_injective_forall_mem (mul_left_injective₀ hx0) fun y ↦ I.mul_mem_left y hx

/-- Updating a family of prime ideals at one point by a prime ideal gives prime ideals. -/
instance isPrime_update {V R : Type*} [Semiring R] [DecidableEq V] (Q : V → Ideal R)
    [∀ v, (Q v).IsPrime] (P : V) (Q' : Ideal R) [Q'.IsPrime] (v : V) :
    (Function.update Q P Q' v).IsPrime :=
  (Function.forall_update_iff Q fun _ I ↦ I.IsPrime).2 ⟨inferInstance, fun _ _ ↦ inferInstance⟩ v

/-- Modulo a proper left ideal of an algebra over a field `k`, an element `t` is congruent to at
most one constant `ε : k`. For a prime ideal of a commutative algebra: a function has at most one
value in `k` at a point. -/
theorem subsingleton_setOf_sub_algebraMap_mem {k A : Type*} [Field k] [Ring A] [Algebra k A]
    {p : Ideal A} (hp : p ≠ ⊤) (t : A) : {ε : k | t - algebraMap k A ε ∈ p}.Subsingleton := by
  refine fun ε hε ε' hε' ↦ by_contra fun hne ↦ hp ?_
  -- the difference of two such constants is a unit of `A` in `p`
  refine p.eq_top_of_isUnit_mem ?_ ((sub_ne_zero.mpr hne).isUnit.map (algebraMap k A))
  rw [map_sub, ← sub_sub_sub_cancel_left _ _ t]
  exact p.sub_mem (Set.mem_ofPred.mp hε') (Set.mem_ofPred.mp hε)

end Ideal
