/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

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
* The complement of a prime ideal `p` is disjoint from an ideal `I` if and only if `I ≤ p`
  (`Ideal.disjoint_primeCompl_iff_le`).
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

/-- The complement of a prime ideal `p` is disjoint from an ideal `I` if and only if `I ≤ p`. -/
theorem disjoint_primeCompl_iff_le {R : Type*} [Semiring R] {p I : Ideal R} [p.IsPrime] :
    Disjoint (p.primeCompl : Set R) (I : Set R) ↔ I ≤ p := by
  simp only [Set.disjoint_left, SetLike.mem_coe, Ideal.mem_primeCompl_iff, le_iff_mem_imp_mem]
  exact forall_congr' fun _ ↦ not_imp_not

end Ideal
