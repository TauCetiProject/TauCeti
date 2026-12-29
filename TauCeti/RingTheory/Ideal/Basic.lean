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
public import Mathlib.RingTheory.Ideal.Operations
public import Mathlib.RingTheory.Ideal.Prime
public import Mathlib.RingTheory.Multiplicity
import Mathlib.Data.Set.Finite.Basic

/-!
# Basic facts on ideals

* In an infinite ring without zero divisors, every nonzero ideal is infinite
  (`Ideal.infinite_of_ne_bot`): right multiplication by a nonzero element of the ideal embeds the
  ring into it.
* Changing one member of a family of prime ideals to another prime ideal gives a family of prime
  ideals (`Ideal.isPrime_update`).
* Any ideal distinct from a prime ideal `P` has multiplicity zero in `P`
  (`Ideal.multiplicity_eq_zero_of_isPrime_ne`).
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

/-- **Any ideal distinct from a prime ideal has zero multiplicity in it.** If `Q ∣ P` for a prime
ideal `P` and `Q ≠ P`, primality forces `Q * P = P`, so every power of `Q` divides `P` and the
`ℕ`-valued multiplicity is `0`. -/
theorem multiplicity_eq_zero_of_isPrime_ne {B : Type*} [CommSemiring B] {P Q : Ideal B}
    [hP : P.IsPrime] (hne : Q ≠ P) : multiplicity Q P = 0 := by
  by_cases hdvd : Q ∣ P
  · obtain ⟨K, hK⟩ := hdvd
    have hQP : Q * P = P := by
      rcases hP.mul_le.mp hK.symm.le with hle | hle
      · exact (hne (le_antisymm hle (hK ▸ mul_le_left))).elim
      · exact le_antisymm mul_le_right (hK.trans_le (Ideal.mul_mono le_rfl hle))
    refine multiplicity_eq_zero_of_not_finiteMultiplicity fun ⟨n, hn⟩ ↦ hn ?_
    have hpow : ∀ k, Q ^ (k + 1) * P = P := fun k ↦ by
      induction k with
      | zero => simpa using hQP
      | succ k ih => rw [pow_succ, mul_assoc, hQP, ih]
    exact ⟨P, (hpow n).symm⟩
  · exact multiplicity_eq_zero_of_not_dvd hdvd

end Ideal
