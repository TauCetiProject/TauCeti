/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Alternating.Schouten
public import TauCeti.RingTheory.Derivation.Multiderivation
import Mathlib.RingTheory.Derivation.Lie

/-!
# The Schouten bracket of alternating multiderivations

Let `A` be a commutative `R`-algebra. The Schouten bracket `AlternatingMap.schoutenBracket` of
alternating maps takes alternating multiderivations of `A` to alternating multiderivations
(`AlternatingMap.schoutenBracket_mem_multiderivations`). In degree one it is the commutator of
derivations. On a manifold this is the Schouten bracket of multivector fields, through the
correspondence between multivector fields and multiderivations of the smooth functions.

## References

* M. Crainic, R. L. Fernandes, I. Marcut, *Lectures on Poisson Geometry*, Graduate Studies in
  Mathematics 217, American Mathematical Society (2021), §2.1 and Theorem 2.8.
-/

public section

namespace AlternatingMap

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]

local notation "Alt[" n "]" => A [⋀^Fin n]→ₗ[R] A
local notation "Der[" n "]" => multiderivations R A A (Fin n)

/-- **The Schouten bracket of multiderivations is a multiderivation.** -/
theorem schoutenBracket_mem_multiderivations {n p q : ℕ} {P : Alt[p]} {Q : Alt[q]}
    (hP : P ∈ Der[p]) (hQ : Q ∈ Der[q]) : schoutenBracket n p q P Q ∈ Der[n] := by
  induction n generalizing p q with
  | zero => exact mem_multiderivations.2 fun _ i ↦ i.elim0
  | succ n ih =>
    cases n with
    | zero =>
      by_cases h : p + q = 2
      · obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ :
            p = 2 ∧ q = 0 ∨ p = 1 ∧ q = 1 ∨ p = 0 ∧ q = 2 := by omega
        · refine mem_multiderivations_one_of_eq_derivation
            (derivationAt P hP ![0, Q ![]] 0) fun a ↦ ?_
          simp only [Nat.reduceAdd, schoutenBracket_two_zero_apply, derivationAt_apply,
            Matrix.vecCons, Fin.update_cons_zero, Fin.cons_zero]
        · refine mem_multiderivations_one_of_eq_derivation
            ⁅derivationAt P hP ![0] 0, derivationAt Q hQ ![0] 0⁆ fun a ↦ ?_
          simp only [Nat.reduceAdd, schoutenBracket_one_one_apply, Derivation.commutator_apply,
            derivationAt_apply, Matrix.vecCons, Fin.update_cons_zero, Fin.cons_zero]
        · refine mem_multiderivations_one_of_eq_derivation
            (derivationAt Q hQ ![0, P ![]] 0) fun a ↦ ?_
          simp only [Nat.reduceAdd, schoutenBracket_zero_two_apply, derivationAt_apply,
            Matrix.vecCons, Fin.update_cons_zero, Fin.cons_zero]
      · rw [schoutenBracket_eq_zero_of_ne h]
        exact zero_mem _
    | succ m =>
      refine mem_multiderivations_of_curryLeft_mem fun a ↦ ?_
      rcases p with _ | p <;> rcases q with _ | q
      · simp
      · rw [curryLeft_schoutenBracket_zero_left]
        exact neg_mem (ih hP (curryLeft_mem_multiderivations hQ a))
      · rw [curryLeft_schoutenBracket_zero_right]
        exact ih (curryLeft_mem_multiderivations hP a) hQ
      · rw [curryLeft_schoutenBracket]
        exact add_mem (ih (curryLeft_mem_multiderivations hP a) hQ)
          (Submodule.smul_of_tower_mem _ _ (ih hP (curryLeft_mem_multiderivations hQ a)))

end AlternatingMap
