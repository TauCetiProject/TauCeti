/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.QuantumInteger.Nat
public import TauCeti.RepresentationTheory.SU2.SymmetricPower
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Tactic.Ring

/-!
# SU(2) characters on the complexified torus

The character insertion in a Seifert integral is a finite sum of exponentials.
`prod_su2Character_eq_sum` combines any finite family of insertions into a single
sum, so Gaussian integration can be applied term by term. The Weyl character formula
with its denominator cleared, `sinh_mul_su2Character`, also holds at zeros of the denominator.
-/

public section

noncomputable section

open Complex

namespace TauCeti

/-- Character of the irreducible SU(2) representation of dimension `n` on the
complexified torus with eigenvalues `exp z` and `exp (-z)`. At `n = d + 1` this
extends the character of `SU2.symPower d` on the compact torus. Color zero gives zero. -/
def su2Character (n : ℕ) (z : ℂ) : ℂ :=
  ∑ j ∈ Finset.range n, exp (((n : ℂ) - 1 - 2 * j) * z)

theorem su2Character_def (n : ℕ) (z : ℂ) :
    su2Character n z = ∑ j ∈ Finset.range n, exp (((n : ℂ) - 1 - 2 * j) * z) := by
  rfl

/-- The SU(2) character at `z` is the quantum natural number at parameter `exp (-z)`. -/
theorem su2Character_eq_quantumNat (n : ℕ) (z : ℂ) :
    su2Character n z = quantumNat n (exp (-z)) := by
  rw [su2Character_def, quantumNat_def]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← exp_intCast_mul]
  congr 1
  push_cast
  ring

/-- The character is the Chebyshev quantum integer at the trace of the torus element. -/
theorem su2Character_eq_qInt (n : ℕ) (z : ℂ) :
    su2Character n z = qInt ℂ (2 * cosh z) n := by
  rw [su2Character_eq_quantumNat, quantumNat_eq_qInt n (exp_ne_zero _), two_cosh,
    exp_neg, inv_inv, add_comm]

@[simp] theorem su2Character_zero (z : ℂ) : su2Character 0 z = 0 := by
  simp [su2Character_eq_qInt]

@[simp] theorem su2Character_one (z : ℂ) : su2Character 1 z = 1 := by
  simp [su2Character_eq_qInt]

@[simp] theorem su2Character_two (z : ℂ) : su2Character 2 z = 2 * cosh z := by
  simp [su2Character_eq_qInt]

@[simp] theorem su2Character_zero_right (n : ℕ) : su2Character n 0 = n := by
  simp [su2Character_eq_qInt]

@[simp] theorem su2Character_neg (n : ℕ) (z : ℂ) : su2Character n (-z) = su2Character n z := by
  simp [su2Character_eq_qInt]

/-- Weyl's character formula with the denominator cleared, valid on the entire torus. -/
theorem sinh_mul_su2Character (n : ℕ) (z : ℂ) :
    sinh z * su2Character n z = sinh (n * z) := by
  rw [su2Character_eq_qInt, qInt_def, mul_comm, Polynomial.Chebyshev.S_two_mul_complex_cosh]
  simp

/-- On the compact torus the complexified character agrees with the symmetric power. -/
theorem SU2.character_symPower_torusExp_eq_su2Character (d : ℕ) (θ : ℝ) :
    (SU2.symPower d).character (SU2.torusExp θ) = su2Character (d + 1) (θ * I) := by
  rw [SU2.character_symPower_torusExp, ← su2Character_neg, su2Character_def]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  push_cast
  ring

/-- Expand the character product over independent choices of one weight per color. -/
theorem prod_su2Character_eq_sum {ι : Type*} [Fintype ι] [DecidableEq ι] (ns : ι → ℕ) (z : ℂ) :
    ∏ i, su2Character (ns i) z =
      ∑ m : ∀ i, Fin (ns i), exp ((∑ i, ((ns i : ℂ) - 1 - 2 * (m i).val)) * z) := by
  simp_rw [su2Character_def, ← Fin.sum_univ_eq_sum_range]
  rw [Fintype.prod_sum]
  simp_rw [Finset.sum_mul, exp_sum]

end TauCeti
