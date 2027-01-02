/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.OreExtension.Degree
public import TauCeti.Algebra.OreExtension.Derivation

/-!
# Products of monic first-order differential operators

For a derivation `δ` and coefficients `a n`, the Ore polynomial `P n` is the ordered product
`(X + C (a (n - 1))) * ... * (X + C (a 0))`, with `P 0 = 1`. Its action composes the
first-order operators `δ + a n`, and its coefficients give the expansion in ordinary iterates
of `δ`. The construction works over a commutative semiring, including the trivial semiring.

## Main declarations

* `Derivation.monicDifferentialOperator`: the ordered product in `δ.OperatorRing`.
* `Derivation.natDegree_monicDifferentialOperator_le`: the product has degree at most `n`.
* `Derivation.coeff_monicDifferentialOperator_self`: its coefficient in degree `n` is one.
* `Derivation.monicDifferentialOperator_smul_eq_sum`: its finite differential expansion.
-/

public noncomputable section

open TauCeti.OreExtension
open scoped BigOperators

namespace Derivation

variable {R A : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A]

/-- The ordered product of the first-order differential operators `δ + a i` for `i < n`.
The factor with the largest index acts last. -/
def monicDifferentialOperator (δ : Derivation R A A) (a : ℕ → A) : ℕ → δ.OperatorRing
  | 0 => 1
  | n + 1 => (X + C (a n)) * monicDifferentialOperator δ a n

@[simp] theorem monicDifferentialOperator_zero (δ : Derivation R A A) (a : ℕ → A) :
    monicDifferentialOperator δ a 0 = 1 := (rfl)

@[simp] theorem monicDifferentialOperator_succ (δ : Derivation R A A) (a : ℕ → A) (n : ℕ) :
    monicDifferentialOperator δ a (n + 1) =
      (X + C (a n)) * monicDifferentialOperator δ a n := (rfl)

/-- A product of `n` monic first-order operators has no coefficients in degrees above `n`. -/
theorem natDegree_monicDifferentialOperator_le (δ : Derivation R A A) (a : ℕ → A) (n : ℕ) :
    (monicDifferentialOperator δ a n).natDegree ≤ n := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [monicDifferentialOperator_succ, add_mul]
      have hX := natDegree_X_mul_le (monicDifferentialOperator δ a n)
      have hC := natDegree_mul_le (C (a n) : δ.OperatorRing) (monicDifferentialOperator δ a n)
      have h := natDegree_add_le (X * monicDifferentialOperator δ a n)
        (C (a n) * monicDifferentialOperator δ a n)
      simp only [natDegree_C, zero_add] at hC
      omega

/-- The coefficient of degree `n` in a product of `n` monic first-order operators is one. -/
@[simp] theorem coeff_monicDifferentialOperator_self (δ : Derivation R A A) (a : ℕ → A)
    (n : ℕ) : coeff (monicDifferentialOperator δ a n) n = 1 := by
  induction n with
  | zero => rw [monicDifferentialOperator_zero, ← C_one, coeff_C, ite_eq_left rfl]
  | succ n ih =>
      have hstep : (X + C (a n) : δ.OperatorRing).natDegree ≤ 1 := by
        have h := natDegree_add_le (X : δ.OperatorRing) (C (a n))
        have hX : (X : δ.OperatorRing).natDegree ≤ 1 := by
          simpa only [← X_eq_monomial] using
            natDegree_monomial_le (σ := AlgHom.id R A) (δ := δ.toSigmaDerivation) 1 (1 : A)
        simp only [natDegree_C] at h
        omega
      rw [monicDifferentialOperator_succ, Nat.add_comm n 1,
        coeff_mul_add_eq_of_natDegree_le hstep (natDegree_monicDifferentialOperator_le δ a n)]
      simp [ih]

/-- Acting by the ordered Ore product gives the finite expansion in derivative iterates. -/
theorem monicDifferentialOperator_smul_eq_sum (δ : Derivation R A A) (a : ℕ → A) (n : ℕ)
    (x : A) : monicDifferentialOperator δ a n • x =
      ∑ i ∈ Finset.range (n + 1), coeff (monicDifferentialOperator δ a n) i * δ^[i] x := by
  conv_lhs =>
    rw [eq_sum_fin_monomial (B := monicDifferentialOperator δ a n) (n := n + 1) (fun i hi ↦
      natDegree_le_iff.mp (natDegree_monicDifferentialOperator_le δ a n) i (by omega))]
  simp only [Finset.sum_smul, OperatorRing.monomial_smul]
  rw [Fin.sum_univ_eq_sum_range (fun i : ℕ ↦
    coeff (monicDifferentialOperator δ a n) i * δ^[i] x) (n + 1)]

end Derivation
