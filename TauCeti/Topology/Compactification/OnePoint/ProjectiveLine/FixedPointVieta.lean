/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Compactification.OnePoint.ProjectiveLine
import Mathlib.RingTheory.Polynomial.SmallDegreeVieta
import Mathlib.Tactic.TypeStar

/-!
# Vieta's formulas for finite fixed points on the projective line

Two distinct finite fixed points exhaust the roots of the fixed-point polynomial when the
lower-left entry is nonzero. Vieta's formulas express their sum and product in matrix entries.

## Main declaration

* `Matrix.GeneralLinearGroup.add_mul_eq_of_smul_eq_self` gives the sum and product of two
  distinct finite fixed points of the Möbius action.
-/

public section

open Polynomial
open scoped MatrixGroups

namespace Matrix.GeneralLinearGroup

/-- The sum and product of two distinct finite fixed points of an invertible `2 × 2` matrix with
nonzero lower-left entry, expressed in terms of its entries. -/
theorem add_mul_eq_of_smul_eq_self {K : Type*} [Field K] [DecidableEq K]
    (A : GL (Fin 2) K) {a b : K} (hA : A 1 0 ≠ 0) (hab : a ≠ b)
    (ha : A • (a : OnePoint K) = a) (hb : A • (b : OnePoint K) = b) :
    a + b = (A 0 0 - A 1 1) / A 1 0 ∧ a * b = -A 0 1 / A 1 0 := by
  have hroots : A.fixpointPolynomial.roots = ({a, b} : Finset K).val := by
    apply roots_eq_of_degree_eq_card
    · intro x hx
      rw [← coe_aeval_eq_eval, fixpointPolynomial_aeval_eq_zero_iff]
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact ha
      · exact hb
    · rw [Finset.card_pair hab, fixpointPolynomial, sub_eq_add_neg, ← C_neg, degree_quadratic hA]
      exact WithBot.coe_ofNat 2
  rw [Finset.insert_val_of_notMem (Finset.notMem_singleton.mpr hab),
    fixpointPolynomial, sub_eq_add_neg, ← C_neg] at hroots
  simpa only [neg_sub] using (roots_quadratic_eq_pair_iff_of_ne_zero' hA).mp hroots

end Matrix.GeneralLinearGroup
