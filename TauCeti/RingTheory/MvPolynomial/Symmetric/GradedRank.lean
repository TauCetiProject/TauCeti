/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPolynomial.Symmetric.ArtinBasis
public import TauCeti.RingTheory.MvPolynomial.Demazure.Staircase
public import TauCeti.QuantumGroups.QuantumInteger.Factorial

/-!
# Graded enumeration of the Artin basis

When variables have degree two, the bounded Artin monomials have degree generating function
`q^(n.choose 2) [n]!`. Shifting their degrees down by `n.choose 2` gives the symmetric quantum
factorial. These are the multiplicities in the graded polynomial and nilHecke modules.

## References

* M. Khovanov and A. Lauda, *A diagrammatic approach to categorification of quantum groups I*,
  §2.2, for the graded rank over symmetric polynomials.
-/

public section

noncomputable section

open Finset LaurentPolynomial

namespace TauCeti

/-- The quantum factorial enumerates the normalized degrees of the Artin monomials. -/
theorem sum_T_artinExponent_degree (n : ℕ) :
    (∑ a : ArtinExponent n, T (2 * (∑ i : Fin n, (a i : ℤ)) - n.choose 2)) =
      laurentQuantumFactorial n := by
  have hdegree (a : ArtinExponent n) :
      2 * (∑ i : Fin n, (a i : ℤ)) - n.choose 2 =
        ∑ i : Fin n, (2 * (a i : ℤ) + 1 - (n - i.val : ℕ)) := by
    have hbound : ∑ i : Fin n, (n - i.val - 1) = n.choose 2 := by
      simpa [Nat.sub_sub, Nat.choose_two_right, Finset.sum_range_id] using
        (sum_staircase (n := n))
    have h := congrArg (Nat.cast : ℕ → ℤ) hbound
    push_cast at h
    rw [← h, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    have hi := i.isLt
    rw [Nat.cast_sub (by omega : 1 ≤ n - i.val)]
    ring
  simp_rw [hdegree, T_sum]
  rw [← Fintype.prod_sum (fun (i : Fin n) (j : Fin (n - i.val)) ↦
    (T (2 * (j : ℤ) + 1 - (n - i.val : ℕ)) : ℤ[T;T⁻¹]))]
  have hfactor (i : Fin n) :
      (∑ j : Fin (n - i.val), (T (2 * (j : ℤ) + 1 - (n - i.val : ℕ)) : ℤ[T;T⁻¹])) =
        laurentQuantumInteger (n - i.val : ℕ) := by
    rw [laurentQuantumInteger_natCast_eq_sum, ← Fin.sum_univ_eq_sum_range]
  simp_rw [hfactor]
  calc
    _ = ∏ i : Fin n, laurentQuantumInteger (i.val + 1) := by
      rw [← Equiv.prod_comp (Fin.revPerm (n := n))]
      apply Finset.prod_congr rfl
      intro i _
      congr 1
      simp only [Fin.revPerm_apply, Fin.val_rev]
      omega
    _ = laurentQuantumFactorial n := by
      rw [laurentQuantumFactorial_def, ← Fin.prod_univ_eq_prod_range]

end TauCeti
