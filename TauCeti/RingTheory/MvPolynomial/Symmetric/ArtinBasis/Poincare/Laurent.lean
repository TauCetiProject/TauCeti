/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPolynomial.Symmetric.ArtinBasis.Poincare.Basic
public import TauCeti.GroupTheory.Perm.Poincare.Laurent

/-!
# The normalized Artin degree generating function

For variables of degree two, the normalized Artin degree sum is the Laurent quantum factorial.

## References

* M. Khovanov and A. Lauda, *A diagrammatic approach to categorification of quantum groups I*,
  §2.2.
* E. Artin, *Galois Theory*, Notre Dame Mathematical Lectures 2 (1942), §II.G, for the monomial
  basis over symmetric polynomials.
-/

public section

open Finset LaurentPolynomial

namespace TauCeti

/-- The quantum factorial enumerates the normalized degrees of the Artin monomials, when the
variables have degree two. -/
theorem sum_T_artinExponent_degree (n : ℕ) :
    (∑ a : ArtinExponent n, T (2 * (∑ i : Fin n, (a i : ℤ)) - n.choose 2)) =
      laurentQuantumFactorial n := by
  have h := sum_pow_sum_artinExponent (T 2 : ℤ[T;T⁻¹]) n
  simp only [T_pow, mul_comm _ (2 : ℤ)] at h
  have hsum : (∑ a : ArtinExponent n, (T (2 * ∑ i : Fin n, (a i : ℤ)) : ℤ[T;T⁻¹])) =
      T (n.choose 2 : ℤ) * laurentQuantumFactorial n := by
    simpa only [Nat.cast_sum] using h.trans (sum_T_two_mul_permCoxeterSystem_length n)
  calc
    _ = T (-(n.choose 2 : ℤ)) *
        ∑ a : ArtinExponent n, T (2 * ∑ i : Fin n, (a i : ℤ)) := by
      rw [Finset.mul_sum]
      simp only [← T_add, sub_eq_add_neg, add_comm]
    _ = laurentQuantumFactorial n := by rw [hsum, ← mul_assoc, ← T_add]; simp

end TauCeti
