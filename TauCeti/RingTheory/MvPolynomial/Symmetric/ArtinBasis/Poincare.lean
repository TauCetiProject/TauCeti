/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPolynomial.Symmetric.ArtinBasis.Basic
public import TauCeti.GroupTheory.Perm.Poincare.Laurent

/-!
# The degree generating function of the Artin exponents

The Artin exponents `a` (with `aᵢ < n - i`) index the Artin monomial basis of polynomials over
symmetric polynomials. Their degree generating function `∑_a x^|a|`, where `|a| = ∑ aᵢ`, is the
length generating function `∑_(w ∈ Sₙ) x^ℓ(w)` of the symmetric group. At `x = q²`, after
normalizing by `q^(n(n-1)/2)`, it is the Laurent quantum factorial `[n]_q!`.

## Main results

* `TauCeti.sum_pow_sum_artinExponent`: `∑_a x^|a| = ∑_(w ∈ Sₙ) x^ℓ(w)`.
* `TauCeti.sum_T_artinExponent_degree`: `∑_a q^(2|a| - n(n-1)/2) = [n]_q!`.
* `TauCeti.sum_T_two_mul_permCoxeterSystem_length`: `∑_(w ∈ Sₙ) q^(2ℓ(w)) = q^(n(n-1)/2) [n]_q!`.

## References

* M. Khovanov and A. Lauda, *A diagrammatic approach to categorification of quantum groups I*,
  §2.2.
* E. Artin, *Galois Theory*, Notre Dame Mathematical Lectures 2 (1942), §II.G, for the monomial
  basis over symmetric polynomials.
-/

public section

open Finset LaurentPolynomial

namespace TauCeti

/-- The Artin exponents `a` (with `aᵢ < n - i`) have the same degree generating function as the
lengths of permutations: `∑_a x^(∑ aᵢ) = ∑_(w ∈ Sₙ) x^ℓ(w)`. -/
theorem sum_pow_sum_artinExponent {S : Type*} [CommSemiring S] (x : S) (n : ℕ) :
    ∑ a : ArtinExponent n, x ^ ∑ i, (a i : ℕ) =
      ∑ w : Equiv.Perm (Fin n), x ^ (permCoxeterSystem n).length w := by
  rw [sum_pow_permCoxeterSystem_length]
  simp_rw [← Finset.prod_pow_eq_pow_sum]
  rw [← Fintype.prod_sum (fun (i : Fin n) (j : Fin (n - i)) ↦ x ^ (j : ℕ))]
  simp_rw [Fin.sum_univ_eq_sum_range (fun j ↦ x ^ j)]
  rw [Fin.prod_univ_eq_prod_range (fun i ↦ ∑ j ∈ range (n - i), x ^ j)]
  simpa only [Nat.Ico_zero_eq_range, Nat.add_sub_cancel_left, Nat.sub_zero,
    Finset.Ico_add_one_right_eq_Icc] using
    (Finset.prod_Ico_reflect (fun d ↦ ∑ j ∈ range d, x ^ j) 0
      (m := n) (n := n) (Nat.le_succ n))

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
