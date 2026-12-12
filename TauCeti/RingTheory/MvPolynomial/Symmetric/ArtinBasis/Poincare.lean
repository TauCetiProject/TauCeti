/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPolynomial.Symmetric.ArtinBasis.Basic
public import TauCeti.QuantumGroups.QuantumInteger.Factorial
public import TauCeti.GroupTheory.Perm.Poincare
import TauCeti.RingTheory.MvPolynomial.Demazure.Staircase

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
  refine Finset.prod_nbij' (fun i ↦ n - i) (fun d ↦ n - d) ?_ ?_ ?_ ?_ fun i _ ↦ ?_ <;>
    simp +contextual only [mem_range, mem_Icc] <;> omega

/-- The quantum factorial enumerates the normalized degrees of the Artin monomials, when the
variables have degree two. -/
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

/-- **The Poincaré polynomial of `Sₙ` at `q²`**: the length generating function of the symmetric
group in `ℤ[q, q⁻¹]` is `∑_(w ∈ Sₙ) q^(2ℓ(w)) = q^(n(n-1)/2) [n]_q!`. -/
theorem sum_T_two_mul_permCoxeterSystem_length (n : ℕ) :
    ∑ w : Equiv.Perm (Fin n), (T (2 * ((permCoxeterSystem n).length w : ℤ)) : ℤ[T;T⁻¹]) =
      T (n.choose 2 : ℤ) * laurentQuantumFactorial n := by
  rw [← sum_T_artinExponent_degree, Finset.mul_sum]
  simp_rw [← T_add, add_sub_cancel]
  simpa [T_pow, Finset.mul_sum, mul_comm _ (2 : ℤ)] using
    (sum_pow_sum_artinExponent (T 2 : ℤ[T;T⁻¹]) n).symm

end TauCeti
