/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPolynomial.Symmetric.ArtinBasis.Defs
public import TauCeti.GroupTheory.Perm.Poincare.Basic

/-!
# The degree generating function of the Artin exponents

The Artin exponents have the same degree generating function as permutation lengths.

## References

* M. Khovanov and A. Lauda, *A diagrammatic approach to categorification of quantum groups I*,
  §2.2.
* E. Artin, *Galois Theory*, Notre Dame Mathematical Lectures 2 (1942), §II.G, for the monomial
  basis over symmetric polynomials.
-/

public section

open Finset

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

end TauCeti
