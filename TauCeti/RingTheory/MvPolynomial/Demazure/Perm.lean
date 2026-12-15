/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPolynomial.Demazure.Basic
public import TauCeti.GroupTheory.Perm.Coxeter
public import TauCeti.GroupTheory.Coxeter.NilCoxeter

/-!
# Permutation-indexed polynomial divided differences

The product of adjacent polynomial Demazure operators along a reduced expression depends
only on its permutation. `demazurePerm R w` is this operator, linear over the symmetric
polynomials. A non-reduced expression gives zero, and composition obeys the nilCoxeter
multiplication rule. These are the operators indexed by permutations in the nilHecke basis.

Operator products act by composition: the rightmost operator acts first. Adjacent generators
are indexed by `Fin (n - 1)`, using the same strands as `permCoxeterSystem n`.
No domain, characteristic, or nonzero-ring hypothesis is required.

## References

* M. Khovanov and A. Lauda, *A diagrammatic approach to categorification of quantum groups I*,
  §2.2, for the polynomial divided differences and their permutation indexing.

Reduced-word independence and non-reduced vanishing use the general Coxeter results
`TauCeti.existsUnique_reducedWordLift` and `CoxeterSystem.prod_map_eq_zero_of_not_isReduced`.
-/

public section

noncomputable section

namespace TauCeti

open MvPolynomial BraidGroup CoxeterSystem

variable (R : Type*) [CommRing R] {n : ℕ}

/-- Adjacent polynomial divided differences satisfy the type-A Coxeter braid-word relations. -/
theorem prod_map_demazureSymmetric_braidWord (r s : Fin (n - 1)) :
    ((braidWord (CoxeterMatrix.A (n - 1)) r s).map
      (fun t ↦ demazureSymmetric R (strand_ne_strandSucc t))).prod =
    ((braidWord (CoxeterMatrix.A (n - 1)) s r).map
      (fun t ↦ demazureSymmetric R (strand_ne_strandSucc t))).prod := by
  rcases eq_or_ne r s with rfl | hrs
  · rfl
  have hv : (r : ℕ) ≠ s := fun h ↦ hrs (Fin.ext h)
  by_cases hadj : (r : ℕ) + 1 = s ∨ (s : ℕ) + 1 = r
  · rw [braidWord, coxeterMatrixA_eq_three hadj,
      braidWord, coxeterMatrixA_eq_three hadj.symm,
      prod_map_alternatingWord_three, prod_map_alternatingWord_three]
    suffices ∀ (r s : Fin (n - 1)), (r : ℕ) + 1 = s →
        demazureSymmetric R (strand_ne_strandSucc r) *
            demazureSymmetric R (strand_ne_strandSucc s) *
            demazureSymmetric R (strand_ne_strandSucc r) =
          demazureSymmetric R (strand_ne_strandSucc s) *
            demazureSymmetric R (strand_ne_strandSucc r) *
            demazureSymmetric R (strand_ne_strandSucc s) by
      rcases hadj with h | h
      · exact (this r s h).symm
      · exact this s r h
    intro r s h
    have he := strand_eq_strandSucc_of_succ h
    apply LinearMap.ext
    intro f
    simpa only [mul_apply_eq_comp, demazureSymmetric_apply, he] using
      LinearMap.congr_fun (demazure_braid (R := R) (strand_ne_strandSucc r)
        (he ▸ strand_ne_strandSucc s) (strand_ne_strandSucc_of_succ h)) f
  · have h2 : (r : ℕ) + 2 ≤ s ∨ (s : ℕ) + 2 ≤ r := by omega
    rw [braidWord, coxeterMatrixA_eq_two h2,
      braidWord, coxeterMatrixA_eq_two h2.symm,
      prod_map_alternatingWord_two, prod_map_alternatingWord_two]
    have h₀ : strand r ≠ strand s := by simp only [ne_eq, Fin.ext_iff, val_strand]; omega
    have h₁ : strand r ≠ strandSucc s := by
      simp only [ne_eq, Fin.ext_iff, val_strand, val_strandSucc]; omega
    have h₂ : strandSucc r ≠ strand s := by
      simp only [ne_eq, Fin.ext_iff, val_strand, val_strandSucc]; omega
    have h₃ := strandSucc_ne_strandSucc hrs
    apply LinearMap.ext
    intro f
    simpa only [mul_apply_eq_comp, demazureSymmetric_apply] using LinearMap.congr_fun
      (demazure_comm (R := R) (strand_ne_strandSucc r) (strand_ne_strandSucc s)
        h₀ h₁ h₂ h₃).eq f

/-- The divided difference for a permutation, computed along any reduced expression.
It is an endomorphism over the symmetric polynomials, including over rings with zero divisors. -/
def demazurePerm (w : Equiv.Perm (Fin n)) :
    MvPolynomial (Fin n) R →ₗ[symmetricSubalgebra (Fin n) R] MvPolynomial (Fin n) R :=
  (existsUnique_reducedWordLift (permCoxeterSystem n)
    (fun t ↦ demazureSymmetric R (strand_ne_strandSucc t))
    (prod_map_demazureSymmetric_braidWord R)).choose w

/-- Every reduced expression computes the permutation-indexed divided difference. -/
theorem demazurePerm_wordProd {ω : List (Fin (n - 1))}
    (hω : (permCoxeterSystem n).IsReduced ω) :
    demazurePerm R ((permCoxeterSystem n).wordProd ω) =
      (ω.map (fun t ↦ demazureSymmetric R (strand_ne_strandSucc t))).prod :=
  (existsUnique_reducedWordLift (permCoxeterSystem n)
    (fun t ↦ demazureSymmetric R (strand_ne_strandSucc t))
    (prod_map_demazureSymmetric_braidWord R)).choose_spec.1 ω hω

/-- The identity permutation acts by the identity divided-difference operator. -/
@[simp]
theorem demazurePerm_one : demazurePerm R (1 : Equiv.Perm (Fin n)) = 1 := by
  simpa using demazurePerm_wordProd R (ω := []) (by simp [CoxeterSystem.IsReduced])

/-- A simple transposition gives the adjacent polynomial Demazure operator. -/
@[simp]
theorem demazurePerm_transposition (r : Fin (n - 1)) :
    demazurePerm R (transposition r) =
      demazureSymmetric R (strand_ne_strandSucc r) := by
  simpa using demazurePerm_wordProd R (ω := [r])
    (by simp only [CoxeterSystem.IsReduced, wordProd_cons, wordProd_nil, mul_one,
      (permCoxeterSystem n).length_simple, List.length_singleton])

/-- A non-reduced word in adjacent divided differences acts by zero. -/
theorem prod_map_demazureSymmetric_eq_zero {ω : List (Fin (n - 1))}
    (hω : ¬(permCoxeterSystem n).IsReduced ω) :
    (ω.map (fun t ↦ demazureSymmetric R (strand_ne_strandSucc t))).prod = 0 :=
  (permCoxeterSystem n).prod_map_eq_zero_of_not_isReduced
    (fun t ↦ demazureSymmetric R (strand_ne_strandSucc t))
    (fun t ↦ demazureSymmetric_mul_self (strand_ne_strandSucc t))
    (prod_map_demazureSymmetric_braidWord R) hω

/-- Divided differences multiply according to the nilCoxeter rule: lengths must add. -/
theorem demazurePerm_mul (v w : Equiv.Perm (Fin n)) :
    demazurePerm R v * demazurePerm R w =
      if (permCoxeterSystem n).length (v * w) =
          (permCoxeterSystem n).length v + (permCoxeterSystem n).length w then
        demazurePerm R (v * w) else 0 := by
  classical
  exact (permCoxeterSystem n).mul_eq_ite_of_reducedWordLift
    (fun t ↦ demazureSymmetric R (strand_ne_strandSucc t))
    (fun t ↦ demazureSymmetric_mul_self (strand_ne_strandSucc t))
    (prod_map_demazureSymmetric_braidWord R)
    (demazurePerm R) (fun _ hω ↦ demazurePerm_wordProd R hω) v w

end TauCeti
