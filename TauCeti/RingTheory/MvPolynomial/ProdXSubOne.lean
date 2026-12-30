/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.RingTheory.Coprime.Lemmas

/-!
# Polynomials vanishing on the hypersurface `∏ᵢ xᵢ = 1`

Over an infinite field, a polynomial in finitely many variables that vanishes at every point `t`
with `∏ᵢ tᵢ = 1` is a multiple of `∏ᵢ xᵢ - 1`. The points of this hypersurface are the diagonal
matrices of determinant one, so the result says when two polynomials agree on the diagonal torus
of the special linear group.

The field need not be algebraically closed. Fix a variable `xᵢ` and let `u` be the product of the
others. Modulo `u xᵢ - 1`, a multiple `u ^ d p` of the given polynomial `p` is congruent to a
polynomial `r` not involving `xᵢ`. If `p` vanishes on the hypersurface, then `r` vanishes wherever
`u` does not, so `r = 0`, and `u` is a unit modulo `u xᵢ - 1`.

## Main results

* `MvPolynomial.prod_X_sub_one_dvd_iff`: over an infinite field, `∏ᵢ xᵢ - 1` divides `p` exactly
  when `p` vanishes on the hypersurface `∏ᵢ xᵢ = 1`.

## References

* R. P. Stanley, *Enumerative Combinatorics*, Volume 2 (1999), Appendix 2 to Chapter 7, p. 445.
* `MvPolynomial.prod_X_sub_one_dvd_iff` extends `prod_X_sub_one_dvd` of
  [AxiomMath/EnumerativeCombinatorics](https://github.com/AxiomMath/EnumerativeCombinatorics),
  commit `21382f1a5df31de0b713e59fd2bd0f8318cd6bfa`, file
  `EnumerativeCombinatorics/GLRepresentation/SpecialLinear/VanishProdOne.lean`, by Colin Defant
  (Apache-2.0), which proves the case of the complex numbers by the Nullstellensatz.
-/

public section

open Finset

namespace MvPolynomial

variable {σ : Type*} [Fintype σ] {K : Type*} [Field K]

/-- Clearing the variable `xᵢ` modulo `∏ⱼ xⱼ - 1`: some power of the product of the other variables,
times `p`, is congruent to a polynomial whose values do not depend on `xᵢ`. -/
private theorem exists_prod_X_sub_one_dvd_pow_mul_sub [DecidableEq σ] (i : σ)
    (p : MvPolynomial σ K) :
    ∃ (d : ℕ) (r : MvPolynomial σ K), (∏ j, X j - 1) ∣ (∏ j ∈ univ.erase i, X j) ^ d * p - r ∧
      ∀ (t : σ → K) (a : K), eval (Function.update t i a) r = eval t r := by
  induction p using MvPolynomial.induction_on with
  | C a => exact ⟨0, C a, by simp, by simp⟩
  | add p q hp hq =>
    obtain ⟨d, r, hd, hr⟩ := hp
    obtain ⟨e, s, he, hs⟩ := hq
    refine ⟨d + e, (∏ j ∈ univ.erase i, X j) ^ e * r + (∏ j ∈ univ.erase i, X j) ^ d * s, ?_, ?_⟩
    · convert (hd.mul_left ((∏ j ∈ univ.erase i, X j) ^ e)).add
        (he.mul_left ((∏ j ∈ univ.erase i, X j) ^ d)) using 1
      ring
    · intro t a
      have h : ∀ j ∈ univ.erase i, Function.update t i a j = t j := fun j hj =>
        Function.update_of_ne (ne_of_mem_erase hj) _ _
      simp [hr, hs, prod_congr rfl h]
  | mul_X p j hp =>
    obtain ⟨d, r, hd, hr⟩ := hp
    by_cases hj : j = i
    · subst hj
      refine ⟨d + 1, r, ?_, hr⟩
      have h := mul_prod_erase univ (X : σ → MvPolynomial σ K) (mem_univ j)
      convert (hd.mul_right (∏ j, X j)).add (Dvd.intro_left r rfl) using 1
      rw [← h]
      ring
    · refine ⟨d, r * X j, ?_, fun t a => by simp [hr, hj]⟩
      convert hd.mul_right (X j) using 1
      ring

/-- **The ideal of the hypersurface `∏ᵢ xᵢ = 1`.** Over an infinite field, `∏ᵢ xᵢ - 1` divides a
polynomial exactly when the polynomial vanishes at every point whose coordinates have product
`1`. -/
theorem prod_X_sub_one_dvd_iff [Infinite K] {p : MvPolynomial σ K} :
    (∏ i, X i - 1) ∣ p ↔ ∀ t : σ → K, ∏ i, t i = 1 → eval t p = 0 := by
  classical
  refine ⟨fun ⟨q, hq⟩ t ht => by simp [hq, ht], fun h => ?_⟩
  cases isEmpty_or_nonempty σ with
  | inl _ =>
    have hp : p = 0 := MvPolynomial.funext fun t => by rw [h t (by simp), map_zero]
    simp [hp]
  | inr hσ =>
    obtain ⟨i⟩ := hσ
    obtain ⟨d, r, hd, hr⟩ := exists_prod_X_sub_one_dvd_pow_mul_sub i p
    have hne : ∏ j ∈ univ.erase i, (X j : MvPolynomial σ K) ≠ 0 :=
      prod_ne_zero_iff.mpr fun j _ => X_ne_zero j
    have hr0 : r = 0 := by
      refine (mul_eq_zero.mp (MvPolynomial.funext fun t => ?_)).resolve_left hne
      rw [map_mul, map_zero, eval_prod]
      simp only [eval_X]
      by_cases ht : ∏ j ∈ univ.erase i, t j = 0
      · rw [ht, zero_mul]
      · have hs : ∏ j, Function.update t i (∏ j ∈ univ.erase i, t j)⁻¹ j = 1 := by
          rw [← mul_prod_erase _ _ (mem_univ i), Function.update_self,
            prod_congr rfl fun j hj => Function.update_of_ne (ne_of_mem_erase hj) _ _,
            inv_mul_cancel₀ ht]
        obtain ⟨q, hq⟩ := hd
        have := congrArg (eval (Function.update t i (∏ j ∈ univ.erase i, t j)⁻¹)) hq
        simp only [map_sub, map_mul, h _ hs, mul_zero, zero_sub, hr, eval_prod, eval_X, hs,
          map_one, sub_self, zero_mul, neg_eq_zero] at this
        rw [this, mul_zero]
    rw [hr0, sub_zero] at hd
    refine (IsCoprime.pow_right ⟨-1, X i, ?_⟩).dvd_of_dvd_mul_left hd
    rw [mul_prod_erase _ _ (mem_univ i)]
    ring

end MvPolynomial
