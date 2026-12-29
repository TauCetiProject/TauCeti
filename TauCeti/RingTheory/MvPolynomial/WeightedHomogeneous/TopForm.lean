/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.AlgebraicIndependent.Defs
public import TauCeti.RingTheory.MvPolynomial.Initial.Weight

/-!
# Top forms of substitutions

Give the variable `X i` of `MvPolynomial σ R` a weight `w i` in an ordered cancellative additive
monoid `M`, such as `ℕ` or `ℤ`. If all monomials of `p` have weight at most `m`, the weighted
homogeneous component of weight `m` of `p` is its *top form* at the bound `m`; it vanishes when the
bound is not attained. Top forms are compatible with products
(`MvPolynomial.weightedHomogeneousComponent_mul_of_weight_le`) and with substitutions, even in the
presence of zero divisors: no hypothesis excludes that the top form of the result vanishes.

For weights in `ℕ` and polynomials `c i` whose initial forms are algebraically independent, the top
terms of a polynomial in the `c i` cannot cancel, which computes its degree.

## Main results

* `MvPolynomial.weightedHomogeneousComponent_aeval_of_weight_le`: the top form of a substitution.
* `MvPolynomial.weightedTotalDegree_aeval_of_algebraicIndependent` and
  `MvPolynomial.totalDegree_aeval_of_algebraicIndependent`: the degree of a polynomial in
  polynomials with algebraically independent top forms.
-/

public section

open Finsupp

namespace MvPolynomial

variable {σ τ R : Type*} [CommSemiring R]

variable {M : Type*} [AddCommMonoid M] [PartialOrder M]
variable {w : τ → M} {v : σ → M} {c : σ → MvPolynomial τ R}

/-- The case of a monomial in `weight_le_of_mem_support_aeval`. -/
private theorem weight_le_of_mem_support_aeval_monomial [IsOrderedAddMonoid M]
    (hc : ∀ i, ∀ d ∈ (c i).support, weight w d ≤ v i) (a : σ →₀ ℕ) :
    ∀ d ∈ (aeval c (monomial a (1 : R))).support, weight w d ≤ weight v a := by
  induction a using Finsupp.induction_linear with
  | zero =>
    intro d hd
    have h1 : d ∈ (1 : MvPolynomial τ R).support := by simpa using hd
    rw [map_zero, isWeightedHomogeneous_one R w (mem_support_iff.1 h1)]
  | add a b ha hb =>
    have h : monomial (a + b) (1 : R) = monomial a 1 * monomial b 1 := by simp
    rw [h, map_mul, map_add]
    exact weight_le_of_mem_support_mul ha hb
  | single i k =>
    rw [← X_pow_eq_monomial, map_pow, aeval_X, weight_single]
    exact weight_le_of_mem_support_pow (hc i) k

/-- The case of a monomial in `weightedHomogeneousComponent_aeval_of_weight_le`. -/
private theorem weightedHomogeneousComponent_aeval_monomial [IsOrderedCancelAddMonoid M]
    (hc : ∀ i, ∀ d ∈ (c i).support, weight w d ≤ v i) (a : σ →₀ ℕ) :
    weightedHomogeneousComponent w (weight v a) (aeval c (monomial a (1 : R))) =
      aeval (fun i ↦ weightedHomogeneousComponent w (v i) (c i)) (monomial a (1 : R)) := by
  induction a using Finsupp.induction_linear with
  | zero =>
    simpa [← C_apply] using (isWeightedHomogeneous_one R w).weightedHomogeneousComponent_same
  | add a b ha hb =>
    have h : monomial (a + b) (1 : R) = monomial a 1 * monomial b 1 := by simp
    rw [h, map_mul (aeval _), map_mul (aeval _), map_add, ← ha, ← hb]
    exact weightedHomogeneousComponent_mul_of_weight_le
      (weight_le_of_mem_support_aeval_monomial hc a) (weight_le_of_mem_support_aeval_monomial hc b)
  | single i k =>
    rw [← X_pow_eq_monomial, map_pow (aeval _), map_pow (aeval _), aeval_X, aeval_X, weight_single]
    exact weightedHomogeneousComponent_pow_of_weight_le (hc i) k

/-- If the monomials of each `c i` have weight at most `v i` for the weights `w`, and those of `P`
have weight at most `n` for the weights `v`, then the monomials of `aeval c P` have weight at most
`n` for the weights `w`. -/
theorem weight_le_of_mem_support_aeval [IsOrderedAddMonoid M]
    (hc : ∀ i, ∀ d ∈ (c i).support, weight w d ≤ v i)
    {n : M} {P : MvPolynomial σ R} (hP : ∀ a ∈ P.support, weight v a ≤ n) :
    ∀ d ∈ (aeval c P).support, weight w d ≤ n := by
  classical
  intro d hd
  rw [P.as_sum, map_sum] at hd
  obtain ⟨a, ha, had⟩ := Finset.mem_biUnion.1 (support_sum hd)
  have h : monomial a (P.coeff a) = P.coeff a • monomial a (1 : R) := by simp [smul_monomial]
  rw [h, map_smul] at had
  exact (weight_le_of_mem_support_aeval_monomial hc a d (support_smul had)).trans (hP a ha)

/-- **Top forms of substitutions.** If the monomials of each `c i` have weight at most `v i` for the
weights `w`, and those of `P` have weight at most `n` for the weights `v`, then the component of
weight `n` of `aeval c P` is obtained by substituting the components of weight `v i` of the `c i`
into the component of weight `n` of `P`. The weights lie in any ordered cancellative monoid, such
as `ℤ`. -/
theorem weightedHomogeneousComponent_aeval_of_weight_le [IsOrderedCancelAddMonoid M]
    (hc : ∀ i, ∀ d ∈ (c i).support, weight w d ≤ v i)
    {n : M} {P : MvPolynomial σ R} (hP : ∀ a ∈ P.support, weight v a ≤ n) :
    weightedHomogeneousComponent w n (aeval c P) =
      aeval (fun i ↦ weightedHomogeneousComponent w (v i) (c i))
        (weightedHomogeneousComponent v n P) := by
  classical
  rw [weightedHomogeneousComponent_apply n P, map_sum]
  conv_lhs => rw [P.as_sum]
  rw [map_sum, map_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  have h : monomial a (P.coeff a) = P.coeff a • monomial a (1 : R) := by simp [smul_monomial]
  rw [h, map_smul, map_smul, map_smul]
  split_ifs with han
  · rw [← han, weightedHomogeneousComponent_aeval_monomial hc a]
  · rw [weightedHomogeneousComponent_eq_zero' _ _ fun d hd hdn ↦
      han (le_antisymm (hP a ha)
        (hdn.symm.trans_le (weight_le_of_mem_support_aeval_monomial hc a d hd))), smul_zero]

/-- **The degree of a polynomial in polynomials with independent initial forms.** If the initial
forms of the `c i` are algebraically independent, no cancellation of top terms occurs in
`aeval c P`: its weighted total degree is the largest weight of a monomial of `P`, for the
weights `deg (c i)`. -/
theorem weightedTotalDegree_aeval_of_algebraicIndependent {A ι : Type*} [CommRing A]
    {c : ι → MvPolynomial σ A} (w : σ → ℕ)
    (hc : AlgebraicIndependent A fun i ↦ weightInitialForm w (c i)) (P : MvPolynomial ι A) :
    (aeval c P).weightedTotalDegree w =
      P.weightedTotalDegree fun i ↦ (c i).weightedTotalDegree w := by
  rcases eq_or_ne P 0 with rfl | hP
  · simp [weightedTotalDegree_zero]
  have hle (i) (d) (hd : d ∈ (c i).support) : weight w d ≤ (c i).weightedTotalDegree w :=
    le_weightedTotalDegree w hd
  refine le_antisymm (Finset.sup_le (weight_le_of_mem_support_aeval hle fun _ ↦
    le_weightedTotalDegree _)) ?_
  have hne := (map_ne_zero_iff _ hc).2 ((weightInitialForm_eq_zero_iff
    (fun i ↦ (c i).weightedTotalDegree w) P).not.2 hP)
  simp only [weightInitialForm_def] at hne
  rw [← weightedHomogeneousComponent_aeval_of_weight_le hle fun _ ↦ le_weightedTotalDegree _] at hne
  obtain ⟨d, hd⟩ := exists_coeff_ne_zero hne
  rw [coeff_weightedHomogeneousComponent, ite_ne_right_iff] at hd
  exact hd.1 ▸ le_weightedTotalDegree w (mem_support_iff.2 hd.2)

/-- If the leading forms of the `c i` are algebraically independent, the total degree of `aeval c P`
is the maximum of `∑ i, d i * deg (c i)` over the monomials `X ^ d` of `P`. -/
theorem totalDegree_aeval_of_algebraicIndependent {A ι : Type*} [CommRing A]
    {c : ι → MvPolynomial σ A}
    (hc : AlgebraicIndependent A fun i ↦ homogeneousComponent (c i).totalDegree (c i))
    (P : MvPolynomial ι A) :
    (aeval c P).totalDegree = P.weightedTotalDegree fun i ↦ (c i).totalDegree := by
  simpa only [weightedTotalDegree_one] using
    weightedTotalDegree_aeval_of_algebraicIndependent (1 : σ → ℕ)
      (by simpa only [weightInitialForm_one_weight] using hc) P

end MvPolynomial
