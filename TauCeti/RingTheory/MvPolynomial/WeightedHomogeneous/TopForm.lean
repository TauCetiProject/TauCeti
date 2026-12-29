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
* `MvPolynomial.killCompl_weightedHomogeneousComponent`: setting variables to zero commutes with
  taking weighted homogeneous components.
* `MvPolynomial.weightedTotalDegree_aeval_of_algebraicIndependent` and
  `MvPolynomial.totalDegree_aeval_of_algebraicIndependent`: the degree of a polynomial in
  polynomials with algebraically independent top forms.
-/

public section

open Finsupp

namespace MvPolynomial

variable {σ τ R : Type*} [CommSemiring R]

/-- Setting the variables outside the range of an injection `f` to zero commutes with taking
weighted homogeneous components, for the weights pulled back along `f`. -/
theorem killCompl_weightedHomogeneousComponent {M : Type*} [AddCommMonoid M] {f : σ → τ}
    (hf : Function.Injective f) (w : τ → M) (n : M) (p : MvPolynomial τ R) :
    killCompl hf (weightedHomogeneousComponent w n p) =
      weightedHomogeneousComponent (w ∘ f) n (killCompl hf p) := by
  classical
  ext d
  have h : weight w (d.mapDomain f) = weight (w ∘ f) d := by
    simp only [weight_apply, Function.comp_apply]
    exact sum_mapDomain_index (by simp) (by simp [add_smul])
  simp only [coeff_killCompl, coeff_weightedHomogeneousComponent, h]

variable {M : Type*} [AddCommMonoid M] [PartialOrder M] [IsOrderedCancelAddMonoid M]
variable {w : τ → M} {v : σ → M} {c : σ → MvPolynomial τ R}

/-- The case of a monomial in `weight_le_of_mem_support_aeval` and
`weightedHomogeneousComponent_aeval_of_weight_le`. -/
private theorem weight_le_and_weightedHomogeneousComponent_aeval_monomial
    (hc : ∀ i, ∀ d ∈ (c i).support, weight w d ≤ v i) (a : σ →₀ ℕ) :
    (∀ d ∈ (aeval c (monomial a (1 : R))).support, weight w d ≤ weight v a) ∧
      weightedHomogeneousComponent w (weight v a) (aeval c (monomial a (1 : R))) =
        aeval (fun i ↦ weightedHomogeneousComponent w (v i) (c i)) (monomial a (1 : R)) := by
  classical
  have h1 : (1 : MvPolynomial τ R).IsWeightedHomogeneous w 0 := isWeightedHomogeneous_one R w
  have h0 : (∀ d ∈ (1 : MvPolynomial τ R).support, weight w d ≤ 0) ∧
      weightedHomogeneousComponent w 0 (1 : MvPolynomial τ R) = 1 :=
    ⟨fun d hd ↦ (h1 (mem_support_iff.1 hd)).le, h1.weightedHomogeneousComponent_same⟩
  set g := fun i ↦ weightedHomogeneousComponent w (v i) (c i)
  induction a using Finsupp.induction_linear with
  | zero => simpa [← C_apply] using h0
  | add a b ha hb =>
    have h : (monomial (a + b) (1 : R)) = monomial a 1 * monomial b 1 := by simp
    rw [h, map_mul (aeval c), map_mul (aeval g), map_add, ← ha.2, ← hb.2]
    exact ⟨weight_le_of_mem_support_mul ha.1 hb.1,
      weightedHomogeneousComponent_mul_of_weight_le ha.1 hb.1⟩
  | single i k =>
    induction k with
    | zero => simpa [← C_apply] using h0
    | succ k ih =>
      have h : (monomial (single i (k + 1)) (1 : R)) = monomial (single i k) 1 * X i := by
        rw [X, monomial_mul_monomial, one_mul, single_add]
      rw [h, map_mul (aeval c), map_mul (aeval g), single_add, map_add, ← ih.2, aeval_X, aeval_X,
        show weight v (single i 1) = v i by simp [weight_apply]]
      exact ⟨weight_le_of_mem_support_mul ih.1 (hc i),
        weightedHomogeneousComponent_mul_of_weight_le ih.1 (hc i)⟩

/-- If the monomials of each `c i` have weight at most `v i` for the weights `w`, and those of `P`
have weight at most `n` for the weights `v`, then the monomials of `aeval c P` have weight at most
`n` for the weights `w`. -/
theorem weight_le_of_mem_support_aeval (hc : ∀ i, ∀ d ∈ (c i).support, weight w d ≤ v i)
    {n : M} {P : MvPolynomial σ R} (hP : ∀ a ∈ P.support, weight v a ≤ n) :
    ∀ d ∈ (aeval c P).support, weight w d ≤ n := by
  classical
  intro d hd
  rw [P.as_sum, map_sum] at hd
  obtain ⟨a, ha, had⟩ := Finset.mem_biUnion.1 (support_sum hd)
  have h : monomial a (P.coeff a) = P.coeff a • monomial a (1 : R) := by simp [smul_monomial]
  rw [h, map_smul] at had
  exact ((weight_le_and_weightedHomogeneousComponent_aeval_monomial hc a).1 d
    (support_smul had)).trans (hP a ha)

/-- **Top forms of substitutions.** If the monomials of each `c i` have weight at most `v i` for the
weights `w`, and those of `P` have weight at most `n` for the weights `v`, then the component of
weight `n` of `aeval c P` is obtained by substituting the components of weight `v i` of the `c i`
into the component of weight `n` of `P`. The weights lie in any ordered cancellative monoid, such
as `ℤ`. -/
theorem weightedHomogeneousComponent_aeval_of_weight_le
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
  have ham := weight_le_and_weightedHomogeneousComponent_aeval_monomial hc a
  rw [h, map_smul, map_smul, map_smul]
  split_ifs with han
  · rw [← han, ham.2]
  · rw [weightedHomogeneousComponent_eq_zero' _ _ fun d hd hdn ↦
      han (le_antisymm (hP a ha) (hdn.symm.trans_le (ham.1 d hd))), smul_zero]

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
