/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.MvPolynomial.Ideal
public import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous

/-!
# Polynomial evaluation into ideal powers

If a family `φ : σ → A` of elements of an `R`-algebra `A` takes values in an ideal `I : Ideal A`,
then evaluating any monomial of total degree at least `d` at `φ` lands in `I ^ d`.
More generally, a variable may be sent into a specified power of `I`. A lower bound on the
weighted degrees of the monomials gives a lower bound on the ideal-adic order of the evaluated
polynomial. Variables evaluated at arbitrary elements can be given weight zero.

For a weighted homogeneous polynomial, the weight itself bounds the ideal-adic order of its values.
Let `φ` have weight `m` for natural weights `w`, and let `b > 0` with `b * k ≤ m`. If the
coordinates of nonzero weight lie in `I` and those of weight greater than `b` lie in `I ^ k`, then
`φ` takes a value in `I ^ k`: a monomial involving a variable of weight greater than `b` has a
factor in `I ^ k`, and any other monomial is a product of at least `m / b ≥ k` coordinates in `I`.
This bounds the coordinates of Witt vector operations, whose polynomials are isobaric.

## Main results

* `MvPolynomial.aeval_monomial_mem_pow`: substituting elements of an ideal `I` into a unit monomial
  of total degree at least `d` produces an element of `I ^ d`.
* `MvPolynomial.aeval_monomial_mem_pow_weight`: evaluation of a monomial into the ideal power
  given by its weighted degree.
* `MvPolynomial.aeval_mem_pow_of_le_weight`: evaluation of a polynomial into an ideal power
  given a lower bound on the weighted degrees of its monomials.
* `MvPolynomial.IsWeightedHomogeneous.aeval_mem_pow`: a weighted homogeneous polynomial of weight
  `m ≥ b * k` takes values in `I ^ k` at points whose coordinates of nonzero weight lie in `I` and
  whose coordinates of weight greater than `b` lie in `I ^ k`.

## References

* L. Alpöge and L. Sernau, grh-lean (<https://github.com/lsernau/grh-lean>, Apache 2.0,
  Copyright 2026 Anthropic, PBC), `src/Lib/General/Algebra/MultivariatePolynomials.lean`
  (`New.exists_le_weight_of_mem_vanishingIdeal_pow`).
-/

public section

namespace MvPolynomial

/-- If `x i ∈ I ^ w i`, then every monomial evaluates into the power of `I` indexed by its
weighted degree for `w`. -/
theorem aeval_monomial_mem_pow_weight {σ R A : Type*} [CommSemiring R] [CommSemiring A]
    [Algebra R A] {I : Ideal A} {x : σ → A} {w : σ → ℕ} (hx : ∀ i, x i ∈ I ^ w i)
    (c : R) (d : σ →₀ ℕ) : aeval x (monomial d c) ∈ I ^ Finsupp.weight w d := by
  rw [aeval_monomial, Finsupp.weight_apply, Finsupp.sum, Finsupp.prod,
    ← Finset.prod_pow_eq_pow_sum]
  refine Ideal.mul_mem_left _ _ (Ideal.prod_mem_prod fun i _ ↦ ?_)
  rw [Nat.nsmul_eq_mul, mul_comm (d i), pow_mul]
  exact Ideal.pow_mem_pow (hx i) (d i)

/-- If `φ u ∈ I` for every variable `u`, then `aeval φ (monomial γ 1)` lies in `I ^ d` for every
`d ≤ γ.degree`. -/
theorem aeval_monomial_mem_pow {R A σ : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A]
    {I : Ideal A} {φ : σ → A} (hφ : ∀ u, φ u ∈ I) {d : ℕ} {γ : σ →₀ ℕ} (hγ : d ≤ γ.degree) :
    aeval φ (monomial γ (1 : R)) ∈ I ^ d := by
  refine Ideal.pow_le_pow_right hγ ?_
  rw [Finsupp.degree_eq_weight_one]
  exact aeval_monomial_mem_pow_weight (w := 1) (by simpa using hφ) (1 : R) γ

/-- Evaluate a polynomial into `I ^ d` if every monomial in its support has weighted degree
at least `d`, with each variable `i` evaluated in `I ^ w i`. -/
theorem aeval_mem_pow_of_le_weight {σ R A : Type*} [CommSemiring R] [CommSemiring A]
    [Algebra R A] {I : Ideal A} {x : σ → A} {w : σ → ℕ} (hx : ∀ i, x i ∈ I ^ w i)
    {d : ℕ} {p : MvPolynomial σ R} (hp : ∀ m ∈ p.support, d ≤ Finsupp.weight w m) :
    aeval x p ∈ I ^ d := by
  rw [p.as_sum, map_sum]
  exact Submodule.sum_mem _ fun m hm ↦
    Ideal.pow_le_pow_right (hp m hm) (aeval_monomial_mem_pow_weight hx _ _)

/-- **Evaluation of a weighted homogeneous polynomial into powers of an ideal.** Let `φ` be
weighted homogeneous of weight `m` for natural weights `w`, and let `b > 0` with `b * k ≤ m`. If
every coordinate `x i` of nonzero weight lies in the ideal `I`, and every coordinate of weight
greater than `b` lies in `I ^ k`, then `φ(x)` lies in `I ^ k`. -/
theorem IsWeightedHomogeneous.aeval_mem_pow {σ R A : Type*} [CommSemiring R] [CommSemiring A]
    [Algebra R A] {w : σ → ℕ} {φ : MvPolynomial σ R} {m : ℕ} (hφ : φ.IsWeightedHomogeneous w m)
    {I : Ideal A} {x : σ → A} {b k : ℕ} (hb : 0 < b) (hk : b * k ≤ m)
    (hx : ∀ i, w i ≠ 0 → x i ∈ I) (hxk : ∀ i, b < w i → x i ∈ I ^ k) :
    aeval x φ ∈ I ^ k := by
  classical
  -- Measure each coordinate by the power of `I` it is known to lie in: `k` above weight `b`,
  -- `1` for other nonzero weights and `0` for weight zero.
  let e : σ → ℕ := fun i ↦ if b < w i then k else if w i = 0 then 0 else 1
  refine aeval_mem_pow_of_le_weight (w := e) (fun i ↦ ?_) fun s hs ↦ ?_
  · by_cases h1 : b < w i
    · simpa [e, h1] using hxk i h1
    · by_cases h0 : w i = 0
      · simp [e, h0]
      · simpa [e, h1, h0] using hx i h0
  rw [Finsupp.weight_apply, Finsupp.sum]
  by_cases h : ∃ i ∈ s.support, b < w i
  · obtain ⟨i, hi, hbi⟩ := h
    calc k ≤ s i • e i := by
          simpa [e, hbi] using Nat.le_mul_of_pos_left k (Nat.pos_of_ne_zero
            (Finsupp.mem_support_iff.1 hi))
      _ ≤ ∑ j ∈ s.support, s j • e j :=
        Finset.single_le_sum (f := fun j ↦ s j • e j) (fun _ _ ↦ Nat.zero_le _) hi
  · -- Every variable of `s` has weight at most `b`, so `s` has at least `m / b` of them.
    push Not at h
    refine Nat.le_of_mul_le_mul_left ?_ hb
    rw [Finset.mul_sum]
    calc b * k ≤ m := hk
      _ = ∑ i ∈ s.support, s i • w i := by
        rw [← hφ (mem_support_iff.1 hs), Finsupp.weight_apply, Finsupp.sum]
      _ ≤ ∑ i ∈ s.support, b * (s i • e i) := Finset.sum_le_sum fun i hi ↦ by
        by_cases hwi : w i = 0
        · simp [hwi]
        · simpa [e, hwi, (h i hi).not_gt, mul_comm] using Nat.mul_le_mul_left (s i) (h i hi)

end MvPolynomial
