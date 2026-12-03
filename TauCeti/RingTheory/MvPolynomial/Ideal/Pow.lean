/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.MvPolynomial.Ideal
import TauCeti.RingTheory.MvPolynomial.Ideal

/-!
# Polynomial evaluation into ideal powers

If a family `φ : σ → A` of elements of an `R`-algebra `A` takes values in an ideal `I : Ideal A`,
then evaluating any monomial of total degree at least `d` at `φ` lands in `I ^ d`.
More generally, a variable may be sent into a specified power of `I`. A lower bound on the
weighted degrees of the monomials gives a lower bound on the ideal-adic order of the evaluated
polynomial. Variables evaluated at arbitrary elements can be given weight zero.

## Main results

* `MvPolynomial.aeval_monomial_mem_pow`: substituting elements of an ideal `I` into a unit monomial
  of total degree at least `d` produces an element of `I ^ d`.
* `MvPolynomial.aeval_monomial_mem_pow_weight`: evaluation of a monomial into the ideal power
  given by its weighted degree.
* `MvPolynomial.aeval_mem_pow_of_le_weight`: evaluation of a polynomial into an ideal power
  given a lower bound on the weighted degrees of its monomials.

## References

* L. Alpöge and L. Sernau, grh-lean (<https://github.com/lsernau/grh-lean>, Apache 2.0,
  Copyright 2026 Anthropic, PBC), `src/Lib/General/Algebra/MultivariatePolynomials.lean`
  (`New.exists_le_weight_of_mem_vanishingIdeal_pow`).
-/

public section

namespace MvPolynomial

/-- If `φ u ∈ I` for every variable `u`, then `aeval φ (monomial γ 1)` lies in `I ^ d` for every
`d ≤ γ.degree`. -/
theorem aeval_monomial_mem_pow {R A σ : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A]
    {I : Ideal A} {φ : σ → A} (hφ : ∀ u, φ u ∈ I) {d : ℕ} {γ : σ →₀ ℕ} (hγ : d ≤ γ.degree) :
    aeval φ (monomial γ (1 : R)) ∈ I ^ d := by
  rcases subsingleton_or_nontrivial R with _ | _
  · simp [Subsingleton.elim (1 : R) 0]
  have h_vars : idealOfVars σ R ≤ I.comap (aeval φ) := by
    rw [← Ideal.map_le_iff_le_comap, map_aeval_idealOfVars, Ideal.span_le]
    rintro _ ⟨u, rfl⟩
    exact hφ u
  exact Ideal.le_comap_pow (aeval φ) d
    (Ideal.pow_right_mono h_vars d ((monomial_mem_pow_idealOfVars_iff d γ one_ne_zero).2 hγ))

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

/-- Evaluate a polynomial into `I ^ d` if every monomial in its support has weighted degree
at least `d`, with each variable `i` evaluated in `I ^ w i`. -/
theorem aeval_mem_pow_of_le_weight {σ R A : Type*} [CommSemiring R] [CommSemiring A]
    [Algebra R A] {I : Ideal A} {x : σ → A} {w : σ → ℕ} (hx : ∀ i, x i ∈ I ^ w i)
    {d : ℕ} {p : MvPolynomial σ R} (hp : ∀ m ∈ p.support, d ≤ Finsupp.weight w m) :
    aeval x p ∈ I ^ d := by
  rw [p.as_sum, map_sum]
  exact Submodule.sum_mem _ fun m hm ↦
    Ideal.pow_le_pow_right (hp m hm) (aeval_monomial_mem_pow_weight hx _ _)

end MvPolynomial
