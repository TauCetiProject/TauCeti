/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Polynomial.ContentIdeal
public import Mathlib.RingTheory.Valuation.ValuationRing
import TauCeti.RingTheory.Polynomial.ContentIdeal
import TauCeti.RingTheory.Valuation.ValuationRing.Polynomial

/-!
# The content ideal over a valuation ring

Over a valuation ring `A` the content ideal is multiplicative: `c(f * g) = c(f) * c(g)` for all
`f g : A[X]`. Write `f = C a * f₁` and `g = C b * g₁`, where `f₁` and `g₁` have a coefficient
equal to `1`. Then `c(f₁) = c(g₁) = A`, so `c(f₁ * g₁) = A` by Gauss's lemma
`Polynomial.contentIdeal_mul_eq_top_of_contentIdeal_eq_top`, and both sides are `(a * b)`.

## Main statements

* `ValuationRing.contentIdeal_mul`: over a valuation ring, the content ideal of a product is the
  product of the content ideals.

## References

* H. Lombardi and C. Quitté, *Commutative algebra: constructive methods. Finite projective
  modules*, [arXiv:1605.04832v4](https://arxiv.org/abs/1605.04832v4): Exercises VIII-9 and
  VIII-12 (p. 475) with their solutions (pp. 481-483).
-/

public section

open Polynomial Ideal

namespace ValuationRing

variable {A : Type*} [CommRing A] [IsDomain A] [ValuationRing A]

/-- Over a valuation ring, the content ideal of `f * g` is the product of the content ideals of
`f` and `g`. -/
theorem contentIdeal_mul (f g : A[X]) :
    (f * g).contentIdeal = f.contentIdeal * g.contentIdeal := by
  rcases eq_or_ne f 0 with rfl | hf
  · simp
  rcases eq_or_ne g 0 with rfl | hg
  · simp
  obtain ⟨a, -, f₁, ⟨i, hi⟩, rfl⟩ := exists_coeff_eq_one_and_eq_C_mul hf
  obtain ⟨b, -, g₁, ⟨j, hj⟩, rfl⟩ := exists_coeff_eq_one_and_eq_C_mul hg
  -- A coefficient equal to `1` makes the content ideal the whole ring.
  have hf₁ : f₁.contentIdeal = ⊤ :=
    eq_top_of_isUnit_mem _ (coeff_mem_contentIdeal f₁ i) (by rw [hi]; exact isUnit_one)
  have hg₁ : g₁.contentIdeal = ⊤ :=
    eq_top_of_isUnit_mem _ (coeff_mem_contentIdeal g₁ j) (by rw [hj]; exact isUnit_one)
  rw [mul_mul_mul_comm, ← C_mul, contentIdeal_C_mul, contentIdeal_C_mul, contentIdeal_C_mul,
    contentIdeal_mul_eq_top_of_contentIdeal_eq_top hf₁ hg₁, hf₁, hg₁, mul_top, mul_top, mul_top,
    span_singleton_mul_span_singleton]

end ValuationRing
