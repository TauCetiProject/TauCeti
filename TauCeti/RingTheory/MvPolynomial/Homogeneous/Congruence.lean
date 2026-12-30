/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.MvPolynomial.Homogeneous

import TauCeti.Data.Finsupp.Multiset
import TauCeti.RingTheory.MvPolynomial.Homogeneous.Basic

/-!
# Congruences between values of homogeneous polynomials

The values of a polynomial at two points that agree modulo an ideal `J` agree modulo `J`
(`MvPolynomial.eval_sub_eval_mem`). If the coordinates of both points lie in an ideal `I` and the
polynomial is homogeneous of degree `ν + 1`, then the values agree modulo the smaller ideal
`J * I ^ ν`, because each monomial has `ν` further factors in `I`. This is the form of the
congruence used to compare powers of ideals.

## Main results

* `MvPolynomial.IsHomogeneous.eval_sub_eval_mem_mul_pow`: the congruence modulo `J * I ^ ν`.
-/

public section

namespace MvPolynomial

/-- Let `x` and `y` be families of elements of an ideal `I` that agree modulo an ideal `J`. The
values at `x` and `y` of a homogeneous polynomial of degree `ν + 1` agree modulo `J * I ^ ν`. -/
theorem IsHomogeneous.eval_sub_eval_mem_mul_pow {ι R : Type*} [CommRing R]
    {I J : Ideal R} {x y : ι → R} (hx : ∀ i, x i ∈ I) (hy : ∀ i, y i ∈ I)
    (hxy : ∀ i, x i - y i ∈ J) {ν : ℕ} {F : MvPolynomial ι R} (hF : F.IsHomogeneous (ν + 1)) :
    F.eval x - F.eval y ∈ J * I ^ ν := by
  -- In each monomial, exchange `x` for `y` one factor at a time.
  have hmon (ν : ℕ) (d : ι →₀ ℕ) (hd : d.degree = ν + 1) :
      eval x (monomial d 1) - eval y (monomial d 1) ∈ J * I ^ ν := by
    induction d using Finsupp.induction_add_single_one generalizing ν with
    | zero => simp at hd
    | add_single_one i e ih =>
      have he : e.degree = ν := by simpa using hd
      have hxe : eval x (monomial e 1) ∈ I ^ ν := (isHomogeneous_monomial 1 he).eval_mem_pow hx
      simp only [monomial_add_single, pow_one, map_mul, eval_X]
      rw [show ∀ a b c d : R, a * b - c * d = (b - d) * a + d * (a - c) by intros; ring]
      refine add_mem (Ideal.mul_mem_mul (hxy i) hxe) ?_
      obtain _ | ν := ν
      · simp [(Finsupp.degree_eq_zero_iff e).mp he]
      · rw [pow_succ', mul_left_comm]
        exact Ideal.mul_mem_mul (hy i) (ih ν he)
  induction hF using MvPolynomial.IsWeightedHomogeneous.induction_on with
  | zero => simp
  | add p q _ _ hp hq => simpa only [map_add, add_sub_add_comm] using add_mem hp hq
  | monomial d r hr =>
    rw [← mul_one r, ← C_mul_monomial, map_mul, map_mul, eval_C, eval_C, ← mul_sub]
    exact Ideal.mul_mem_left _ _ (hmon ν d (by rw [Finsupp.degree_eq_weight_one]; exact hr))

end MvPolynomial
