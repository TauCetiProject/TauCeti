/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.MvPolynomial.Homogeneous
import TauCeti.RingTheory.MvPolynomial.WeightedHomogeneous

/-!
# Homogeneous components of substitutions by forms

Substituting forms of a common positive degree `a` for the variables of a polynomial `p` multiplies
degrees by `a`, so the component of degree `a * n` of the result is the substitution of the
component of degree `n` of `p`. This is the case of constant weights of
`MvPolynomial.weightedHomogeneousComponent_aeval`.

## Main results

* `MvPolynomial.homogeneousComponent_mul_aeval`: the component of degree `a * n` of `p(F)` is
  `p_n(F)`.
-/

public section

namespace MvPolynomial

/-- Let `F` be forms of a common degree `a > 0`. The homogeneous component of degree `a * n` of
`p(F)` is `p_n(F)`, where `p_n` is the homogeneous component of degree `n` of `p`. -/
theorem homogeneousComponent_mul_aeval {σ τ R : Type*} [CommSemiring R] {a : ℕ}
    {F : σ → MvPolynomial τ R} (hF : ∀ i, (F i).IsHomogeneous a) (ha : 0 < a) (n : ℕ)
    (p : MvPolynomial σ R) :
    homogeneousComponent (a * n) (aeval F p) = aeval F (homogeneousComponent n p) := by
  have h := weightedHomogeneousComponent_comp_weight (1 : σ → ℕ) (r := AddMonoidHom.mulLeft a)
    (mul_right_injective₀ ha.ne') n p
  have hw : AddMonoidHom.mulLeft a ∘ (1 : σ → ℕ) = fun _ ↦ a := funext fun _ ↦ mul_one a
  rw [hw, AddMonoidHom.coe_mulLeft] at h
  exact (weightedHomogeneousComponent_aeval hF p (a * n)).trans (congrArg (aeval F) h)

end MvPolynomial
