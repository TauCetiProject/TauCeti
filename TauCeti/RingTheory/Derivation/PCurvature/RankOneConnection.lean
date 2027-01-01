/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Derivation.PCurvature.Matrix

/-!
# Vanishing and additivity of `p`-curvature for rank-one connections

For `ω : Ω[A⁄R]` on a commutative `R`-algebra `A` of prime characteristic `p`, the rank-one
connection `∇_ω(a) = da + a ⊗ ω` has `p`-curvature
`ψ_{p, ∇_ω}(D) = mulLeft (ω(D)^p + D^[p - 1](ω(D)) - ω(D^[p]))`.
This combines the expression for `p`-curvature in [Kat72, (7.1.2.2)] with Jacobson's power formula
in [Kat72, (7.1.2.3)]. Katz assumes that `ω` is closed in §7.1. The computation here does not
require closedness.

We use the pointwise formula `pCurvature_rankOneConnection_apply` from
`PCurvature/Matrix.lean` to test vanishing at `1` and prove additivity in `ω`.

## Main results

* `TauCeti.ModuleConnection.pCurvature_rankOneConnection_eq_zero_iff`: vanishing criterion.
* `TauCeti.ModuleConnection.pCurvature_rankOneConnection_add`: additivity in `ω`.

## References

* [Kat72] Nicholas M. Katz, *Algebraic solutions of differential equations (p-curvature and
  the Hodge filtration)*, Inventiones mathematicae **18** (1972), 1–118, p. 105.
  <https://doi.org/10.1007/BF01389714>
-/

public section

open scoped KaehlerDifferential

namespace TauCeti.ModuleConnection

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]

/-- `ψ_{p, ∇_ω}(D) = 0` iff `ω(D)^p + D^[p - 1](ω(D)) = ω(D^[p])`. -/
theorem pCurvature_rankOneConnection_eq_zero_iff (ω : Ω[A⁄R]) (p : ℕ) [Fact p.Prime] [CharP A p]
    (D : Derivation R A A) :
    ((KaehlerDifferential.D R A).rankOneConnection ω).pCurvature p D = 0 ↔
      D.liftKaehlerDifferential ω ^ p + D^[p - 1] (D.liftKaehlerDifferential ω) =
        (D.pPow p).liftKaehlerDifferential ω := by
  constructor
  · intro h
    simpa only [pCurvature_rankOneConnection_apply, mul_one, LinearMap.zero_apply, sub_eq_zero]
      using LinearMap.congr_fun h 1
  · intro h
    exact LinearMap.ext fun a ↦ by
      rw [pCurvature_rankOneConnection_apply, h, sub_self, zero_mul, LinearMap.zero_apply]

/-- The `p`-curvature of a rank-one connection is additive in `ω`. -/
theorem pCurvature_rankOneConnection_add (ω₁ ω₂ : Ω[A⁄R]) (p : ℕ) [Fact p.Prime] [CharP A p]
    (D : Derivation R A A) :
    ((KaehlerDifferential.D R A).rankOneConnection (ω₁ + ω₂)).pCurvature p D =
      ((KaehlerDifferential.D R A).rankOneConnection ω₁).pCurvature p D +
        ((KaehlerDifferential.D R A).rankOneConnection ω₂).pCurvature p D := by
  refine LinearMap.ext fun a ↦ ?_
  simp only [LinearMap.add_apply, pCurvature_rankOneConnection_apply, map_add, add_pow_char,
    iterate_map_add]
  ring

end TauCeti.ModuleConnection
