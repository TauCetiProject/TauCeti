/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.FormalGroup.Logarithm.Basic
public import TauCeti.RingTheory.PowerSeries.Taylor
import TauCeti.RingTheory.PowerSeries.OpenDisc.Eval
import TauCeti.RingTheory.PowerSeries.Order

/-!
# Taylor order of integral formal logarithms

For a formal group law over a commutative ring, a bounded coefficient map into a complete
normed commutative ring gives a unit value for the invariant differential on the open unit
ball (`FormalGroup.isUnit_evalAt_invariantDifferential`).

If the target is also a nontrivial rational algebra, `FormalGroup.order_taylor_log_eq_one_iff`
characterizes vanishing of `PowerSeries.evalAt` of the logarithm by order one of its
`PowerSeries.taylor` series. Since `evalAt` uses a totalized sum, it also vanishes for a
divergent series. The analytic simple-zero interpretation requires convergence.
For a complete normed field with a rational algebra structure and coefficient image in
the closed unit ball, `FormalGroup.summable_coeff_log_mul_pow` gives convergence on the
open unit ball.

## References

* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*,
  proof of Proposition II.2.3, pp. 60–61 (multiplicity of logarithm zeros).
-/

public section

namespace FormalGroup

open PowerSeries

variable {R : Type*} [CommRing R] {A : Type*} [NormedCommRing A] [CompleteSpace A]
    (F : FormalGroup R) (f : R →+* A) (hf : BddAbove (Set.range fun x ↦ ‖f x‖)) {a : A}

include hf

/-- If the coefficient map has bounded image in a complete normed commutative ring,
the invariant differential has unit coefficient at every point of the open unit ball. -/
theorem isUnit_evalAt_invariantDifferential (ha : ‖a‖ < 1) :
    IsUnit ((F.map f).invariantDifferential.evalAt a) := by
  rw [← F.map_invariantDifferential f]
  exact isUnit_evalAt_map_of_isUnit hf
    (isUnit_iff_exists_inv.mpr ⟨_, F.invariantDifferential_mul_subst_pderiv⟩) ha

/-- For a coefficient map with bounded image in a nontrivial complete normed commutative
rational algebra and a point of norm less than one, the Taylor order of the formal logarithm
is one exactly when its totalized evaluation vanishes. -/
@[simp]
theorem order_taylor_log_eq_one_iff [Algebra ℚ A] [Nontrivial A] (ha : ‖a‖ < 1) :
    (taylor a (F.map f).log).order = 1 ↔ (F.map f).log.evalAt a = 0 := by
  rw [order_eq_one_iff, coeff_taylor, hasseDeriv_one_apply, derivative_log,
    constantCoeff_taylor]
  exact and_iff_right (F.isUnit_evalAt_invariantDifferential f hf ha).ne_zero

end FormalGroup
