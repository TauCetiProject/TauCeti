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
# Simple zeros of integral formal logarithms

Let `F` be a formal group law over a commutative ring and let `f` map the coefficients
into the closed unit ball of a complete normed commutative ring. At every point of
the open unit ball, `FormalGroup.isUnit_evalAt_invariantDifferential` gives a unit
value for the coefficient of the invariant differential. For a nontrivial target
with a rational algebra structure, `FormalGroup.order_taylor_log_eq_one_iff`
characterizes zeros of the logarithm by Taylor order one.

## References

* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*,
  proof of Proposition II.2.3, pp. 60–61 (multiplicity of logarithm zeros).
-/

public section

namespace FormalGroup

open PowerSeries

variable {R : Type*} [CommRing R] {A : Type*} [NormedCommRing A] [CompleteSpace A]
    (F : FormalGroup R) (f : R →+* A) (hf : ∀ x, ‖f x‖ ≤ 1) {a : A}

include hf

/-- If the image of the coefficient ring lies in the closed unit ball, the invariant
differential has unit coefficient at every point of the open unit ball. -/
theorem isUnit_evalAt_invariantDifferential (ha : ‖a‖ < 1) :
    IsUnit ((F.map f).invariantDifferential.evalAt a) := by
  have disc (g : PowerSeries R) : (PowerSeries.map f g).OnOpenDisc 1 := by
    refine onOpenDisc_of_bddAbove_norm_coeff ⟨1, ?_⟩
    rintro _ ⟨n, rfl⟩
    simpa only [coeff_map] using hf (coeff n g)
  rw [← F.map_invariantDifferential f]
  have h : ∃ g, F.invariantDifferential * g = 1 :=
    ⟨_, F.invariantDifferential_mul_subst_pderiv⟩
  obtain ⟨g, hg⟩ := h
  refine isUnit_iff_exists_inv.mpr ⟨(PowerSeries.map f g).evalAt a, ?_⟩
  rw [← (disc _).evalAt_mul (disc _) ha, ← map_mul, hg, map_one, evalAt_one]

/-- Over a nontrivial complete normed commutative rational algebra, if the coefficient
map lands in the closed unit ball, the Taylor order of the logarithm at any point
of the open unit ball is one exactly when its value is zero. -/
@[simp]
theorem order_taylor_log_eq_one_iff [Algebra ℚ A] [Nontrivial A] (ha : ‖a‖ < 1) :
    (taylor a (F.map f).log).order = 1 ↔ (F.map f).log.evalAt a = 0 := by
  rw [order_eq_one_iff, coeff_taylor, hasseDeriv_one_apply, derivative_log,
    constantCoeff_taylor]
  exact and_iff_right (F.isUnit_evalAt_invariantDifferential f hf ha).ne_zero

end FormalGroup
