/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Archimedean.Basic

import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Topology.Algebra.Order.Archimedean
import Mathlib.Topology.Algebra.Order.Field

/-!
# Quadratic polynomials that are nonnegative at the rational numbers

Mathlib's `discrim_le_zero` bounds the discriminant of a quadratic polynomial that is nonnegative on
a whole linearly ordered field. If the field is Archimedean, then the rational numbers are dense in
it for the order topology, and nonnegativity at the rational numbers is enough. Only countably many
inequalities are then needed, so they may each hold outside a null set that depends on the rational
number. This is how pointwise Cauchy–Schwarz inequalities are obtained for bilinear operations that
are only defined almost everywhere, such as `(u, v) ↦ E[u v | m]`.

## Main results

* `TauCeti.sq_le_mul_of_forall_rat_nonneg`: if `0 ≤ a + 2 q b + q² c` for every rational `q`, then
  `b ^ 2 ≤ a * c`.

## Provenance

Adapted from brownian-motion (https://github.com/RemyDegenne/brownian-motion), commit
`3d15729500be9c7306cd6afa050b24e05d0d98f5`, Apache 2.0, Copyright (c) 2026 Rémy Degenne: file
`BrownianMotion/SquareIntegrable/KunitaWatanabe.lean` by Rémy Degenne, declaration
`sq_le_mul_of_forall_rat`, which is the case of the real numbers.
-/

public section

namespace TauCeti

/-- If `a + 2 q b + q² c` is nonnegative for every rational `q`, then `b ^ 2 ≤ a * c`. The
coefficients lie in an Archimedean ordered field, for instance `ℝ`. -/
theorem sq_le_mul_of_forall_rat_nonneg {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [Archimedean K] {a b c : K}
    (h : ∀ q : ℚ, 0 ≤ a + 2 * q * b + q ^ 2 * c) : b ^ 2 ≤ a * c := by
  -- the order topology is only used in the proof, for the density of the rational numbers
  let : TopologicalSpace K := Preorder.topology K
  have : OrderTopology K := ⟨rfl⟩
  have key (x : K) : 0 ≤ c * (x * x) + 2 * b * x + a := by
    refine Rat.denseRange_cast.induction_on (p := fun x : K ↦ 0 ≤ c * (x * x) + 2 * b * x + a) x
      (isClosed_le continuous_const (by fun_prop)) fun q ↦ ?_
    linarith [h q]
  have := discrim_le_zero key
  rw [discrim] at this
  linarith

end TauCeti
