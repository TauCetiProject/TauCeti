/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan Braams, Claude
-/
module

public import Mathlib.Topology.Algebra.Order.Polynomial

/-!
# Limits at infinity of rational functions of nonpositive degree

Mathlib's `Mathlib/Topology/Algebra/Order/Polynomial.lean` computes the limit of `P / Q` at
`+∞` separately when `deg P < deg Q` (the limit is `0`) and when `deg P = deg Q` (the limit is the
quotient of the leading coefficients). This file records the common form for `deg P ≤ deg Q`: the
limit is the coefficient of `P` in the degree of `Q`, divided by the leading coefficient of `Q`.

## Main results

* `Polynomial.div_tendsto_atTop_coeff_natDegree_div_leadingCoeff_of_degree_le`: if
  `deg P ≤ deg Q`, then `P(x) / Q(x) → P_{deg Q} / lc Q` as `x → +∞`.
-/

public section

open Filter
open scoped Topology

namespace Polynomial

variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F] [TopologicalSpace F]
  [OrderTopology F] {P Q : F[X]}

/-- If `deg P ≤ deg Q`, then `P(x) / Q(x)` tends, as `x → +∞`, to the coefficient of `P` in the
degree of `Q` divided by the leading coefficient of `Q`. This limit is `0` when `deg P < deg Q`,
and also when `P = Q = 0`. -/
theorem div_tendsto_atTop_coeff_natDegree_div_leadingCoeff_of_degree_le
    (hdeg : P.degree ≤ Q.degree) :
    Tendsto (fun x ↦ P.eval x / Q.eval x) atTop (𝓝 (P.coeff Q.natDegree / Q.leadingCoeff)) := by
  rcases hdeg.lt_or_eq with hlt | heq
  · rw [coeff_eq_zero_of_degree_lt (hlt.trans_le degree_le_natDegree), zero_div]
    exact div_tendsto_atTop_zero_of_degree_lt hlt
  · rw [← natDegree_eq_of_degree_eq heq, coeff_natDegree]
    exact div_tendsto_atTop_leadingCoeff_div_of_degree_eq heq

end Polynomial
