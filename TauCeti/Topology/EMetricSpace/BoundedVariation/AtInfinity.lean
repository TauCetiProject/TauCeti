/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.EMetricSpace.BoundedVariation

/-!
# Total variation and limits at infinity

The distance from a value `f x` to the limit of `f` at `+∞` is at most the variation of `f` on
`[x, ∞)`, and likewise at `-∞`. If `f` has the same limit `c` at both ends, the two estimates add
up: the variation of `f` pays twice for the distance between `f x` and `c`.

## Main results

* `eVariationOn.edist_le_of_tendsto_atTop`, `eVariationOn.edist_le_of_tendsto_atBot`: the
  one-sided estimates.
* `eVariationOn.two_mul_edist_le_of_tendsto`: `2 * edist (f x) c ≤ eVariationOn f univ` if `f`
  tends to `c` at both ends.
-/

public section

open Filter Set
open scoped Topology

namespace eVariationOn

variable {α E : Type*} [LinearOrder α] [PseudoEMetricSpace E] {f : α → E} {c : E}

/-- The distance from `f x` to the limit of `f` at `+∞` is at most the variation of `f` on
`[x, ∞)`. -/
theorem edist_le_of_tendsto_atTop (h : Tendsto f atTop (𝓝 c)) (x : α) :
    edist (f x) c ≤ eVariationOn f (Ici x) := by
  have : Nonempty α := ⟨x⟩
  refine le_of_tendsto (tendsto_const_nhds.edist h) ?_
  filter_upwards [Ici_mem_atTop x] with y hy using eVariationOn.edist_le f self_mem_Ici hy

/-- The distance from `f x` to the limit of `f` at `-∞` is at most the variation of `f` on
`(-∞, x]`. -/
theorem edist_le_of_tendsto_atBot (h : Tendsto f atBot (𝓝 c)) (x : α) :
    edist (f x) c ≤ eVariationOn f (Iic x) := by
  have : Nonempty α := ⟨x⟩
  refine le_of_tendsto (tendsto_const_nhds.edist h) ?_
  filter_upwards [Iic_mem_atBot x] with y hy using eVariationOn.edist_le f self_mem_Iic hy

/-- If `f` tends to `c` at both ends, its variation is at least twice the distance from any of its
values to `c`. -/
theorem two_mul_edist_le_of_tendsto (hbot : Tendsto f atBot (𝓝 c)) (htop : Tendsto f atTop (𝓝 c))
    (x : α) : 2 * edist (f x) c ≤ eVariationOn f univ := by
  rw [two_mul, ← Iic_union_Ici (a := x), eVariationOn.union f isGreatest_Iic isLeast_Ici]
  exact add_le_add (edist_le_of_tendsto_atBot hbot x) (edist_le_of_tendsto_atTop htop x)

end eVariationOn
