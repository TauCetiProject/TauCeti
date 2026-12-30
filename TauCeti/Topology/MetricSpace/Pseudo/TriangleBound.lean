/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Functions satisfying the triangle inequality below a continuous cost

Let `C : X → X → ℝ` be a jointly continuous function vanishing on the diagonal, for instance a
continuous pseudometric. A function `B : X → X → ℝ` satisfying the triangle inequality
`B x w ≤ B x y + B y w` and bounded by `C` is jointly continuous
(`TauCeti.continuous_uncurry_of_triangle_of_le`): by the triangle inequality, `B(x, y)` differs
from `B(x₀, y₀)` by at most the larger of `C(x, x₀) + C(y₀, y)` and `C(x₀, x) + C(y, y₀)`, which
tends to `0` as `x → x₀` and `y → y₀`. Neither `B` nor `C` needs to be symmetric or nonnegative.
-/

public section

open Filter Topology

namespace TauCeti

/-- **Functions below a continuous cost are continuous.** If `C` is jointly continuous and
vanishes on the diagonal, then every function `B` which satisfies the triangle inequality and is
bounded by `C` is jointly continuous. -/
theorem continuous_uncurry_of_triangle_of_le {X : Type*} [TopologicalSpace X] {B C : X → X → ℝ}
    (hC : Continuous (Function.uncurry C)) (hC₀ : ∀ x, C x x = 0)
    (htri : ∀ x y w, B x w ≤ B x y + B y w) (hle : ∀ x y, B x y ≤ C x y) :
    Continuous (Function.uncurry B) := by
  refine continuous_iff_continuousAt.2 fun ⟨x₀, y₀⟩ ↦ ?_
  have h₀ : Tendsto (fun q : X × X ↦ max (C q.1 x₀ + C y₀ q.2) (C x₀ q.1 + C q.2 y₀))
      (𝓝 (x₀, y₀)) (𝓝 0) := by
    have hcont : Continuous fun q : X × X ↦ max (C q.1 x₀ + C y₀ q.2) (C x₀ q.1 + C q.2 y₀) := by
      have hC' : Continuous fun p : X × X ↦ C p.1 p.2 := by
        simpa only [Function.uncurry_def] using hC
      fun_prop
    simpa [hC₀] using hcont.tendsto (x₀, y₀)
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ ↦ dist_nonneg) (fun q ↦ ?_) h₀)
  obtain ⟨x, y⟩ := q
  rw [Function.uncurry_apply_pair, Function.uncurry_apply_pair, Real.dist_eq, abs_le]
  constructor <;> linarith [htri x x₀ y, htri x₀ y₀ y, htri x₀ x y₀, htri x y y₀, hle x x₀,
    hle y₀ y, hle x₀ x, hle y y₀, le_max_left (C x x₀ + C y₀ y) (C x₀ x + C y y₀),
    le_max_right (C x x₀ + C y₀ y) (C x₀ x + C y y₀)]

end TauCeti
