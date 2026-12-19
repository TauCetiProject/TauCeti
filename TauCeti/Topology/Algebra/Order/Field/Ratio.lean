/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Order.Field

import Mathlib.Tactic.FieldSimp

/-!
# Comparing two scales whose ratio tends to zero

Let `εₙ` and `κₙ` be two families of scales along a filter, with `κₙ` eventually positive and
`εₙ / κₙ → 0⁺`, so that `εₙ` is eventually negligible compared with `κₙ`. Then any fixed multiple
`K εₙ` is eventually at most any fixed positive multiple `r κₙ`
(`TauCeti.eventually_mul_le_mul_of_tendsto_div`). With `κₙ = 1` this is the statement that `K εₙ`
is eventually at most `r` when `εₙ → 0⁺`.

Such scales arise when a sequence of maps is rescaled twice, by outer scales `κₙ` and by finer
scales `εₙ` inside the outer rescaling, as for two consecutive levels of a bubble tree: an annulus
`K εₙ ≤ |w - sₙ| ≤ r κₙ` between the two scales is eventually nonempty.
-/

public section

namespace TauCeti

open Filter Topology

/-- If `εₙ / κₙ` tends to `0` from above and `κₙ` is eventually positive, then `K εₙ` is
eventually at most `r κₙ`, for any `K` and any `r > 0`. -/
theorem eventually_mul_le_mul_of_tendsto_div {𝕜 ι : Type*} [Field 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] [TopologicalSpace 𝕜] [OrderTopology 𝕜] {l : Filter ι} {ε κ : ι → 𝕜}
    (hεκ : Tendsto (fun n ↦ ε n / κ n) l (𝓝[>] 0)) (hκ : ∀ᶠ n in l, 0 < κ n) (K : 𝕜) {r : 𝕜}
    (hr : 0 < r) : ∀ᶠ n in l, K * ε n ≤ r * κ n := by
  filter_upwards [((tendsto_nhds_of_tendsto_nhdsWithin hεκ).const_mul K).eventually_le_const
    (by rwa [mul_zero]), hκ] with n hn hκn
  calc K * ε n = K * (ε n / κ n) * κ n := by field_simp
    _ ≤ r * κ n := mul_le_mul_of_nonneg_right hn hκn.le

end TauCeti
