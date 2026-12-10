/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.GroupWithZero

/-!
# Ratios in topological groups with zero

* `TauCeti.tendsto_add_two_div_of_tendsto_add_one_div`: if `g(n + 1) / g(n) → r` for an
  eventually nonzero sequence `g`, then `g(n + 2) / g(n) → r * r`.
-/

public section

namespace TauCeti

open Filter in
/-- If the ratios `g(n + 1) / g(n)` of an eventually nonzero sequence in a topological group with
zero tend to `r`, the ratios `g(n + 2) / g(n)` tend to `r * r`. -/
theorem tendsto_add_two_div_of_tendsto_add_one_div {G₀ : Type*} [GroupWithZero G₀]
    [TopologicalSpace G₀] [ContinuousMul G₀] {g : ℕ → G₀} {r : G₀} (hne : ∀ᶠ n in atTop, g n ≠ 0)
    (h : Tendsto (fun n => g (n + 1) / g n) atTop (nhds r)) :
    Tendsto (fun n => g (n + 2) / g n) atTop (nhds (r * r)) := by
  refine ((h.comp (tendsto_add_atTop_nat 1)).mul h).congr' ?_
  filter_upwards [(tendsto_add_atTop_nat 1).eventually hne] with n hn
  exact div_mul_div_cancel₀ hn

end TauCeti
