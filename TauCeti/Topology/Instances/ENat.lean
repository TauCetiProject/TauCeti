/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Instances.ENat
public import Mathlib.Topology.MetricSpace.Polish
import Mathlib.Data.ENat.Lattice
import TauCeti.Topology.Frontier
import TauCeti.Topology.MetricSpace.Polish.LocallyCompact

/-!
# The topology of `ℕ∞`: finite thresholds

In the order topology of `ℕ∞` every natural number is isolated and the thresholds `n ≤ x`
form a neighbourhood basis at `⊤`. So a ray `[a, ⊤]` with `a` finite is both open and closed, and a
limit in `ℕ∞` is detected by comparison with the natural numbers.

## Main statements

* `ENat.polishSpace`: `ℕ∞` is a Polish space.
* `ENat.isClopen_Ici`: the ray `[a, ⊤]` is clopen for `a ≠ ⊤`.
* `ENat.tendsto_nhds_iff_natCast_le`: a function tends to `a` in `ℕ∞` exactly when, for each
  natural number `n`, it eventually lies on the same side of the threshold `n` as `a`.
-/

public section

open Filter Set
open scoped Topology

namespace ENat

/-- The order topology of `ℕ∞` is Polish. -/
instance polishSpace : PolishSpace ℕ∞ :=
  TauCeti.polishSpace_of_compactIccSpace ℕ∞

/-- For `a ≠ ⊤` the ray `[a, ⊤]` is open and closed in `ℕ∞`. For `a = ⊤` it is the closed set
`{⊤}`, which is not open. -/
theorem isClopen_Ici {a : ℕ∞} (ha : a ≠ ⊤) : IsClopen (Ici a) := by
  refine ⟨isClosed_Ici, ?_⟩
  rw [← Set.Ioi_union_left]
  exact isOpen_Ioi.union (ENat.isOpen_singleton ha)

/-- A function tends to `a` in `ℕ∞` exactly when, for each natural number `n`, the condition
`n ≤ f x` eventually has the truth value of `n ≤ a`. Here `a` may be `⊤`. -/
theorem tendsto_nhds_iff_natCast_le {α : Type*} {l : Filter α} {f : α → ℕ∞} {a : ℕ∞} :
    Tendsto f l (𝓝 a) ↔ ∀ n : ℕ, ∀ᶠ x in l, ((n : ℕ∞) ≤ f x ↔ (n : ℕ∞) ≤ a) := by
  constructor
  · intro h n
    have ha : a ∉ frontier (Ici (n : ℕ∞)) := by
      simp [(isClopen_Ici (natCast_ne_top n)).frontier_eq]
    exact h.eventually (TauCeti.notMem_frontier_iff_eventually.1 ha)
  · intro h
    by_cases ha : a = ⊤
    · subst ha
      rw [tendsto_nhds_top_iff_natCast_lt]
      intro n
      filter_upwards [h (n + 1)] with x hx
      simpa [ENat.natCast_add_one_le_iff] using hx.2 le_top
    · lift a to ℕ using ha
      rw [nhds_natCast, tendsto_pure]
      filter_upwards [h a, h (a + 1)] with x hxm hxm1
      have h1 : (a : ℕ∞) ≤ f x := hxm.2 le_rfl
      have h2 : f x < (a : ℕ∞) + 1 := by
        refine lt_of_not_ge fun hge ↦ ?_
        have hle : a + 1 ≤ a := Nat.cast_le.1 (hxm1.1 (by simpa using hge))
        omega
      exact le_antisymm (ENat.lt_natCast_add_one_iff.1 h2) h1

end ENat
