/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Nat.Count
public import Mathlib.Topology.Order.Basic
import TauCeti.Data.Nat.Count

/-!
# Convergence of the next grid point

Let `g 0 ≤ g 1 ≤ ⋯ ≤ g N` be a finite grid in a linear order and `t ≤ g N`. The first grid point
which is at least `t` is `g j`, where `j` is the number of indices `k < N` with `g k < t`
(`Monotone.le_apply_count`, `Monotone.apply_count_le`). This file shows that it converges to `t`
when the grid is refined.

## Main statements

* `TauCeti.tendsto_apply_count`: along grids which end at `T ≥ t` and eventually meet every interval
  `[t, b)` with `t < b ≤ T`, the first grid point which is at least `t` converges to `t`.
-/

public section

open Filter
open scoped Topology

namespace TauCeti

/-- Let `g i` be monotone grids from which points of every interval `[t, b)` with `b ≤ T` are
eventually taken, and which end at `T ≥ t`. Then the first grid point which is at least `t`
converges to `t`. -/
theorem tendsto_apply_count {α κ : Type*} [LinearOrder α] [TopologicalSpace α]
    [OrderTopology α] {l : Filter κ} {g : κ → ℕ → α} {N : κ → ℕ} {t T : α}
    (hg : ∀ i, Monotone (g i)) (hgN : ∀ i, g i (N i) = T) (htT : t ≤ T)
    (h : ∀ b, t < b → b ≤ T → ∀ᶠ i in l, ∃ k, g i k ∈ Set.Ico t b) :
    Tendsto (fun i ↦ g i (Nat.count (g i · < t) (N i))) l (𝓝 t) := by
  refine tendsto_order.2 ⟨fun a ha ↦ .of_forall fun i ↦
    ha.trans_le ((hg i).le_apply_count (htT.trans (hgN i).ge)), fun b hb ↦ ?_⟩
  rcases le_or_gt b T with hbT | hTb
  · filter_upwards [h b hb hbT] with i ⟨k, hk⟩
    exact ((hg i).apply_count_le hk.1 _).trans_lt hk.2
  · exact .of_forall fun i ↦
      (((hg i).apply_count_le (htT.trans (hgN i).ge) _).trans (hgN i).le).trans_lt hTb

end TauCeti
