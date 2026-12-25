/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Order.Group
public import Mathlib.Topology.Order.MonotoneConvergence
import TauCeti.Algebra.Order.Group.MinMax

/-!
# Telescoping comparison of convergent sequences and right shifts

Two sequences `f g : ℕ → α` in an ordered topological additive group that tend to the same limit
can be compared through their decrements: if from index `m` on every decrement
`f n - f (n + 1)` is at most the corresponding decrement `g n - g (n + 1)`, then `f m ≤ g m`.
Indeed `g n - f n` is then antitone from `m` on and tends to `0`, so it is nonnegative. This is
the usual way to turn a bound on consecutive differences into a bound on the terms, for instance
for the error term of an asymptotic expansion whose limit is known.

It also records that a translation `u ↦ c + u` maps the right neighbourhoods of `0` to the right
neighbourhoods of `c`, the change of variables `t = c + u` used to move a one-sided limit at `c`
to one at `0`.

Clipping `x` to the symmetric interval `[-M, M]` converges to `x` as the height `M` grows, since
it is `x` itself once `|x| ≤ M`. This is how a bounded truncation of the identity is removed in a
limit, for instance by dominated convergence.

## Main results

* `TauCeti.le_of_tendsto_of_sub_succ_le` — the telescoping comparison above.
* `TauCeti.tendsto_const_add_nhdsGT_zero` — `u ↦ c + u` maps `𝓝[>] 0` into `𝓝[>] c`.
* `TauCeti.tendsto_max_neg_min_atTop` — `max (-M) (min M x) → x` as `M → ∞`.
-/

public section

open Filter Topology

namespace TauCeti

variable {α : Type*} [AddCommGroup α] [PartialOrder α] [IsOrderedAddMonoid α] [TopologicalSpace α]
  [OrderClosedTopology α] [ContinuousSub α]

/-- **Telescoping comparison.** If `f` and `g` tend to the same limit and every decrement of `f`
from index `m` on is at most the corresponding decrement of `g`, then `f m ≤ g m`. -/
theorem le_of_tendsto_of_sub_succ_le {f g : ℕ → α} {m : ℕ} {a : α} (hf : Tendsto f atTop (𝓝 a))
    (hg : Tendsto g atTop (𝓝 a)) (h : ∀ n, m ≤ n → f n - f (n + 1) ≤ g n - g (n + 1)) :
    f m ≤ g m := by
  have hanti : Antitone fun k ↦ g (k + m) - f (k + m) := antitone_nat_of_succ_le fun k ↦ by
    have := h (k + m) (Nat.le_add_left m k)
    rw [Nat.add_right_comm, sub_le_sub_iff, add_comm (g _)]
    rwa [sub_le_sub_iff] at this
  have hlim : Tendsto (fun k ↦ g (k + m) - f (k + m)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (hg.sub hf).comp (tendsto_add_atTop_nat m)
  simpa using hanti.le_of_tendsto hlim 0

/-- The translation `u ↦ c + u` maps the right neighbourhoods of `0` into those of `c`. It needs
only a continuous addition that is strictly monotone in its right argument. -/
theorem tendsto_const_add_nhdsGT_zero {β : Type*} [AddZeroClass β] [Preorder β]
    [AddLeftStrictMono β] [TopologicalSpace β] [ContinuousAdd β] (c : β) :
    Tendsto (c + ·) (𝓝[>] 0) (𝓝[>] c) :=
  tendsto_nhdsWithin_iff.2 ⟨((continuous_const.add continuous_id).tendsto' 0 c
    (add_zero c)).mono_left nhdsWithin_le_nhds,
    eventually_nhdsWithin_of_forall fun _ ↦ lt_add_of_pos_right c⟩

/-- Clipping to the symmetric interval `[-M, M]` tends to the identity as the height `M` grows:
`max (-M) (min M x) = x` as soon as `|x| ≤ M`. No compatibility between the order and the
topology is needed. -/
theorem tendsto_max_neg_min_atTop {β : Type*} [AddCommGroup β] [LinearOrder β]
    [IsOrderedAddMonoid β] [TopologicalSpace β] (x : β) :
    Tendsto (fun M ↦ max (-M) (min M x)) atTop (𝓝 x) :=
  tendsto_const_nhds.congr' <| (eventually_ge_atTop |x|).mono fun _ hM ↦
    (max_neg_min_eq_self_of_abs_le hM).symm

end TauCeti
