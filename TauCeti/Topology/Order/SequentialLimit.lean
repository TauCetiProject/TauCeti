/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Order.OrderClosed
import Mathlib.Order.OrderIsoNat

/-!
# One-sided limits along monotone sequences

In a first-countable linear order, a function `f` tends to a filter `l` from the left of `a` as
soon as `f (u n)` tends to `l` for every nondecreasing sequence `u` of points smaller than `a`
tending to `a`. The order need not be dense and `f` need not be monotone. This is the form in which
countable additivity of a measure, known along monotone sequences of sets, gives one-sided limits.

## Main results

* `TauCeti.tendsto_nhdsLT_of_forall_monotone`: limits from the left, tested on nondecreasing
  sequences.
* `TauCeti.tendsto_nhdsGT_of_forall_antitone`: limits from the right, tested on nonincreasing
  sequences.
-/

public section

open Filter Set
open scoped Topology

namespace TauCeti

variable {α β : Type*} [LinearOrder α] [TopologicalSpace α] [FirstCountableTopology α]
  {f : α → β} {l : Filter β} {a : α}

/-- A function tends to `l` from the left of `a` if it does so along every nondecreasing sequence
of points smaller than `a` which tends to `a`. -/
theorem tendsto_nhdsLT_of_forall_monotone [ClosedIicTopology α]
    (h : ∀ u : ℕ → α, Monotone u → (∀ n, u n < a) → Tendsto u atTop (𝓝 a) →
      Tendsto (fun n ↦ f (u n)) atTop l) :
    Tendsto f (𝓝[<] a) l := by
  refine tendsto_of_subseq_tendsto fun u hu ↦ ?_
  obtain ⟨hu_lim, hu_lt⟩ := tendsto_nhdsWithin_iff.1 hu
  obtain ⟨N, hN⟩ := eventually_atTop.1 hu_lt
  obtain ⟨g, hg⟩ := exists_increasing_or_nonincreasing_subseq (· ≤ ·) fun n ↦ u (n + N)
  have hlt (n : ℕ) : u (g n + N) < a := hN _ (Nat.le_add_left N _)
  have hlim : Tendsto (fun n ↦ u (g n + N)) atTop (𝓝 a) :=
    hu_lim.comp ((tendsto_add_atTop_nat N).comp g.strictMono.tendsto_atTop)
  refine ⟨fun n ↦ g n + N, h _ (monotone_nat_of_le_succ fun n ↦ ?_) hlt hlim⟩
  refine hg.resolve_right (fun hg ↦ ?_) n (n + 1) n.lt_succ_self
  -- a decreasing sequence of points smaller than `a` does not tend to `a`
  obtain ⟨m, hm, hm0⟩ :=
    ((hlim.eventually_const_lt (hlt 0)).and (eventually_gt_atTop 0)).exists
  exact hg 0 m hm0 hm.le

/-- A function tends to `l` from the right of `a` if it does so along every nonincreasing sequence
of points larger than `a` which tends to `a`. -/
theorem tendsto_nhdsGT_of_forall_antitone [ClosedIciTopology α]
    (h : ∀ u : ℕ → α, Antitone u → (∀ n, a < u n) → Tendsto u atTop (𝓝 a) →
      Tendsto (fun n ↦ f (u n)) atTop l) :
    Tendsto f (𝓝[>] a) l :=
  tendsto_nhdsLT_of_forall_monotone (α := αᵒᵈ) (f := f ∘ OrderDual.ofDual)
    fun u hu ↦ h (OrderDual.ofDual ∘ u) fun _ _ hmn ↦ hu hmn

end TauCeti
