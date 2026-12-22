/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Order.LeftStep
public import Mathlib.Topology.Order.LeftRightNhds

/-!
# Convergence of left steps

Along finite sets that eventually contain every point of a dense set, the left steps
`TauCeti.leftStep (s n) t` converge to `t` strictly from the left, at every time `t ≠ ⊥` that covers
no point. At a time that covers `p` they are equal to `p` as soon as `p ∈ s n`.

In a second-countable order topology the points isolated from the right, among them all the points
covered by another one, form a countable set. A single increasing sequence of finite sets therefore
handles both kinds of times, without any density assumption on the order.

## Main statements

* `TauCeti.tendsto_leftStep_nhdsLT`: convergence of left steps from the left.
* `TauCeti.exists_seq_finset_tendsto_leftStep`: an increasing sequence of finite sets whose left
  steps at `t` converge to `t` from the left if `t ≠ ⊥` covers no point, and are eventually `p` if
  `t` covers `p`.

## Provenance

The argument for the convergence of left steps, and the use of the points isolated from the right,
are adapted from the file `BrownianMotion/StochasticIntegral/LeftLimitProcess.lean` of the
[brownian-motion](https://github.com/RemyDegenne/brownian-motion) project, by Rémy Degenne, at
commit `3d15729500be9c7306cd6afa050b24e05d0d98f5`.
-/

public section

open Filter Set TopologicalSpace
open scoped Topology

namespace TauCeti

variable {ι : Type*} [LinearOrder ι] [OrderBot ι] [TopologicalSpace ι] [OrderTopology ι]

/-- Along finite sets that eventually contain each point of a dense set, the left steps at a time
`t ≠ ⊥` that covers no point converge to `t` strictly from the left. -/
theorem tendsto_leftStep_nhdsLT {α : Type*} {l : Filter α} {s : α → Finset ι} {D : Set ι} {t : ι}
    (hD : Dense D) (hs : ∀ d ∈ D, ∀ᶠ n in l, d ∈ s n) (ht : t ≠ ⊥) (hcov : ∀ p, ¬ p ⋖ t) :
    Tendsto (fun n ↦ leftStep (s n) t) l (𝓝[<] t) := by
  refine tendsto_nhdsWithin_iff.2 ⟨tendsto_order.2 ⟨fun a ha ↦ ?_, fun a ha ↦ ?_⟩,
    .of_forall fun n ↦ leftStep_lt ht⟩
  · obtain ⟨c, hac, hct⟩ := (not_covBy_iff ha).1 (hcov a)
    obtain ⟨d, hdD, hd⟩ := hD.exists_mem_open isOpen_Ioo ⟨c, hac, hct⟩
    filter_upwards [hs d hdD] with n hn
    exact lt_leftStep_iff.2 ⟨d, hn, hd.2, hd.1⟩
  · exact .of_forall fun n ↦ (leftStep_le _ t).trans_lt ha

variable (ι) in
/-- In a second-countable order topology with a bottom element there is an increasing sequence of
finite sets whose left steps at every time `t` are eventually equal to `p` if `t` covers `p`, and
converge to `t` strictly from the left if `t ≠ ⊥` covers no point. -/
theorem exists_seq_finset_tendsto_leftStep [SecondCountableTopology ι] :
    ∃ s : ℕ → Finset ι, Monotone s ∧
      (∀ p t, p ⋖ t → ∀ᶠ n in atTop, leftStep (s n) t = p) ∧
      ∀ t, t ≠ ⊥ → (∀ p, ¬ p ⋖ t) → Tendsto (fun n ↦ leftStep (s n) t) atTop (𝓝[<] t) := by
  obtain ⟨D, hDc, hD⟩ := exists_countable_dense ι
  obtain ⟨f, hf⟩ := (hDc.union (countable_setOfPred_isolated_right (α := ι))).exists_eq_range
    (hD.nonempty.mono subset_union_left)
  have hmem : ∀ d ∈ D ∪ {x | 𝓝[>] x = ⊥}, ∀ᶠ n in atTop, d ∈ (Finset.range n).image f := by
    intro d hd
    obtain ⟨k, rfl⟩ := hf ▸ hd
    filter_upwards [eventually_gt_atTop k] with n hn
    exact Finset.mem_image_of_mem f (Finset.mem_range.2 hn)
  refine ⟨fun n ↦ (Finset.range n).image f,
    fun _ _ h ↦ Finset.image_subset_image (Finset.range_mono h), fun p t hpt ↦ ?_,
    fun t ht hcov ↦ tendsto_leftStep_nhdsLT hD (fun d hd ↦ hmem d (.inl hd)) ht hcov⟩
  filter_upwards [hmem p (.inr (nhdsGT_eq_bot_iff.2 (.inr ⟨t, hpt⟩)))] with n hn
  exact leftStep_eq_of_covBy hn hpt

end TauCeti
