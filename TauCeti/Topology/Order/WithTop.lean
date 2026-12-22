/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.ConditionallyCompleteLattice.WithTop
public import Mathlib.Topology.Order.LeftRightNhds
public import Mathlib.Topology.Order.WithTop

/-!
# Points isolated from the right and approximations of `⊤` in `WithTop`

Random times take values in `WithTop ι` for a linearly ordered time set `ι` with the order
topology. This file collects three order-topological facts about `WithTop ι` that are used to
handle time sets which are not densely ordered or have a greatest element, such as `ℕ` or a
closed interval.

* `WithTop.biInf_le_coe_iff_of_nhdsGT_eq_bot`: if `i : ι` is isolated from the right, that is
  `𝓝[>] i = ⊥` (equivalently, `i` is a top element or has a successor), then an infimum in
  `WithTop ι` is at most `i` if and only if one of its terms is.
* `WithTop.exists_seq_tendsto_top_eventually_le`: if `atTop` on `ι` is countably generated, there
  is a sequence `T` tending to `⊤` in `WithTop ι` such that, for each `n`, every point close
  enough to `⊤` is at least `T n`. When `ι` is nonempty without a greatest element, `T` is the
  image of a sequence of `ι` tending to `atTop`; when `ι` is empty or has a greatest element, `⊤`
  is isolated in `WithTop ι` and `T` is constantly `⊤`.
* `WithTop.exists_monotone_tendsto_top_min_eq`: if `atTop` on a nonempty `ι` is countably
  generated, there is a nondecreasing sequence `T` tending to `⊤` in `WithTop ι` such that, for each
  `n`, truncating the elements of `ι` at `T n` is truncating them at an element of `ι`.
-/

public section

open Filter Set
open scoped Topology

namespace WithTop

variable {ι : Type*}

/-- If `i` is isolated from the right in `ι` (a top element, or a time with a successor), then an
infimum of elements of `WithTop ι` is at most `i` if and only if one of its terms is. -/
theorem biInf_le_coe_iff_of_nhdsGT_eq_bot [ConditionallyCompleteLinearOrderBot ι]
    [TopologicalSpace ι] [OrderTopology ι] {κ : Type*} {s : Set κ} {f : κ → WithTop ι} {i : ι}
    (hi : 𝓝[>] i = ⊥) : ⨅ n ∈ s, f n ≤ i ↔ ∃ n ∈ s, f n ≤ i := by
  obtain ⟨b, hb⟩ : ∃ b : WithTop ι, (i : WithTop ι) ⋖ b := by
    rcases nhdsGT_eq_bot_iff.1 hi with h | ⟨j, hj⟩
    · exact ⟨⊤, covBy_top_iff.2 ⟨i, rfl, h.isMax⟩⟩
    · exact ⟨j, coe_covBy_coe.2 hj⟩
  simp only [hb.le_iff_lt_left, lt_biInf_iff]

/-- If `atTop` on `ι` is countably generated, there is a sequence `T` tending to `⊤` in
`WithTop ι` such that, for each `n`, every point close enough to `⊤` is at least `T n`. -/
theorem exists_seq_tendsto_top_eventually_le [LinearOrder ι] [TopologicalSpace ι]
    [OrderTopology ι] [(atTop : Filter ι).IsCountablyGenerated] :
    ∃ T : ℕ → WithTop ι, Tendsto T atTop (𝓝 ⊤) ∧ ∀ n, ∀ᶠ x in 𝓝 ⊤, T n ≤ x := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · refine ⟨fun _ ↦ ⊤, tendsto_const_nhds, fun _ ↦ .of_forall fun x ↦ ?_⟩
    induction x with
    | top => exact le_rfl
    | coe y => exact hι.elim y
  by_cases hmax : ∃ m : ι, IsMax m
  · obtain ⟨m, hm⟩ := hmax
    refine ⟨fun _ ↦ ⊤, tendsto_const_nhds, fun _ ↦ ?_⟩
    filter_upwards [lt_mem_nhds (coe_lt_top m)] with x hx
    induction x with
    | top => exact le_rfl
    | coe y => exact absurd (coe_lt_coe.1 hx) hm.not_lt
  · have : NoMaxOrder ι := ⟨fun a ↦ not_isMax_iff.1 fun ha ↦ hmax ⟨a, ha⟩⟩
    obtain ⟨T, -, hT⟩ := exists_seq_monotone_tendsto_atTop_atTop ι
    exact ⟨fun n ↦ T n, tendsto_coe_atTop.comp hT,
      fun n ↦ (lt_mem_nhds (coe_lt_top (T n))).mono fun _ ↦ le_of_lt⟩

/-- If `atTop` on a nonempty `ι` is countably generated, there is a nondecreasing sequence `T`
tending to `⊤` in `WithTop ι` such that, for each `n`, taking the minimum with `T n` is taking the
minimum with an element of `ι`. If `ι` has a greatest element, `T` is constantly `⊤`. -/
theorem exists_monotone_tendsto_top_min_eq [LinearOrder ι] [TopologicalSpace ι]
    [OrderTopology ι] [Nonempty ι] [(atTop : Filter ι).IsCountablyGenerated] :
    ∃ T : ℕ → WithTop ι, Monotone T ∧ Tendsto T atTop (𝓝 ⊤) ∧
      ∀ n, ∃ w : ι, ∀ t : ι, min (t : WithTop ι) (T n) = (min w t : ι) := by
  by_cases hmax : ∃ m : ι, IsMax m
  · obtain ⟨m, hm⟩ := hmax
    exact ⟨fun _ ↦ ⊤, monotone_const, tendsto_const_nhds,
      fun _ ↦ ⟨m, fun t ↦ by rw [min_eq_left le_top, min_eq_right (hm.isTop t)]⟩⟩
  · have : NoMaxOrder ι := ⟨fun a ↦ not_isMax_iff.1 fun ha ↦ hmax ⟨a, ha⟩⟩
    obtain ⟨T, hT, hTtop⟩ := exists_seq_monotone_tendsto_atTop_atTop ι
    exact ⟨fun n ↦ T n, coe_mono.comp hT, tendsto_coe_atTop.comp hTtop,
      fun n ↦ ⟨T n, fun t ↦ by rw [← coe_min, min_comm]⟩⟩

end WithTop
