/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.EMetricSpace.BoundedVariation

/-!
# Approximation of the variation from the left

Let `f` be a function on a linear order, with values in an extended pseudometric space, and let `s`
be a set of points. For a point `x` of `s`, the variation of `f` on `s ∩ (-∞, x]` can be read off
the variations on `s ∩ (-∞, y]` for the points `y < x` of `s`, once the last increment
`edist (f y) (f x)` is added:

* if `p` is the last point of `s` before `x`, then the variation up to `x` is the variation up to
  `p` plus `edist (f p) (f x)` (`eVariationOn.inter_Iic_eq_add_edist_of_isGreatest`);
* as `y` tends to `x` from the left in `s`, the variation up to `y` plus `edist (f y) (f x)` tends
  to the variation up to `x` (`eVariationOn.tendsto_inter_Iic_add_edist`);
* for every `c` less than the variation up to `x` there is a point `y < x` of `s` with `c` less than
  the variation up to `y` plus `edist (f y) (f x)` (`eVariationOn.exists_lt_inter_Iic_add_edist`).

Without the last increment, the variation up to `y` tends to the variation on `s ∩ (-∞, x)`, and
there `y` need not be in `s` (`eVariationOn.tendsto_inter_Iic_nhdsLT`).

There is no assumption on `f`: the variations can be infinite, and `f` need not have a left limit
at `x`. When it has one, Mathlib's `eVariationOn.eVariationOn_on_inter_Iic_eq_Iio_add_edist`
expresses the jump of the variation at `x` through this limit. The statements here use only the
values of `f`, so they apply to functions of locally bounded variation with values in a space that
is not complete, and they are suited to measurability arguments.
-/

public section

open Filter Set
open scoped ENNReal Topology

namespace eVariationOn

variable {α E : Type*} [LinearOrder α] [TopologicalSpace E] [WeakPseudoEMetricSpace E]
  {s : Set α} {p x y : α}

/-- The variation up to `y`, plus the distance between the values at `y` and at a later point `x`,
is at most the variation up to `x`. -/
theorem inter_Iic_add_edist_le (f : α → E) (hy : y ∈ s) (hx : x ∈ s) (hyx : y ≤ x) :
    eVariationOn f (s ∩ Iic y) + edist (f y) (f x) ≤ eVariationOn f (s ∩ Iic x) := by
  rw [← eVariationOn.pair f y x]
  refine (eVariationOn.add_le_union f ?_).trans (eVariationOn.mono f ?_)
  · rintro a ⟨-, ha⟩ b (rfl | rfl)
    exacts [ha, ha.trans hyx]
  · rintro a (⟨has, ha⟩ | rfl | rfl)
    exacts [⟨has, ha.trans hyx⟩, ⟨hy, hyx⟩, ⟨hx, le_rfl⟩]

/-- If `p` is the last point of `s` before a point `x` of `s`, the variation up to `x` is the
variation up to `p` plus the distance between the values at `p` and `x`. -/
theorem inter_Iic_eq_add_edist_of_isGreatest (f : α → E) (hp : IsGreatest (s ∩ Iio x) p)
    (hx : x ∈ s) :
    eVariationOn f (s ∩ Iic x) = eVariationOn f (s ∩ Iic p) + edist (f p) (f x) := by
  have h : s ∩ Iic x = s ∩ Iic p ∪ {x} := by
    have hlt : s ∩ Iio x = s ∩ Iic p :=
      Subset.antisymm (fun _ ha ↦ ⟨ha.1, hp.2 ha⟩) fun _ ha ↦ ⟨ha.1, ha.2.trans_lt hp.1.2⟩
    rw [← hlt, ← insert_Iio, inter_insert_of_mem hx, union_singleton]
  have hgreatest : IsGreatest (s ∩ Iic p) p := ⟨⟨hp.1.1, self_mem_Iic⟩, fun _ ha ↦ ha.2⟩
  rw [h, eVariationOn.union' f hgreatest isLeast_singleton hp.1.2.le,
    eVariationOn.subsingleton f subsingleton_singleton, add_zero]

/-- If `c` is less than the variation of `f` on `s ∩ (-∞, x]`, then there is a point `b < x` of `s`
such that `c` is less than the variation of `f` on `s ∩ (-∞, b]` plus the distance between `f b` and
`f x`. The point `x` need not belong to `s`. -/
theorem exists_lt_inter_Iic_add_edist {f : α → E} {c : ℝ≥0∞}
    (hc : c < eVariationOn f (s ∩ Iic x)) :
    ∃ b ∈ s ∩ Iio x, c < eVariationOn f (s ∩ Iic b) + edist (f b) (f x) := by
  -- take for `b` the last point before `x` of a partition with a large sum
  rw [eVariationOn_eq_strictMonoOn, lt_iSup_iff] at hc
  obtain ⟨⟨n, u, hu, hus⟩, hc⟩ := hc
  dsimp only at hc
  -- the points of the partition up to the index `k` give at most the variation up to `u k`
  have hle (k : ℕ) (hk : k ≤ n) : ∑ i ∈ Finset.range k, edist (f (u (i + 1))) (f (u i)) ≤
      eVariationOn f (s ∩ Iic (u k)) :=
    sum_le_of_monotoneOn_Iic (hu.monotoneOn.mono (Iic_subset_Iic.2 hk)) fun i hi ↦
      ⟨(hus i (hi.trans hk)).1, hu.monotoneOn (hi.trans hk) hk hi⟩
  rcases (hus n self_mem_Iic).2.lt_or_eq with hn | hn
  · exact ⟨u n, ⟨(hus n self_mem_Iic).1, hn⟩, hc.trans_le ((hle n le_rfl).trans le_self_add)⟩
  · obtain _ | m := n
    · simp at hc
    · refine ⟨u m, ⟨(hus m m.le_succ).1, hn ▸ hu m.le_succ self_mem_Iic m.lt_succ_self⟩,
        hc.trans_le ?_⟩
      rw [Finset.sum_range_succ, edist_comm, hn]
      gcongr
      exact hle m m.le_succ

variable [TopologicalSpace α] [ClosedIicTopology α]

/-- As `y` tends to a point `x` of `s` from the left in `s`, the variation up to `y` plus the
distance between the values at `y` and at `x` tends to the variation up to `x`. The function is
arbitrary: its variation can be infinite, and it need not have a left limit at `x`. -/
theorem tendsto_inter_Iic_add_edist (f : α → E) (hx : x ∈ s) :
    Tendsto (fun y ↦ eVariationOn f (s ∩ Iic y) + edist (f y) (f x)) (𝓝[s ∩ Iio x] x)
      (𝓝 (eVariationOn f (s ∩ Iic x))) := by
  refine tendsto_order.2 ⟨fun c hc ↦ ?_, fun c hc ↦ ?_⟩
  · obtain ⟨b, hb, hcb⟩ := exists_lt_inter_Iic_add_edist hc
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hb.2)]
      with y hy hby
    calc c < eVariationOn f (s ∩ Iic b) + edist (f b) (f x) := hcb
      _ ≤ eVariationOn f (s ∩ Iic b) + (edist (f b) (f y) + edist (f y) (f x)) := by
        gcongr
        exact edist_triangle _ _ _
      _ = eVariationOn f (s ∩ Iic b) + edist (f b) (f y) + edist (f y) (f x) :=
        (add_assoc _ _ _).symm
      _ ≤ eVariationOn f (s ∩ Iic y) + edist (f y) (f x) := by
        gcongr
        exact inter_Iic_add_edist_le f hb.1 hy.1 (le_of_lt hby)
  · filter_upwards [self_mem_nhdsWithin] with y hy
    exact (inter_Iic_add_edist_le f hy.1 hx hy.2.le).trans_lt hc

/-- As `y` tends to `x` from the left, the variation up to `y` tends to the variation strictly
before `x`. The function is arbitrary, and its variation can be infinite. -/
theorem tendsto_inter_Iic_nhdsLT (f : α → E) (s : Set α) (x : α) :
    Tendsto (fun y ↦ eVariationOn f (s ∩ Iic y)) (𝓝[<] x)
      (𝓝 (eVariationOn f (s ∩ Iio x))) := by
  refine tendsto_order.2 ⟨fun c hc ↦ ?_, fun c hc ↦ ?_⟩
  · obtain ⟨a, -, b, hb, -, hcb⟩ := exists_lt_eVariationOn_inter_Icc hc
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hb.2)] with y hby
    exact hcb.trans_le (eVariationOn.mono f fun z hz ↦ ⟨hz.1.1, hz.2.2.trans (le_of_lt hby)⟩)
  · filter_upwards [self_mem_nhdsWithin] with y hy
    exact (eVariationOn.mono f (inter_subset_inter_right s (Iic_subset_Iio.2 hy))).trans_lt hc

end eVariationOn
