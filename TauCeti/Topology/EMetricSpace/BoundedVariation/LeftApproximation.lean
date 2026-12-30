/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Group.Basic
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

Consequently, if the variations up to the points of `s` before `x` are all at most `r`, then the
variation up to `x` is at most `r` plus a bound on the last increment. This bound can be one on the
distances between `f x` and all the earlier values (`eVariationOn.inter_Iic_le_add_of_edist_le`),
for instance twice the supremum of the norm (`eVariationOn.Iic_le_add_two_mul_biSup_eNorm`). On the
whole order it can also be a bound on the jump of `f` at `x`, computed from the left limit or from
the predecessor of `x` (`eVariationOn.Iic_le_add_of_tendsto_nhdsLT`).

The approximation results have no assumption on `f`: the variations can be infinite, and `f` need
not have a left limit at `x`. When `x` is a limit of points of `s` before it, that is,
`(𝓝[s ∩ Iio x] x).NeBot`, and `f` has a left limit there, Mathlib's
`eVariationOn.eVariationOn_on_inter_Iic_eq_Iio_add_edist` writes the variation up to `x` as the
variation on `s ∩ (-∞, x)` plus the distance between `f x` and this limit. When `x` has a
predecessor in `s`, `eVariationOn.inter_Iic_eq_add_edist_of_isGreatest` gives the same decomposition
with the value at the predecessor in place of the limit. If the variation on `s ∩ (-∞, x)` is
finite, the last term is therefore the jump of the variation at `x`; if it is infinite, both sides
are infinite and the identities do not determine the last term.

The approximation results and the bounds by distances or norms use only the values of `f`, so they
apply to functions of locally bounded variation with values in a space that is not complete, and
they are suited to measurability arguments. The bound by the jump,
`eVariationOn.Iic_le_add_of_tendsto_nhdsLT`, is the exception: it takes a left limit of `f` at `x`
as a hypothesis.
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

/-- If the variation up to every point of `s` before `x` is at most `r`, and the value at `x` is at
distance at most `C` from all the values at these points, then the variation up to `x` is at most
`r + C`. -/
theorem inter_Iic_le_add_of_edist_le {f : α → E} {r C : ℝ≥0∞}
    (hr : ∀ y ∈ s ∩ Iio x, eVariationOn f (s ∩ Iic y) ≤ r)
    (hC : ∀ y ∈ s ∩ Iio x, edist (f y) (f x) ≤ C) :
    eVariationOn f (s ∩ Iic x) ≤ r + C := by
  refine le_of_forall_lt fun c hc ↦ ?_
  obtain ⟨b, hb, hcb⟩ := exists_lt_inter_Iic_add_edist hc
  exact hcb.trans_le (add_le_add (hr b hb) (hC b hb))

/-- If the variation up to every point before `x` is at most `r`, then the variation up to `x` is at
most `r` plus twice the supremum of the norm up to `x`. -/
theorem Iic_le_add_two_mul_biSup_eNorm {E : Type*} [SeminormedAddGroup E] {f : α → E}
    {r : ℝ≥0∞} (hr : ∀ y < x, eVariationOn f (Iic y) ≤ r) :
    eVariationOn f (Iic x) ≤ r + 2 * ⨆ y ≤ x, ‖f y‖ₑ := by
  suffices h : eVariationOn f (univ ∩ Iic x) ≤ r + 2 * ⨆ y ≤ x, ‖f y‖ₑ by rwa [univ_inter] at h
  refine inter_Iic_le_add_of_edist_le (fun y hy ↦ (univ_inter (Iic y)).symm ▸ hr y hy.2)
    fun y hy ↦ ?_
  have hle {z : α} (hz : z ≤ x) : ‖f z‖ₑ ≤ ⨆ y ≤ x, ‖f y‖ₑ :=
    le_iSup₂ (f := fun y (_ : y ≤ x) ↦ ‖f y‖ₑ) z hz
  calc edist (f y) (f x) ≤ edist (f y) 0 + edist (f x) 0 := edist_triangle_right _ _ _
    _ = ‖f y‖ₑ + ‖f x‖ₑ := by simp only [edist_zero_right]
    _ ≤ 2 * ⨆ y ≤ x, ‖f y‖ₑ :=
      (add_le_add (hle (le_of_lt hy.2)) (hle le_rfl)).trans_eq (two_mul _).symm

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

/-- If the variation up to every point before `x` is at most `r`, and the jump of `f` at `x` is at
most `C`, then the variation up to `x` is at most `r + C`. The jump is computed from the left limit
`l` of `f` at `x`, or from the value at the predecessor of `x` if there is one. In the latter case
`𝓝[<] x = ⊥`, so every `l` is a left limit and one can take `l = f x`. -/
theorem Iic_le_add_of_tendsto_nhdsLT {α M : Type*} [LinearOrder α] [TopologicalSpace α]
    [OrderTopology α] [PseudoEMetricSpace M] {f : α → M} {x : α} {l : M} {r C : ℝ≥0∞}
    (hr : ∀ y < x, eVariationOn f (Iic y) ≤ r) (hcov : ∀ y, y ⋖ x → edist (f y) (f x) ≤ C)
    (hl : Tendsto f (𝓝[<] x) (𝓝 l)) (hC : edist l (f x) ≤ C) :
    eVariationOn f (Iic x) ≤ r + C := by
  by_cases hx : ∃ y, y ⋖ x
  · obtain ⟨y, hy⟩ := hx
    have h := inter_Iic_eq_add_edist_of_isGreatest f (s := univ) (p := y) (x := x)
      ⟨⟨mem_univ _, hy.lt⟩, fun _ hz ↦ hy.le_of_lt hz.2⟩ (mem_univ x)
    simp only [univ_inter] at h
    exact h.trans_le (add_le_add (hr y hy.lt) (hcov y hy))
  by_cases hbot : IsBot x
  · exact (eVariationOn.subsingleton f fun a ha b hb ↦
      (ha.antisymm (hbot a)).trans (hb.antisymm (hbot b)).symm).trans_le zero_le
  have : (𝓝[<] x).NeBot := ⟨fun h ↦ (nhdsLT_eq_bot_iff.1 h).elim hbot hx⟩
  have h := tendsto_inter_Iic_add_edist f (mem_univ x)
  simp only [univ_inter] at h
  exact (le_of_tendsto_of_tendsto h (tendsto_const_nhds.add (hl.edist tendsto_const_nhds))
    (eventually_mem_nhdsWithin.mono fun y hy ↦ add_le_add_left (hr y hy) _)).trans
      (add_le_add_right hC r)

end eVariationOn
