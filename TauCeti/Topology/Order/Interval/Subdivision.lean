/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Mathlib.Topology.Order.Compact
import Mathlib.Topology.MetricSpace.Thickening
import TauCeti.Order.Interval.Set.Subdivision

/-!
# Subdivisions of an interval which become fine

Consider monotone subdivisions `a = u k 0 ≤ ⋯ ≤ u k (N k) = b` of an interval `[a, b]` in a linear
order, indexed by `k` along a filter `l`, with possibly repeated points. They become fine if every
`[c, d)` with `a ≤ c < d ≤ b` eventually contains a point of the subdivision. This makes sense
without a distance, and in orders with gaps such as `ℕ`. For a distance whose topology has closed
lower rays and compact closed intervals, such as a distance defining the order topology of a
conditionally complete linear order, it holds as soon as the mesh tends to `0`.

For subdivisions which become fine, the cells `(u k i, u k (i + 1)]` containing a given time `s`
shrink to `s`, and finitely many given times eventually lie in different cells. The cell containing
`s` is described by any index `j k` with `s ∈ (u k (j k), u k (j k + 1)]`; it exists by
`TauCeti.exists_lt_mem_Ioc_of_mem_Ioc`.

## Main results

* `TauCeti.eventually_exists_mem_Ico_of_dist_le`: subdivisions with vanishing mesh become fine,
  if closed lower rays are closed sets and closed intervals are compact.
* `TauCeti.eventually_injOn_of_mem_Ioc`: finitely many times of `(a, b]` eventually lie in different
  cells.
* `TauCeti.tendsto_map_coe_Iio_atTop_of_mem_Ioc`: the left ends of the cells containing `s` tend to
  `s` along `atTop` on `Iio s`, so that they are eventually the predecessor of `s` if there is one.
* `TauCeti.tendsto_nhdsGE_of_mem_Ioc`: the right ends of the cells containing `s` tend to `s` from
  the right.
-/

public section

open Filter Set
open scoped Topology

namespace TauCeti

variable {κ X : Type*} [LinearOrder X] {l : Filter κ} {N : κ → ℕ} {u : κ → ℕ → X} {a b s : X}

/-- Subdivisions of `[a, b]` whose mesh tends to `0` become fine: every interval `[c, d)` with
`a ≤ c < d ≤ b` eventually contains a point of the subdivision. The topology of the distance must
have closed lower rays and compact closed intervals, as does the order topology of a conditionally
complete linear order. -/
theorem eventually_exists_mem_Ico_of_dist_le {X : Type*} [LinearOrder X] [PseudoMetricSpace X]
    [ClosedIicTopology X] [CompactIccSpace X] {u : κ → ℕ → X} {a b : X} {δ : κ → ℝ}
    (hu : ∀ k, MonotoneOn (u k) (Iic (N k))) (h0 : ∀ k, u k 0 = a) (hN : ∀ k, u k (N k) = b)
    (hmesh : ∀ k, ∀ i < N k, dist (u k i) (u k (i + 1)) ≤ δ k) (hδ : Tendsto δ l (𝓝 0))
    {c d : X} (hac : a ≤ c) (hcd : c < d) (hdb : d ≤ b) :
    ∀ᶠ k in l, ∃ i ≤ N k, u k i ∈ Ico c d := by
  -- The left end of the cell containing `d` is close to `[d, b]`, hence greater than `c`.
  obtain ⟨ε, hε, hεc⟩ := (isCompact_Icc (a := d) (b := b)).exists_thickening_subset_open
    (isOpen_Ioi (a := c)) fun x hx ↦ hcd.trans_le hx.1
  filter_upwards [hδ.eventually (gt_mem_nhds hε)] with k hk
  obtain ⟨j, hj, hjd⟩ := exists_lt_mem_Ioc_of_mem_Ioc (τ := u k) (n := N k) (t := d)
    (by rw [h0, hN]; exact ⟨hac.trans_lt hcd, hdb⟩)
  have hjb : u k (j + 1) ≤ b := hN k ▸ hu k (mem_Iic.2 hj) (mem_Iic.2 le_rfl) hj
  have hjc : c < u k j := hεc <|
    Metric.mem_thickening_iff.2 ⟨_, ⟨hjd.2, hjb⟩, (hmesh k j hj).trans_lt hk⟩
  exact ⟨j, hj.le, hjc.le, hjd.1⟩

/-- If subdivisions of `[a, b]` become fine, then finitely many times of `(a, b]` eventually lie in
different cells. Here `c k s` is the index of a cell of the `k`-th subdivision containing `s`. -/
theorem eventually_injOn_of_mem_Ioc (hu : ∀ k, MonotoneOn (u k) (Iic (N k)))
    (hfine : ∀ c d, a ≤ c → c < d → d ≤ b → ∀ᶠ k in l, ∃ i ≤ N k, u k i ∈ Ico c d)
    {c : κ → Ioc a b → ℕ} (hcN : ∀ k s, c k s < N k)
    (hc : ∀ k s, (s : X) ∈ Ioc (u k (c k s)) (u k (c k s + 1))) (F : Finset (Ioc a b)) :
    ∀ᶠ k in l, InjOn (c k) F := by
  have hall : ∀ᶠ k in l, ∀ s ∈ F, ∀ t ∈ F, s < t → c k s < c k t := by
    refine (Finset.eventually_all F).2 fun s _ ↦ (Finset.eventually_all F).2 fun t _ ↦
      eventually_imp_distrib_left.2 fun hst ↦ ?_
    filter_upwards [hfine s t s.property.1.le hst t.property.2] with k ⟨i, hi, hik⟩
    exact (hu k).lt_of_lt_of_mem_Ico_of_le (hcN k s).le hi (hc k s).1 hik (hc k t).2
  filter_upwards [hall] with k hk
  exact StrictMonoOn.injOn fun s hs t ht hst ↦ hk s hs t ht hst

/-- If every `[c, s)` with `a ≤ c < s` eventually contains a point of the subdivision, then the left
ends of the cells containing `s` tend to `s` along `atTop` on `Iio s`. Hence they are eventually
equal to the predecessor of `s` if there is one, and tend to `s` strictly from the left
otherwise. -/
theorem tendsto_map_coe_Iio_atTop_of_mem_Ioc (hu : ∀ k, MonotoneOn (u k) (Iic (N k))) (has : a < s)
    (hfine : ∀ c, a ≤ c → c < s → ∀ᶠ k in l, ∃ i ≤ N k, u k i ∈ Ico c s)
    {j : κ → ℕ} (hjN : ∀ k, j k < N k) (hj : ∀ k, s ∈ Ioc (u k (j k)) (u k (j k + 1))) :
    Tendsto (fun k ↦ u k (j k)) l (map ((↑) : Iio s → X) atTop) := by
  refine fun U hU ↦ mem_map.2 ?_
  have : Nonempty (Iio s) := ⟨⟨a, has⟩⟩
  obtain ⟨c, hc⟩ := mem_atTop_sets.1 (mem_map.1 hU)
  filter_upwards [hfine (max a c) (le_max_left _ _) (max_lt has c.property)] with k ⟨i, hi, hic⟩
  have hij : i ≤ j k := not_lt.1 fun h ↦
    ((hj k).2.trans (hu k (mem_Iic.2 (hjN k)) (mem_Iic.2 hi) h)).not_gt hic.2
  exact hc ⟨_, (hj k).1⟩ (((le_max_right _ _).trans hic.1).trans
    (hu k (mem_Iic.2 hi) (mem_Iic.2 (hjN k).le) hij))

/-- If every `[s, d)` with `s < d ≤ b` eventually contains a point of the subdivision, then the
right ends of the cells containing `s` tend to `s` from the right. -/
theorem tendsto_nhdsGE_of_mem_Ioc [TopologicalSpace X] [OrderTopology X]
    (hu : ∀ k, MonotoneOn (u k) (Iic (N k))) (hN : ∀ k, u k (N k) = b) (hsb : s ≤ b)
    (hfine : ∀ d, s < d → d ≤ b → ∀ᶠ k in l, ∃ i ≤ N k, u k i ∈ Ico s d)
    {j : κ → ℕ} (hjN : ∀ k, j k < N k) (hj : ∀ k, s ∈ Ioc (u k (j k)) (u k (j k + 1))) :
    Tendsto (fun k ↦ u k (j k + 1)) l (𝓝[≥] s) := by
  obtain rfl | hsb := hsb.eq_or_lt
  · refine (tendsto_const_nhdsWithin self_mem_Ici).congr fun k ↦ (hj k).2.antisymm ?_
    exact (hu k (mem_Iic.2 (hjN k)) (mem_Iic.2 le_rfl) (hjN k)).trans_eq (hN k)
  refine fun U hU ↦ mem_map.2 ?_
  obtain ⟨d, hd, hdU⟩ := (mem_nhdsGE_iff_exists_Ico_subset' hsb).1 hU
  filter_upwards [hfine (min d b) (lt_min hd hsb) (min_le_right _ _)] with k ⟨i, hi, hid⟩
  have hji : j k < i := not_le.1 fun h ↦
    (hid.1.trans (hu k (mem_Iic.2 hi) (mem_Iic.2 (hjN k).le) h)).not_gt (hj k).1
  exact hdU ⟨(hj k).2, (hu k (mem_Iic.2 (hjN k)) (mem_Iic.2 hi) hji).trans_lt
    (hid.2.trans_le (min_le_left _ _))⟩

end TauCeti
