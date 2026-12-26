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

Fineness in a general interval `J` is expressed with neighbourhoods: for every `s` in `J`, every
neighbourhood of `s` within `J ∩ [s, ∞)` eventually contains a point of the subdivision after `s`.
For `J = [a, b]` this follows from the condition on the intervals `[c, d)`.

For subdivisions which become fine, the cells `(u k i, u k (i + 1)]` containing a given time `s`
shrink to `s`, and finitely many given times eventually lie in different cells. The cell containing
`s` is described by any index `j k` with `s ∈ (u k (j k), u k (j k + 1)]` for `k` large; it exists
by `TauCeti.exists_lt_mem_Ioc_of_mem_Ioc`.

## Main results

* `TauCeti.eventually_exists_mem_Ico_of_dist_le`: subdivisions with vanishing mesh become fine,
  if closed lower rays are closed sets and closed intervals are compact.
* `TauCeti.eventually_exists_mem_of_mem_nhdsWithin_Icc`: subdivisions of `[a, b]` which become fine
  eventually meet every neighbourhood from the right within `[a, b]`.
* `TauCeti.eventually_injOn_of_mem_Ioc`: finitely many times eventually lie in different cells.
* `TauCeti.tendsto_map_coe_Iio_atTop_of_mem_Ioc`: the left ends of the cells containing `s` tend to
  `s` along `atTop` on `Iio s`, so that they are eventually the predecessor of `s` if there is one.
* `TauCeti.tendsto_nhdsWithin_inter_Ici_of_mem_Ioc`: the right ends of the cells containing `s`
  tend to `s` from the right.
* `TauCeti.tendsto_prodMk_of_mem_Ioc`: the values of a right-continuous function at the ends of the
  cells containing `s` tend to its left value and to its value at `s`.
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

/-- If subdivisions of `[a, b]` become fine, then every neighbourhood within `[s, b]` of a point `s`
of `[a, b]` eventually contains a point of the subdivision after `s`, which is `b` if `s = b`. -/
theorem eventually_exists_mem_of_mem_nhdsWithin_Icc [TopologicalSpace X] [OrderTopology X]
    (hN : ∀ k, u k (N k) = b)
    (hfine : ∀ c d, a ≤ c → c < d → d ≤ b → ∀ᶠ k in l, ∃ i ≤ N k, u k i ∈ Ico c d)
    (hs : s ∈ Icc a b) {U : Set X} (hU : U ∈ 𝓝[Icc a b ∩ Ici s] s) :
    ∀ᶠ k in l, ∃ i ≤ N k, s ≤ u k i ∧ u k i ∈ U := by
  obtain rfl | hsb := hs.2.eq_or_lt
  · refine .of_forall fun k ↦ ⟨N k, le_rfl, (hN k).ge, ?_⟩
    rw [hN k]
    exact mem_of_mem_nhdsWithin (mem_inter hs self_mem_Ici) hU
  have hsub : Icc s b ⊆ Icc a b ∩ Ici s := fun x hx ↦ ⟨⟨hs.1.trans hx.1, hx.2⟩, hx.1⟩
  have hU' : U ∈ 𝓝[≥] s := nhdsWithin_Icc_eq_nhdsGE hsb ▸ nhdsWithin_mono s hsub hU
  obtain ⟨d, hd, hdU⟩ := (mem_nhdsGE_iff_exists_Ico_subset' hsb).1 hU'
  filter_upwards [hfine s (min d b) hs.1 (lt_min hd hsb) (min_le_right _ _)] with k ⟨i, hi, hid⟩
  exact ⟨i, hi, hid.1, hdU ⟨hid.1, hid.2.trans_le (min_le_left _ _)⟩⟩

/-- If any two times `s < t` of `S` are eventually separated by a point of the subdivision in
`[s, t)`, then finitely many times of `S` eventually lie in different cells. Here `c k s` is
eventually the index of a cell of the `k`-th subdivision containing `s`. -/
theorem eventually_injOn_of_mem_Ioc (hu : ∀ k, MonotoneOn (u k) (Iic (N k))) {S : Set X}
    (hfine : ∀ s ∈ S, ∀ t ∈ S, s < t → ∀ᶠ k in l, ∃ i ≤ N k, u k i ∈ Ico s t) {c : κ → S → ℕ}
    (hc : ∀ s, ∀ᶠ k in l, c k s < N k ∧ (s : X) ∈ Ioc (u k (c k s)) (u k (c k s + 1)))
    (F : Finset S) : ∀ᶠ k in l, InjOn (c k) F := by
  have hall : ∀ᶠ k in l, ∀ s ∈ F, ∀ t ∈ F, s < t → c k s < c k t := by
    refine (Finset.eventually_all F).2 fun s _ ↦ (Finset.eventually_all F).2 fun t _ ↦
      eventually_imp_distrib_left.2 fun hst ↦ ?_
    filter_upwards [hfine s s.property t t.property hst, hc s, hc t]
      with k ⟨i, hi, hik⟩ ⟨hsN, hs⟩ ⟨_, ht⟩
    exact (hu k).lt_of_lt_of_mem_Ico_of_le hsN.le hi hs.1 hik ht.2
  filter_upwards [hall] with k hk
  exact StrictMonoOn.injOn fun s hs t ht hst ↦ hk s hs t ht hst

/-- If every `[c, s)` with `a ≤ c < s` eventually contains a point of the subdivision, then the left
ends of the cells containing `s` tend to `s` along `atTop` on `Iio s`. Hence they are eventually
equal to the predecessor of `s` if there is one, and tend to `s` strictly from the left
otherwise. -/
theorem tendsto_map_coe_Iio_atTop_of_mem_Ioc (hu : ∀ k, MonotoneOn (u k) (Iic (N k))) (has : a < s)
    (hfine : ∀ c, a ≤ c → c < s → ∀ᶠ k in l, ∃ i ≤ N k, u k i ∈ Ico c s)
    {j : κ → ℕ} (hj : ∀ᶠ k in l, j k < N k ∧ s ∈ Ioc (u k (j k)) (u k (j k + 1))) :
    Tendsto (fun k ↦ u k (j k)) l (map ((↑) : Iio s → X) atTop) := by
  refine fun U hU ↦ mem_map.2 ?_
  have : Nonempty (Iio s) := ⟨⟨a, has⟩⟩
  obtain ⟨c, hc⟩ := mem_atTop_sets.1 (mem_map.1 hU)
  filter_upwards [hj, hfine (max a c) (le_max_left _ _) (max_lt has c.property)]
    with k ⟨hjN, hjs⟩ ⟨i, hi, hic⟩
  have hij : i ≤ j k := not_lt.1 fun h ↦
    (hjs.2.trans (hu k (mem_Iic.2 hjN) (mem_Iic.2 hi) h)).not_gt hic.2
  exact hc ⟨_, hjs.1⟩ (((le_max_right _ _).trans hic.1).trans
    (hu k (mem_Iic.2 hi) (mem_Iic.2 hjN.le) hij))

/-- Let `J` contain the points of the subdivisions. If every neighbourhood of `s` within
`J ∩ [s, ∞)` eventually contains a point of the subdivision after `s`, then the right ends of the
cells containing `s` tend to `s` within `J ∩ [s, ∞)`. -/
theorem tendsto_nhdsWithin_inter_Ici_of_mem_Ioc [TopologicalSpace X] [OrderTopology X] {J : Set X}
    (hu : ∀ k, MonotoneOn (u k) (Iic (N k))) (huJ : ∀ k, ∀ i ≤ N k, u k i ∈ J)
    (hfine : ∀ U ∈ 𝓝[J ∩ Ici s] s, ∀ᶠ k in l, ∃ i ≤ N k, s ≤ u k i ∧ u k i ∈ U)
    {j : κ → ℕ} (hj : ∀ᶠ k in l, j k < N k ∧ s ∈ Ioc (u k (j k)) (u k (j k + 1))) :
    Tendsto (fun k ↦ u k (j k + 1)) l (𝓝[J ∩ Ici s] s) := by
  refine fun U hU ↦ mem_map.2 ?_
  obtain ⟨V, hV, hVU⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 hU
  have hIcc : ∀ᶠ x in 𝓝 s, Icc s x ⊆ V :=
    (tendsto_const_nhds.Icc tendsto_id).eventually (eventually_smallSets_subset.2 hV)
  filter_upwards [hj, hfine _ (mem_nhdsWithin_of_mem_nhds hIcc)] with k ⟨hjN, hjs⟩ ⟨i, hi, hsi, hiV⟩
  have hji : j k < i := not_le.1 fun h ↦
    (hsi.trans (hu k (mem_Iic.2 hi) (mem_Iic.2 hjN.le) h)).not_gt hjs.1
  exact hVU ⟨hiV ⟨hjs.2, hu k (mem_Iic.2 hjN) (mem_Iic.2 hi) hji⟩, huJ k _ hjN, hjs.2⟩

/-- Let `f` be right-continuous at `s` within an interval `J`, with left value `y` at `s`, and
consider subdivisions of `J` which become fine. Then the values of `f` at the ends of the cells
containing `s` tend to `y` and to `f s`. -/
theorem tendsto_prodMk_of_mem_Ioc {E : Type*} [TopologicalSpace E] [TopologicalSpace X]
    [OrderTopology X] {J : Set X} [J.OrdConnected] {f : X → E} {y : E} (haJ : a ∈ J) (hsJ : s ∈ J)
    (has : a < s) (hf : ContinuousWithinAt f (J ∩ Ici s) s)
    (hf' : Tendsto (fun x : Iio s ↦ f x) atTop (𝓝 y))
    (hu : ∀ k, MonotoneOn (u k) (Iic (N k))) (huJ : ∀ k, ∀ i ≤ N k, u k i ∈ J)
    (hfine : ∀ t ∈ J, ∀ U ∈ 𝓝[J ∩ Ici t] t, ∀ᶠ k in l, ∃ i ≤ N k, t ≤ u k i ∧ u k i ∈ U)
    {j : κ → ℕ} (hj : ∀ᶠ k in l, j k < N k ∧ s ∈ Ioc (u k (j k)) (u k (j k + 1))) :
    Tendsto (fun k ↦ (f (u k (j k)), f (u k (j k + 1)))) l (𝓝 (y, f s)) := by
  refine ((tendsto_map'_iff.2 hf').comp ?_).prodMk_nhds (hf.tendsto.comp ?_)
  · exact tendsto_map_coe_Iio_atTop_of_mem_Ioc hu has (fun c hac hcs ↦ hfine c
      (OrdConnected.out ‹_› haJ hsJ ⟨hac, hcs.le⟩) _
      (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hcs))) hj
  · exact tendsto_nhdsWithin_inter_Ici_of_mem_Ioc hu huJ (hfine s hsJ) hj

end TauCeti
