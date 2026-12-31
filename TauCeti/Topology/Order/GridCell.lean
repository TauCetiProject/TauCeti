/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Group.InfiniteSum
public import Mathlib.Topology.Order.LeftRightNhds
import Mathlib.Topology.MetricSpace.Thickening
import TauCeti.Order.Interval.Set.Subdivision

/-!
# The cells of finer and finer grids

Let `u k 0 ≤ u k 1 ≤ ⋯ ≤ u k (N k)`, for `k` in an index type with a filter `l`, be finite grids in
an interval `J` of a linear order. They become fine in `J` along `l` if every right neighbourhood
within `J` of a point `s ∈ J` eventually contains a point `u k i ≥ s` of the grid. This condition
does not use a distance. If `s` is isolated on the right in `J`, for instance if it has an immediate
successor or is the greatest element of `J`, it says that the grid eventually contains `s`. In a
second countable order such grids exist by `IsLeast.exists_seq_monotone_grid`. For a distance whose
topology is the order topology of a conditionally complete linear order, grids from `a` to `b` whose
mesh tends to `0` become fine in `[a, b]`.

This file describes the cells `(u k j, u k (j + 1)]` of such grids that contain a given time `s`
of `J` after some `r ∈ J`. They eventually exist, their left endpoints tend to `atTop` in
`Set.Iio s`, their right endpoints converge to `s` from the right, and distinct times eventually lie
in distinct cells. It also computes the limit of sums over all the cells of the grids.

## Main results

* `TauCeti.eventually_exists_mem_of_forall_mem_Ico`: grids of `[a, b]` which contain `b` become fine
  in `[a, b]` if every `[c, d)` with `a ≤ c < d ≤ b` eventually contains a grid point.
* `TauCeti.eventually_exists_mem_Ico`: fine grids eventually have a point in `[b, c)`, for `b ∈ J`
  and `b < c`.
* `TauCeti.eventually_exists_mem_of_dist_le`: grids from `a` to `b` whose mesh tends to
  `0` become fine in `[a, b]`, for a distance defining the order topology, if closed intervals are
  compact.
* `TauCeti.exists_forall_eventually_mem_Ioc`: every time of `J` after `r` eventually lies in a cell
  of the grids.
* `TauCeti.tendsto_map_coe_Iio_atTop_of_mem_Ioc`: the left endpoint of the cell containing `s` tends
  to `atTop` in `Set.Iio s`. If `s` has an immediate predecessor, it is eventually that predecessor.
  This only needs that the grids eventually have a point in `[c, d)`, for `c < d` in `J`, and no
  topology.
* `TauCeti.tendsto_nhdsWithin_inter_Ici_of_mem_Ioc`: the right endpoint of the cell containing `s`
  converges to `s` from the right.
* `ContinuousWithinAt.tendsto_prodMk_of_mem_Ioc`: the values of a right-continuous path at the
  endpoints of the cell containing `s` converge to its left value at `s` and to its value at `s`.
* `TauCeti.eventually_injOn_of_mem_Ioc`: finitely many distinct times eventually lie in distinct
  cells.
* `TauCeti.tendsto_sum_image_of_mem_Ioc`: if the terms at the cells containing a given time
  converge, then so do the sums of the terms over the cells that meet a finite set of times.
* `TauCeti.tendsto_sum_range_of_forall_exists_finset`: a sum over the cells of finer and finer grids
  converges to a series, if the terms at the cells containing a given time converge and the terms at
  the cells away from a finite set are negligible compared with a bounded sum.
-/

public section

open Filter Set
open scoped Topology

namespace TauCeti

variable {X κ : Type*} [LinearOrder X] [TopologicalSpace X] [OrderTopology X] {l : Filter κ}
  {u : κ → ℕ → X} {N : κ → ℕ} {J S : Set X} {r : X}

/-- Fine grids eventually have a point in `[b, c)`, for `b ∈ J` and `b < c`. -/
theorem eventually_exists_mem_Ico
    (hfine : ∀ s ∈ J, ∀ U ∈ 𝓝[J ∩ Ici s] s, ∀ᶠ k in l, ∃ i ≤ N k, s ≤ u k i ∧ u k i ∈ U)
    {b c : X} (hb : b ∈ J) (hbc : b < c) : ∀ᶠ k in l, ∃ i ≤ N k, u k i ∈ Ico b c :=
  hfine b hb _ (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hbc))

/-- Let `b` be the last point `u k (N k)` of each grid. If every `[c, d)` with `a ≤ c < d ≤ b`
eventually contains a grid point, then the grids become fine in `[a, b]`. -/
theorem eventually_exists_mem_of_forall_mem_Ico {a b : X} (hb : ∀ k, u k (N k) = b)
    (hfine : ∀ c d, a ≤ c → c < d → d ≤ b → ∀ᶠ k in l, ∃ i ≤ N k, u k i ∈ Ico c d) :
    ∀ s ∈ Icc a b, ∀ U ∈ 𝓝[Icc a b ∩ Ici s] s, ∀ᶠ k in l, ∃ i ≤ N k, s ≤ u k i ∧ u k i ∈ U := by
  intro s hs U hU
  obtain rfl | hsb := hs.2.eq_or_lt
  · have hsU : s ∈ U := mem_of_mem_nhdsWithin (mem_inter hs self_mem_Ici) hU
    exact .of_forall fun k ↦ ⟨N k, le_rfl, (hb k).ge, (hb k).symm ▸ hsU⟩
  obtain ⟨V, hV, hVU⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 hU
  obtain ⟨d, hsd, hdV⟩ := (mem_nhdsGE_iff_exists_Ico_subset' hsb).1 (mem_nhdsWithin_of_mem_nhds hV)
  filter_upwards [hfine s (min d b) hs.1 (lt_min hsd hsb) (min_le_right _ _)]
    with k ⟨i, hi, hsi, hid⟩
  exact ⟨i, hi, hsi, hVU ⟨hdV ⟨hsi, hid.trans_le (min_le_left _ _)⟩,
    ⟨hs.1.trans hsi, hid.le.trans (min_le_right _ _)⟩, hsi⟩⟩

/-- **Grids of vanishing mesh become fine.** Let `u k 0 = a ≤ ⋯ ≤ u k (N k) = b` be grids whose
mesh tends to `0`, for a distance defining the order topology and for which closed intervals are
compact. Then every neighbourhood of `s ∈ [a, b]` within `[s, b]` eventually contains a point of the
grid, which is `b` if `s = b`. -/
theorem eventually_exists_mem_of_dist_le {X : Type*} [LinearOrder X]
    [PseudoMetricSpace X] [OrderTopology X] [CompactIccSpace X] {u : κ → ℕ → X} {a b : X}
    {δ : κ → ℝ} (hu : ∀ k, MonotoneOn (u k) (Iic (N k))) (h0 : ∀ k, u k 0 = a)
    (hN : ∀ k, u k (N k) = b) (hmesh : ∀ k, ∀ i < N k, dist (u k i) (u k (i + 1)) ≤ δ k)
    (hδ : Tendsto δ l (𝓝 0)) {s : X} (hs : s ∈ Icc a b) {U : Set X}
    (hU : U ∈ 𝓝[Icc a b ∩ Ici s] s) : ∀ᶠ k in l, ∃ i ≤ N k, s ≤ u k i ∧ u k i ∈ U := by
  refine eventually_exists_mem_of_forall_mem_Ico hN (fun c d hac hcd hdb ↦ ?_) s hs U hU
  -- The left end of the cell containing `d` is close to `[d, b]`, hence after `c`.
  obtain ⟨ε, hε, hεc⟩ := (isCompact_Icc (a := d) (b := b)).exists_thickening_subset_open
    (isOpen_Ioi (a := c)) fun x hx ↦ hcd.trans_le hx.1
  filter_upwards [hδ.eventually (gt_mem_nhds hε)] with k hk
  obtain ⟨j, hj, hjd⟩ := exists_lt_mem_Ioc_of_mem_Ioc (τ := u k) (n := N k) (t := d)
    (by rw [h0, hN]; exact ⟨hac.trans_lt hcd, hdb⟩)
  have hjb : u k (j + 1) ≤ b := hN k ▸ hu k (mem_Iic.2 hj) (mem_Iic.2 le_rfl) hj
  have hcj : c < u k j := hεc <|
    Metric.mem_thickening_iff.2 ⟨_, ⟨hjd.2, hjb⟩, (hmesh k j hj).trans_lt hk⟩
  exact ⟨j, hj.le, hcj.le, hjd.1⟩

/-- If the grids become fine in `J`, one can choose for every time `s ∈ S` of `J` after `r` a cell
of each grid which eventually contains `s`. -/
theorem exists_forall_eventually_mem_Ioc (hr : r ∈ J) (hSJ : S ⊆ J ∩ Ioi r)
    (hu : ∀ k, MonotoneOn (u k) (Iic (N k)))
    (hfine : ∀ s ∈ J, ∀ U ∈ 𝓝[J ∩ Ici s] s, ∀ᶠ k in l, ∃ i ≤ N k, s ≤ u k i ∧ u k i ∈ U) :
    ∃ j : S → κ → ℕ, ∀ s, ∀ᶠ k in l,
      j s k < N k ∧ (s : X) ∈ Ioc (u k (j s k)) (u k (j s k + 1)) := by
  have hex (s : S) (k : κ) : ∃ j, (s : X) ∈ Ioc (u k 0) (u k (N k)) →
      j < N k ∧ (s : X) ∈ Ioc (u k j) (u k (j + 1)) := by
    by_cases h : (s : X) ∈ Ioc (u k 0) (u k (N k))
    · exact (exists_lt_mem_Ioc_of_mem_Ioc h).imp fun _ hj _ ↦ hj
    · exact ⟨0, fun h' ↦ (h h').elim⟩
  choose j hj using hex
  refine ⟨j, fun s ↦ ?_⟩
  filter_upwards [eventually_exists_mem_Ico hfine hr (hSJ s.property).2,
    hfine s (hSJ s.property).1 univ univ_mem] with k ⟨i, hi, _, his⟩ ⟨i', hi', his', _⟩
  exact hj s k ⟨(hu k (Nat.zero_le _) hi i.zero_le).trans_lt his,
    his'.trans (hu k hi' self_mem_Iic hi')⟩

omit [TopologicalSpace X] [OrderTopology X] in
/-- If the grids eventually have a point in `[c, d)` for all `c < d` in `J`, the left endpoint of
the cell containing a time `s` tends to `atTop` in `Set.Iio s`: it is before `s`, and eventually at
least any given time before `s`. If `s` has an immediate predecessor, the left endpoint is therefore
eventually equal to it. For grids which become fine in an order topology, the hypothesis on the
grids is `TauCeti.eventually_exists_mem_Ico`. -/
theorem tendsto_map_coe_Iio_atTop_of_mem_Ioc [J.OrdConnected] (hr : r ∈ J)
    (hu : ∀ k, MonotoneOn (u k) (Iic (N k)))
    (hfine : ∀ c ∈ J, ∀ d ∈ J, c < d → ∀ᶠ k in l, ∃ i ≤ N k, u k i ∈ Ico c d)
    {s : X} (hs : s ∈ J ∩ Ioi r) {j : κ → ℕ}
    (hj : ∀ᶠ k in l, j k < N k ∧ s ∈ Ioc (u k (j k)) (u k (j k + 1))) :
    Tendsto (fun k ↦ u k (j k)) l (map ((↑) : Iio s → X) atTop) := by
  refine fun U hU ↦ mem_map.2 ?_
  have : Nonempty (Iio s) := ⟨⟨r, hs.2⟩⟩
  obtain ⟨c, hc⟩ := mem_atTop_sets.1 (mem_map.1 hU)
  have hcs : max r c < s := max_lt hs.2 c.property
  have hcJ : max r c ∈ J := OrdConnected.out ‹_› hr hs.1 ⟨le_max_left _ _, hcs.le⟩
  filter_upwards [hj, hfine _ hcJ s hs.1 hcs]
    with k ⟨hjN, hjs, hsj⟩ ⟨i, hi, hci, his⟩
  have hij : i ≤ j k := Nat.le_of_lt_succ ((hu k).reflect_lt hi hjN (his.trans_le hsj))
  exact hc ⟨_, hjs⟩ (((le_max_right _ _).trans hci).trans (hu k hi hjN.le hij))

/-- If the grids become fine in `J`, the right endpoint of the cell containing a time `s` converges
to `s` from the right, within `J`. -/
theorem tendsto_nhdsWithin_inter_Ici_of_mem_Ioc
    (hu : ∀ k, MonotoneOn (u k) (Iic (N k))) (huJ : ∀ k, ∀ i ≤ N k, u k i ∈ J)
    (hfine : ∀ s ∈ J, ∀ U ∈ 𝓝[J ∩ Ici s] s, ∀ᶠ k in l, ∃ i ≤ N k, s ≤ u k i ∧ u k i ∈ U)
    {s : X} (hs : s ∈ J) {j : κ → ℕ}
    (hj : ∀ᶠ k in l, j k < N k ∧ s ∈ Ioc (u k (j k)) (u k (j k + 1))) :
    Tendsto (fun k ↦ u k (j k + 1)) l (𝓝[J ∩ Ici s] s) := by
  refine fun U hU ↦ mem_map.2 ?_
  obtain ⟨V, hV, hVU⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 hU
  have hIcc : ∀ᶠ x in 𝓝 s, Icc s x ⊆ V :=
    (tendsto_const_nhds.Icc tendsto_id).eventually (eventually_smallSets_subset.2 hV)
  filter_upwards [hj, hfine s hs _ (mem_nhdsWithin_of_mem_nhds hIcc)]
    with k ⟨hjN, hjs, hsj⟩ ⟨i, hi, hsi, hiV⟩
  have hij : j k < i := (hu k).reflect_lt hjN.le hi (hjs.trans_le hsi)
  exact hVU ⟨hiV ⟨hsj, hu k hjN hi hij⟩, huJ k _ hjN, hsj⟩

/-- If the grids become fine in `J`, the values of a path `f` at the endpoints of the cell
containing a time `s`, at which `f` is right-continuous in `J`, converge to the left value `x` of
`f` at `s` and to `f s`. -/
theorem _root_.ContinuousWithinAt.tendsto_prodMk_of_mem_Ioc [J.OrdConnected] {E : Type*}
    [TopologicalSpace E] {f : X → E} {s : X} (hf : ContinuousWithinAt f (J ∩ Ici s) s) (hr : r ∈ J)
    (hu : ∀ k, MonotoneOn (u k) (Iic (N k))) (huJ : ∀ k, ∀ i ≤ N k, u k i ∈ J)
    (hfine : ∀ s ∈ J, ∀ U ∈ 𝓝[J ∩ Ici s] s, ∀ᶠ k in l, ∃ i ≤ N k, s ≤ u k i ∧ u k i ∈ U)
    (hs : s ∈ J ∩ Ioi r) {x : E} (hx : Tendsto (fun v : Iio s ↦ f v) atTop (𝓝 x)) {j : κ → ℕ}
    (hj : ∀ᶠ k in l, j k < N k ∧ s ∈ Ioc (u k (j k)) (u k (j k + 1))) :
    Tendsto (fun k ↦ (f (u k (j k)), f (u k (j k + 1)))) l (𝓝 (x, f s)) :=
  ((tendsto_map'_iff.2 hx).comp
    (tendsto_map_coe_Iio_atTop_of_mem_Ioc hr hu
      (fun _ hc _ _ hcd ↦ eventually_exists_mem_Ico hfine hc hcd) hs hj)).prodMk_nhds
      (hf.tendsto.comp (tendsto_nhdsWithin_inter_Ici_of_mem_Ioc hu huJ hfine hs.1 hj))

/-- If the grids become fine, finitely many distinct times eventually lie in distinct cells. -/
theorem eventually_injOn_of_mem_Ioc (hSJ : S ⊆ J)
    (hu : ∀ k, MonotoneOn (u k) (Iic (N k)))
    (hfine : ∀ s ∈ J, ∀ U ∈ 𝓝[J ∩ Ici s] s, ∀ᶠ k in l, ∃ i ≤ N k, s ≤ u k i ∧ u k i ∈ U)
    {j : S → κ → ℕ}
    (hj : ∀ s, ∀ᶠ k in l, j s k < N k ∧ (s : X) ∈ Ioc (u k (j s k)) (u k (j s k + 1)))
    (F : Finset S) : ∀ᶠ k in l, InjOn (j · k) F := by
  have hlt (s s' : S) (hss' : s < s') : ∀ᶠ k in l, j s k < j s' k := by
    filter_upwards [hj s, hj s', eventually_exists_mem_Ico hfine (hSJ s.property) hss']
      with k ⟨hjN, hjs, _⟩ ⟨hjN', _, hsj'⟩ ⟨i, hi, hsi, his'⟩
    -- A grid point in `[s, s')` separates the two cells.
    exact ((hu k).reflect_lt hjN.le hi (hjs.trans_le hsi)).trans_le
      (Nat.le_of_lt_succ ((hu k).reflect_lt hi hjN' (his'.trans_le hsj')))
  have hmono : ∀ᶠ k in l, ∀ s ∈ F, ∀ s' ∈ F, s < s' → j s k < j s' k :=
    (Finset.eventually_all F).2 fun s _ ↦ (Finset.eventually_all F).2 fun s' _ ↦
      eventually_imp_distrib_left.2 (hlt s s')
  filter_upwards [hmono] with k hk
  exact StrictMonoOn.injOn fun s hs s' hs' ↦ hk s hs s' hs'

/-- Let the grids become fine, and let `φ k i` be terms indexed by their cells such that the term at
the cell containing `s` converges to `ψ s`, for every `s`. Then for every finite set `F` of times,
the sum of the terms over the cells that meet `F` converges to `∑ s ∈ F, ψ s`. -/
theorem tendsto_sum_image_of_mem_Ioc {G : Type*} [AddCommMonoid G] [TopologicalSpace G]
    [ContinuousAdd G] (hSJ : S ⊆ J) (hu : ∀ k, MonotoneOn (u k) (Iic (N k)))
    (hfine : ∀ s ∈ J, ∀ U ∈ 𝓝[J ∩ Ici s] s, ∀ᶠ k in l, ∃ i ≤ N k, s ≤ u k i ∧ u k i ∈ U)
    {j : S → κ → ℕ}
    (hj : ∀ s, ∀ᶠ k in l, j s k < N k ∧ (s : X) ∈ Ioc (u k (j s k)) (u k (j s k + 1)))
    {φ : κ → ℕ → G} {ψ : S → G} (hφ : ∀ s, Tendsto (fun k ↦ φ k (j s k)) l (𝓝 (ψ s)))
    (F : Finset S) :
    Tendsto (fun k ↦ ∑ i ∈ F.image (j · k), φ k i) l (𝓝 (∑ s ∈ F, ψ s)) := by
  refine (tendsto_finsetSum F fun s _ ↦ hφ s).congr' ?_
  filter_upwards [eventually_injOn_of_mem_Ioc hSJ hu hfine hj F] with k hk
  exact (Finset.sum_image hk).symm

/-- **Sums over the cells of finer and finer grids.** Let `u k 0 ≤ ⋯ ≤ u k (N k)` be grids
which become fine in `J` along `l`, let `S` be a set of times of `J` after `r ∈ J`, and let `φ k i`
be a term attached to the cell `(u k i, u k (i + 1)]`. Assume that

* for every `s ∈ S`, the terms at the cells containing `s` converge to `ψ s`, and `ψ` is
  summable;
* for every `ε > 0` there is a finite set of times such that the terms at the cells that do not meet
  it are bounded by `ε * w k i`, where the sums of the weights `w k i ≥ 0` stay bounded.

Then `∑ i < N k, φ k i` converges to `∑' s, ψ s`. -/
theorem tendsto_sum_range_of_forall_exists_finset {G : Type*} [SeminormedAddCommGroup G]
    (hr : r ∈ J) (hSJ : S ⊆ J ∩ Ioi r) (hu : ∀ k, MonotoneOn (u k) (Iic (N k)))
    (hfine : ∀ s ∈ J, ∀ U ∈ 𝓝[J ∩ Ici s] s, ∀ᶠ k in l, ∃ i ≤ N k, s ≤ u k i ∧ u k i ∈ U)
    {φ : κ → ℕ → G} {ψ : S → G} (hψ : Summable ψ)
    (hφ : ∀ (s : S) (j : κ → ℕ),
      (∀ᶠ k in l, j k < N k ∧ (s : X) ∈ Ioc (u k (j k)) (u k (j k + 1))) →
        Tendsto (fun k ↦ φ k (j k)) l (𝓝 (ψ s)))
    {w : κ → ℕ → ℝ} (hw : ∀ k i, 0 ≤ w k i) {C : ℝ}
    (hC : ∀ᶠ k in l, ∑ i ∈ Finset.range (N k), w k i ≤ C)
    (hφw : ∀ ε > 0, ∃ P : Finset S, ∀ k, ∀ i < N k,
      (∀ s ∈ P, (s : X) ∉ Ioc (u k i) (u k (i + 1))) → ‖φ k i‖ ≤ ε * w k i) :
    Tendsto (fun k ↦ ∑ i ∈ Finset.range (N k), φ k i) l (𝓝 (∑' s, ψ s)) := by
  classical
  obtain ⟨j, hj⟩ := exists_forall_eventually_mem_Ioc hr hSJ hu hfine
  refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
  obtain ⟨P, hP⟩ := hφw (ε / 3 / (|C| + 1)) (by positivity)
  obtain ⟨F, hF⟩ := eventually_atTop.1
    (hψ.hasSum.eventually (Metric.ball_mem_nhds _ (by positivity : 0 < ε / 3)))
  -- The cells meeting `P ∪ F` give almost the whole series, and the others are negligible.
  have hS := Metric.tendsto_nhds.1 (tendsto_sum_image_of_mem_Ioc (hSJ.trans inter_subset_left)
    hu hfine hj (fun s ↦ hφ s _ (hj s)) (P ∪ F)) (ε / 3) (by positivity)
  filter_upwards [hS, hC, (Finset.eventually_all (P ∪ F)).2 fun s _ ↦ hj s] with k hSk hCk hjk
  set I := (P ∪ F).image (j · k)
  have hI : I ⊆ Finset.range (N k) := Finset.image_subset_iff.2 fun s hs ↦
    Finset.mem_range.2 (hjk s hs).1
  have hrest : ‖∑ i ∈ Finset.range (N k) \ I, φ k i‖ < ε / 3 := by
    calc ‖∑ i ∈ Finset.range (N k) \ I, φ k i‖
        ≤ ∑ i ∈ Finset.range (N k) \ I, ε / 3 / (|C| + 1) * w k i := by
          refine norm_sum_le_of_le _ fun i hi ↦ ?_
          obtain ⟨hiN, hiI⟩ := Finset.mem_sdiff.1 hi
          have hiN := Finset.mem_range.1 hiN
          refine hP k i hiN fun s hs ↦ ?_
          have hs := Finset.mem_union_left F hs
          refine (hu k).notMem_Ioc_of_mem_Ioc_of_ne hiN (hjk s hs).1 ?_ (hjk s hs).2
          rintro rfl
          exact hiI (Finset.mem_image_of_mem _ hs)
      _ ≤ ε / 3 / (|C| + 1) * C := by
          rw [← Finset.mul_sum]
          gcongr
          exact (Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset
            fun i _ _ ↦ hw k i).trans hCk
      _ < ε / 3 := by
          rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
          gcongr
          exact (le_abs_self C).trans_lt (lt_add_one _)
  have hsum := hF (P ∪ F) Finset.subset_union_right
  rw [← Finset.sum_sdiff hI, dist_eq_norm, add_sub_assoc]
  calc _ ≤ ‖∑ i ∈ Finset.range (N k) \ I, φ k i‖ + dist (∑ i ∈ I, φ k i) (∑' s, ψ s) := by
        rw [dist_eq_norm]; exact norm_add_le _ _
    _ ≤ _ + (dist (∑ i ∈ I, φ k i) (∑ s ∈ P ∪ F, ψ s) + dist (∑ s ∈ P ∪ F, ψ s) (∑' s, ψ s)) := by
        gcongr; exact dist_triangle _ _ _
    _ < ε / 3 + (ε / 3 + ε / 3) := by gcongr
    _ = ε := by ring

end TauCeti
