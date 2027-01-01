/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.MetricSpace.ProperSpace
public import Mathlib.Topology.MetricSpace.Thickening
public import TauCeti.Topology.MetricSpace.Reach
public import TauCeti.Topology.Sets.OuterInnerLimit

import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.Order.LiminfLimsup
import TauCeti.Topology.MetricSpace.HausdorffDistance

/-!
# Painlevé–Kuratowski convergence through distance functions

In a metric space, the outer and inner limits of a family of sets `C i`, and its convergence in
the sense of Painlevé and Kuratowski, are described by the extended distance functions
`Metric.infEDist x (C i)`. The extended distance is used except in the statements on the real
distance `infDist` below, so that the empty set is at distance `⊤` from every point and empty sets
and empty limits need no separate treatment; since `infDist x ∅ = 0`, the lower bound on `infDist`
assumes the sets nonempty.

* A point `x` lies in the inner limit exactly when `infEDist x (C i)` tends to `0`, and in the
  outer limit exactly when its lower limit is `0`
  (`TauCeti.mem_innerLimit_iff_tendsto_infEDist`,
  `TauCeti.mem_outerLimit_iff_liminf_infEDist_eq_zero`).
  The upper limit of `infEDist x (C i)` is at most the distance from `x` to the inner limit
  (`TauCeti.limsup_infEDist_le_infEDist_innerLimit`).
* In a pseudometric space, the real distances `infDist x (C i)` from a point `x` of the inner
  limit tend to `0` (`TauCeti.tendsto_infDist_zero_of_mem_innerLimit`), and those from the points
  near a point outside the outer limit are eventually bounded below, if the sets are nonempty
  (`TauCeti.exists_pos_eventually_le_infDist_of_notMem_outerLimit`). In particular both hold for
  a point inside, respectively outside, a Kuratowski limit
  (`TauCeti.IsKuratowskiLimit.tendsto_infDist_zero`,
  `TauCeti.IsKuratowskiLimit.exists_pos_eventually_le_infDist`).
* A totally bounded subset of the inner limit eventually lies in any given thickening of the sets
  `C i` (`TotallyBounded.eventually_subset_thickening_of_subset_innerLimit`).
* **Distance functions.** In a proper metric space, the sets `C i` converge to a closed set `D`
  exactly when `infEDist x (C i)` tends to `infEDist x D` for every `x`
  (`TauCeti.isKuratowskiLimit_iff_tendsto_infEDist`). The converse half holds in every extended
  metric space (`TauCeti.isKuratowskiLimit_of_tendsto_infEDist`); the direct half uses that closed
  balls are compact.
* **Nearest points.** In a proper pseudometric space, if the limit has a unique nearest point
  to `x`, every choice of nearest points to `x` converges to it
  (`TauCeti.IsKuratowskiLimit.tendsto_of_mem_nearestPoints`). In the other direction, one
  converging choice for each `x` suffices (`TauCeti.isKuratowskiLimit_of_tendsto_nearestPoints`).
* **Pompeiu–Hausdorff distance.** If `hausdorffEDist (C i) D` tends to `0` and `D` is closed, then
  `C i` converges to `D` (`TauCeti.isKuratowskiLimit_of_tendsto_hausdorffEDist`). Conversely, if
  the sets `C i` eventually lie in a compact set (in a proper metric space: in a bounded set), then
  convergence to `D` forces the Hausdorff distance to `0`
  (`TauCeti.IsKuratowskiLimit.tendsto_hausdorffEDist`). Without that hypothesis the converse
  fails: the sets `{0, n}` of `ℝ` converge to `{0}` at Hausdorff distance `n` from it.

The criterion for closed subsets of a compact space, stated for the type
`TopologicalSpace.Closeds X` with its Hausdorff extended distance, is
`TauCeti.isKuratowskiLimit_iff_tendsto` in `TauCeti.Topology.MetricSpace.Closeds`.

## References

* R. T. Rockafellar and R. J.-B. Wets, *Variational Analysis*, Grundlehren 317, Springer, 1998,
  Chapter 4: Corollary 4.7 (p. 113), Proposition 4.9 (p. 114) and Example 4.13 (p. 117), in `ℝⁿ`.
-/

public section

open Filter Metric Set Topology
open scoped ENNReal

namespace TauCeti

variable {X ι : Type*} {l : Filter ι} {C : ι → Set X} {D : Set X}

section PseudoEMetricSpace

variable [PseudoEMetricSpace X]

/-- A point lies in the inner limit of `C` exactly when its distance to `C i` tends to `0`. -/
theorem mem_innerLimit_iff_tendsto_infEDist {x : X} :
    x ∈ innerLimit l C ↔ Tendsto (fun i => infEDist x (C i)) l (𝓝 0) := by
  simp only [nhds_basis_eball.mem_innerLimit_iff, ENNReal.nhds_zero_basis.tendsto_right_iff,
    mem_Iio, infEDist_lt_iff, Set.Nonempty, mem_inter_iff, mem_eball']

/-- A point lies in the outer limit of `C` exactly when the lower limit of its distance to `C i`
is `0`. -/
theorem mem_outerLimit_iff_liminf_infEDist_eq_zero {x : X} :
    x ∈ outerLimit l C ↔ liminf (fun i => infEDist x (C i)) l = 0 := by
  rw [← nonpos_iff_eq_zero, liminf_le_iff]
  simp only [nhds_basis_eball.mem_outerLimit_iff, infEDist_lt_iff, Set.Nonempty, mem_inter_iff,
    mem_eball']

/-- The upper limit of the distance from `x` to `C i` is at most the distance from `x` to the
inner limit of `C`. -/
theorem limsup_infEDist_le_infEDist_innerLimit (x : X) :
    limsup (fun i => infEDist x (C i)) l ≤ infEDist x (innerLimit l C) := by
  refine le_infEDist.2 fun y hy => (limsup_le_iff).2 fun r hr => ?_
  -- `infEDist x (C i) ≤ infEDist y (C i) + edist x y`, and the right side tends to `edist x y`.
  have hy' : Tendsto (fun i => infEDist y (C i) + edist x y) l (𝓝 (edist x y)) := by
    simpa only [zero_add] using (mem_innerLimit_iff_tendsto_infEDist.1 hy).add_const (edist x y)
  filter_upwards [hy'.eventually (gt_mem_nhds hr)] with i hi
  exact infEDist_le_infEDist_add_edist.trans_lt hi

/-- **Totally bounded subsets of the inner limit are approached uniformly.** For every `ε > 0`, a
totally bounded subset of the inner limit of `C` eventually lies in the open `ε`-neighbourhood of
`C i`. -/
theorem _root_.TotallyBounded.eventually_subset_thickening_of_subset_innerLimit {K : Set X}
    (hK : TotallyBounded K) (hKC : K ⊆ innerLimit l C) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in l, K ⊆ thickening ε (C i) :=
  (hK.eventually_forall_infEDist_lt (fun _ hz => mem_innerLimit_iff_tendsto_infEDist.1 (hKC hz))
    (ENNReal.ofReal_pos.2 hε)).mono fun _ hi z hz => mem_thickening_iff_infEDist_lt.2 (hi z hz)

/-- **Converging distance functions give a Kuratowski limit.** If `D` is closed and, for every
`x`, the distance from `x` to `C i` tends to the distance from `x` to `D`, then `C i` converges to
`D` in the sense of Kuratowski. -/
theorem isKuratowskiLimit_of_tendsto_infEDist (hD : IsClosed D)
    (h : ∀ x, Tendsto (fun i => infEDist x (C i)) l (𝓝 (infEDist x D))) :
    IsKuratowskiLimit l C D := by
  refine isKuratowskiLimit_iff_outerLimit_subset_and_subset_innerLimit.2
    ⟨fun x hx => ?_, fun x hx => ?_⟩
  · -- If `x ∉ D`, then `C i` eventually keeps a positive distance `r` from `x`.
    by_contra hxD
    obtain ⟨r, hr, hrD⟩ := exists_between
      (pos_iff_ne_zero.2 (mt (mem_iff_infEDist_zero_of_closed hD).2 hxD))
    obtain ⟨i, ⟨y, hyC, hyx⟩, hi⟩ :=
      ((mem_outerLimit_iff.1 hx _ (eball_mem_nhds x hr)).and_eventually
        ((h x).eventually (lt_mem_nhds hrD))).exists
    exact hi.not_ge ((infEDist_le_edist_of_mem hyC).trans (mem_eball'.1 hyx).le)
  · rw [mem_innerLimit_iff_tendsto_infEDist, ← infEDist_zero_of_mem hx]
    exact h x

/-- **Hausdorff convergence gives a Kuratowski limit.** If `D` is closed and the Hausdorff
extended distance from `C i` to `D` tends to `0`, then `C i` converges to `D` in the sense of
Kuratowski. -/
theorem isKuratowskiLimit_of_tendsto_hausdorffEDist (hD : IsClosed D)
    (h : Tendsto (fun i => hausdorffEDist (C i) D) l (𝓝 0)) : IsKuratowskiLimit l C D := by
  refine isKuratowskiLimit_iff_outerLimit_subset_and_subset_innerLimit.2
    ⟨fun x hx => ?_, fun x hx => ?_⟩
  · -- `infEDist x D ≤ infEDist x (C i) + hausdorffEDist (C i) D`, and both terms are frequently
    -- small at the same time.
    refine (mem_iff_infEDist_zero_of_closed hD).2 <| nonpos_iff_eq_zero.1 <|
      ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
    have hε2 : (0 : ℝ≥0∞) < ε / 2 := ENNReal.half_pos (by exact_mod_cast hε.ne')
    obtain ⟨i, ⟨y, hyC, hyx⟩, hi⟩ :=
      ((mem_outerLimit_iff.1 hx _ (eball_mem_nhds x hε2)).and_eventually
        (h.eventually (gt_mem_nhds hε2))).exists
    calc infEDist x D ≤ infEDist x (C i) + hausdorffEDist (C i) D :=
          infEDist_le_infEDist_add_hausdorffEDist
      _ ≤ ε / 2 + ε / 2 :=
          add_le_add ((infEDist_le_edist_of_mem hyC).trans (mem_eball'.1 hyx).le) hi.le
      _ = 0 + ε := by rw [ENNReal.add_halves, zero_add]
  · rw [mem_innerLimit_iff_tendsto_infEDist]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => bot_le)
      fun i => ?_
    calc infEDist x (C i) ≤ infEDist x D + hausdorffEDist D (C i) :=
          infEDist_le_infEDist_add_hausdorffEDist
      _ = hausdorffEDist (C i) D := by rw [infEDist_zero_of_mem hx, zero_add, hausdorffEDist_comm]

/-- **Kuratowski limits of eventually relatively compact families are Hausdorff limits.** If the
sets `C i` eventually lie in a compact set `K`, for instance in a bounded set of a proper metric
space, and `C i` converges to `D` in the sense of Kuratowski, then the Hausdorff extended distance
from `C i` to `D` tends to `0`. -/
theorem IsKuratowskiLimit.tendsto_hausdorffEDist (h : IsKuratowskiLimit l C D) {K : Set X}
    (hK : IsCompact K) (hCK : ∀ᶠ i in l, C i ⊆ K) :
    Tendsto (fun i => hausdorffEDist (C i) D) l (𝓝 0) := by
  rcases l.eq_or_neBot with rfl | hl
  · exact tendsto_bot
  have hDK : D ⊆ closure K := fun x hx => mem_closure_iff_nhds.2 fun U hU =>
    let ⟨_, ⟨y, hyC, hyU⟩, hi⟩ := ((h.eventually_inter_nonempty x hx U hU).and hCK).exists
    ⟨y, hyU, hi hyC⟩
  refine ENNReal.nhds_zero_basis.tendsto_right_iff.2 fun ε hε => ?_
  obtain ⟨δ, -, hδ, hδε⟩ := ENNReal.lt_iff_exists_real_btwn.1 hε
  -- The compact set `D` eventually lies in the `δ`-thickening of `C i`.
  have hDC := (hK.closure.of_isClosed_subset h.isClosed hDK).totallyBounded
    |>.eventually_subset_thickening_of_subset_innerLimit h.innerLimit_eq.ge
      (ENNReal.ofReal_pos.1 hδ)
  -- The points of `closure K` at distance at least `δ` from `D` form a compact set
  -- disjoint from `D`, which `C i` eventually misses.
  obtain ⟨U, hU, hCU⟩ := h.exists_mem_nhdsSet_eventually_disjoint
    (hK.closure.inter_right (isClosed_le continuous_const continuous_infEDist))
    (disjoint_left.2 fun y hy hyD =>
      hδ.ne' (nonpos_iff_eq_zero.1 (hy.2.trans_eq (infEDist_zero_of_mem hyD))))
  filter_upwards [hDC, hCU, hCK] with i hi hiU hiK
  refine (hausdorffEDist_le_of_infEDist (fun y hy => ?_) fun x hx =>
    (mem_thickening_iff_infEDist_lt.1 (hi hx)).le).trans_lt hδε
  exact (not_le.1 fun hyδ => disjoint_left.1 hiU hy
    (subset_of_mem_nhdsSet hU ⟨subset_closure (hiK hy), hyδ⟩)).le

/-- **Pompeiu–Hausdorff criterion.** If the sets `C i` eventually lie in a compact set `K`, for
instance in a bounded set of a proper metric space, then `C i` converges to a closed set `D` in
the sense of Kuratowski exactly when the Hausdorff extended distance from `C i` to `D` tends to
`0`. -/
theorem isKuratowskiLimit_iff_tendsto_hausdorffEDist {K : Set X} (hK : IsCompact K)
    (hCK : ∀ᶠ i in l, C i ⊆ K) (hD : IsClosed D) :
    IsKuratowskiLimit l C D ↔ Tendsto (fun i => hausdorffEDist (C i) D) l (𝓝 0) :=
  ⟨fun h => h.tendsto_hausdorffEDist hK hCK, isKuratowskiLimit_of_tendsto_hausdorffEDist hD⟩

end PseudoEMetricSpace

section PseudoMetricSpace

variable [PseudoMetricSpace X]

/-- The distances from a point of the inner limit to the sets tend to `0`. -/
theorem tendsto_infDist_zero_of_mem_innerLimit {x : X} (hx : x ∈ innerLimit l C) :
    Tendsto (fun i ↦ infDist x (C i)) l (𝓝 0) := by
  simpa only [infDist, Function.comp_def, ENNReal.toReal_zero] using
    (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (mem_innerLimit_iff_tendsto_infEDist.1 hx)

/-- The distances from a point of a Kuratowski limit to the sets tend to `0`. -/
theorem IsKuratowskiLimit.tendsto_infDist_zero (h : IsKuratowskiLimit l C D) {x : X}
    (hx : x ∈ D) : Tendsto (fun i ↦ infDist x (C i)) l (𝓝 0) :=
  tendsto_infDist_zero_of_mem_innerLimit (mem_innerLimit_iff.2 (h.eventually_inter_nonempty x hx))

/-- The distances from the points near a point outside the outer limit to the sets are eventually
bounded below by a positive constant. The sets have to be nonempty, since `infDist x ∅ = 0`. -/
theorem exists_pos_eventually_le_infDist_of_notMem_outerLimit (hne : ∀ᶠ i in l, (C i).Nonempty)
    {x : X} (hx : x ∉ outerLimit l C) :
    ∃ c > 0, ∀ᶠ y : ι × X in l ×ˢ 𝓝 x, c ≤ infDist y.2 (C y.1) := by
  obtain ⟨U, hU, hCU⟩ : ∃ U ∈ 𝓝 x, ∀ᶠ i in l, ¬(C i ∩ U).Nonempty := by
    simpa only [mem_outerLimit_iff, not_forall, not_frequently, exists_prop] using hx
  obtain ⟨ε, hε, hεU⟩ := Metric.mem_nhds_iff.1 hU
  refine ⟨ε / 2, half_pos hε, ?_⟩
  filter_upwards [prod_mem_prod (inter_mem hCU hne) (ball_mem_nhds x (half_pos hε))]
    with y ⟨⟨h1, h2⟩, h3⟩
  refine (le_infDist h2).2 fun p hp ↦ not_lt.1 fun hlt ↦ h1 ⟨p, hp, hεU ?_⟩
  have h4 := dist_triangle_left p x y.2
  rw [mem_ball] at h3 ⊢
  linarith

/-- The distances from the points near a point outside a Kuratowski limit to the sets are eventually
bounded below by a positive constant. The sets have to be nonempty, since `infDist x ∅ = 0`. -/
theorem IsKuratowskiLimit.exists_pos_eventually_le_infDist (h : IsKuratowskiLimit l C D)
    (hne : ∀ᶠ i in l, (C i).Nonempty) {x : X} (hx : x ∉ D) :
    ∃ c > 0, ∀ᶠ y : ι × X in l ×ˢ 𝓝 x, c ≤ infDist y.2 (C y.1) :=
  exists_pos_eventually_le_infDist_of_notMem_outerLimit hne fun hx' ↦
    hx ((isKuratowskiLimit_iff_outerLimit_subset_and_subset_innerLimit.1 h).1 hx')

end PseudoMetricSpace

/-- If for each `x` some choice of nearest points in `C i` converges to a nearest point in the
closed set `D`, then the sets converge to `D` in the sense of Kuratowski. -/
theorem isKuratowskiLimit_of_tendsto_nearestPoints [PseudoMetricSpace X] (hD : IsClosed D)
    (h : ∀ x, ∃ (p : ι → X) (q : X), (∀ᶠ i in l, p i ∈ nearestPoints (C i) x) ∧
      q ∈ nearestPoints D x ∧ Tendsto p l (𝓝 q)) :
    IsKuratowskiLimit l C D := by
  refine isKuratowskiLimit_of_tendsto_infEDist hD fun x ↦ ?_
  obtain ⟨p, q, hp, hq, hpq⟩ := h x
  rw [infEDist_eq_ofReal_dist_of_mem_nearestPoints hq]
  refine (ENNReal.tendsto_ofReal (tendsto_const_nhds.dist hpq)).congr' ?_
  exact hp.mono fun _ hi ↦ (infEDist_eq_ofReal_dist_of_mem_nearestPoints hi).symm

section ProperSpace

variable [PseudoMetricSpace X] [ProperSpace X]

/-- **Kuratowski limits have converging distance functions.** In a proper metric space, if `C i`
converges to `D` in the sense of Kuratowski, then the distance from every point `x` to `C i` tends
to the distance from `x` to `D`. -/
theorem IsKuratowskiLimit.tendsto_infEDist (h : IsKuratowskiLimit l C D) (x : X) :
    Tendsto (fun i => infEDist x (C i)) l (𝓝 (infEDist x D)) := by
  refine tendsto_of_le_liminf_of_limsup_le ((le_liminf_iff).2 fun r hr => ?_)
    ((limsup_infEDist_le_infEDist_innerLimit x).trans
      (infEDist_anti fun y hy => mem_innerLimit_iff.2 (h.eventually_inter_nonempty y hy)))
  -- For `r < ρ < infEDist x D`, the compact ball `closedBall x ρ` misses `D`, so `C i` eventually
  -- misses it too and stays at distance at least `ρ` from `x`.
  obtain ⟨ρ, hρ, hrρ, hρD⟩ := ENNReal.lt_iff_exists_real_btwn.1 hr
  obtain ⟨U, hU, hCU⟩ := h.exists_mem_nhdsSet_eventually_disjoint (isCompact_closedBall x ρ)
    (disjoint_left.2 fun y hy hyD => (hρD.trans_le (infEDist_le_edist_of_mem hyD)).not_ge
      ((edist_le_ofReal hρ).2 (mem_closedBall'.1 hy)))
  filter_upwards [hCU] with i hi
  refine hrρ.trans_le (le_infEDist.2 fun y hy => ?_)
  have hyρ : ρ < dist x y :=
    not_le.1 fun hxy => disjoint_left.1 hi hy (subset_of_mem_nhdsSet hU (mem_closedBall'.2 hxy))
  rw [edist_dist]
  exact ENNReal.ofReal_le_ofReal hyρ.le

/-- **Distance-function criterion.** In a proper metric space, a family of sets `C i` converges in
the sense of Kuratowski to a closed set `D` exactly when, for every point `x`, the distance from `x`
to `C i` tends to the distance from `x` to `D`. The distance to the empty set is `⊤`, so the
convergence to `∅` is the statement that the sets eventually leave every ball. -/
theorem isKuratowskiLimit_iff_tendsto_infEDist (hD : IsClosed D) :
    IsKuratowskiLimit l C D ↔ ∀ x, Tendsto (fun i => infEDist x (C i)) l (𝓝 (infEDist x D)) :=
  ⟨IsKuratowskiLimit.tendsto_infEDist, isKuratowskiLimit_of_tendsto_infEDist hD⟩

/-- If `q` is the unique point of the Kuratowski limit nearest to `x`, any choice of nearest
points to `x` in the approximating sets converges to `q`. -/
theorem IsKuratowskiLimit.tendsto_of_mem_nearestPoints (h : IsKuratowskiLimit l C D)
    {x q : X} {p : ι → X} (hp : ∀ᶠ i in l, p i ∈ nearestPoints (C i) x)
    (hq : nearestPoints D x = {q}) : Tendsto p l (𝓝 q) := by
  have hq' := (eq_singleton_iff_unique_mem.1 hq).1
  have hd : Tendsto (fun i ↦ dist x (p i)) l (𝓝 (infDist x D)) := by
    have he : Tendsto (fun i ↦ ENNReal.ofReal (dist x (p i))) l (𝓝 (infEDist x D)) :=
      (h.tendsto_infEDist x).congr' (hp.mono fun _ hi ↦
        infEDist_eq_ofReal_dist_of_mem_nearestPoints hi)
    rw [infEDist_eq_ofReal_dist_of_mem_nearestPoints hq'] at he
    rw [← (mem_nearestPoints_iff.1 hq').2]
    simpa only [Function.comp_def, ENNReal.toReal_ofReal dist_nonneg] using
      (ENNReal.tendsto_toReal ENNReal.ofReal_ne_top).comp he
  -- A compact ball traps the nearest points. Each cluster point realizes the limiting distance.
  obtain ⟨r, hr⟩ := exists_gt (infDist x D)
  refine (isCompact_closedBall x r).tendsto_nhds_of_unique_mapClusterPt
    ((hd.eventually (gt_mem_nhds hr)).mono fun i hi ↦ mem_closedBall'.2 hi.le) fun y _ hy ↦ ?_
  obtain ⟨U, hU, hpy⟩ := mapClusterPt_iff_ultrafilter.1 hy
  have hyD : y ∈ D := (h.comp (tendsto_id.mono_left hU)).mem_of_tendsto
    ((hp.filter_mono hU).mono fun i hi ↦ nearestPoints_subset (C i) x hi) hpy
  rw [← mem_singleton_iff, ← hq, mem_nearestPoints_iff]
  exact ⟨hyD, tendsto_nhds_unique (tendsto_const_nhds.dist hpy) (hd.mono_left hU)⟩

end ProperSpace

end TauCeti
