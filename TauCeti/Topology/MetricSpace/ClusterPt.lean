/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Dynamics.FixedPoints.Defs
public import Mathlib.Topology.MetricSpace.Thickening
public import TauCeti.Topology.MapClusterPt
import TauCeti.Topology.Connected.TotallyDisconnected

/-!
# Cluster points of sequences with vanishing steps

Let `u : ℕ → X` be a sequence in a pseudometric space whose steps `dist (u (n + 1)) (u n)` tend
to `0`. If `u` eventually stays in a compact set, then its set of cluster points is nonempty,
compact and connected: to pass between neighbourhoods of two separated pieces of the cluster set,
the sequence takes small steps, so it lands infinitely often in the compact region between them,
which would then contain a cluster point. This is the discrete counterpart of the
connectedness of the ω-limit set of a continuous curve,
`TauCeti.isPreconnected_setOf_mapClusterPt_atTop`, and the metric counterpart of
`TauCeti.mapClusterPt_atTop_iff_of_tendsto_sub`, which identifies the cluster set of a real
sequence with vanishing increments as an interval.

Two consequences are used to show convergence of iterative methods. If the cluster set lies in a
totally disconnected set, for instance a finite set of a metric space, the sequence converges.
And if the sequence moves less and less under a map `f`, in the sense that
`dist (f (u n)) (u n) → 0`, every cluster point at which `f` is continuous is a fixed point of
`f`. For an orbit `u n = f^[n] x` the two hypotheses on steps coincide. So a bounded orbit of a
continuous map in a proper metric space, with steps tending to `0`, accumulates on a nonempty
compact connected set of fixed points, and converges if only finitely many fixed points can be
its limits. This is how the convergence of the iterates of an energy-decreasing update, such as
that of a modern Hopfield network, is deduced from the decrease of the energy.

## Main results

* `TauCeti.isPreconnected_setOf_mapClusterPt_atTop_of_tendsto_dist`,
  `TauCeti.isConnected_setOf_mapClusterPt_atTop_of_tendsto_dist`: a sequence with vanishing steps
  eventually in a compact set has a connected set of cluster points.
* `TauCeti.exists_tendsto_atTop_of_setOf_mapClusterPt_subset_of_tendsto_dist`: such a sequence in
  a metric space converges if its cluster points lie in a finite set; the version
  `exists_tendsto_atTop_of_setOf_mapClusterPt_subset_of_isTotallyDisconnected_of_tendsto_dist`
  asks only for a totally disconnected set, in any pseudometric space.
* `MapClusterPt.isFixedPt_of_tendsto_dist`: a cluster point of a sequence moved less and less by
  `f`, at which `f` is continuous, is a fixed point of `f`.

## References

* A. M. Ostrowski, *Solution of Equations in Euclidean and Banach Spaces*, Academic Press, 1973:
  the cluster set of a bounded sequence in `ℝⁿ` with vanishing steps is a continuum.
-/

public section

open Filter Set Metric Topology

namespace TauCeti

variable {X : Type*}

section PseudoMetric

variable [PseudoMetricSpace X] {u : ℕ → X} {K : Set X}

/-- **Ostrowski's theorem.** The cluster points of a sequence in a pseudometric space whose steps
`dist (u (n + 1)) (u n)` tend to `0` form a preconnected set, provided the sequence eventually
takes values in a compact set. -/
theorem isPreconnected_setOf_mapClusterPt_atTop_of_tendsto_dist (hK : IsCompact K)
    (hu : ∀ᶠ n in atTop, u n ∈ K)
    (hd : Tendsto (fun n ↦ dist (u (n + 1)) (u n)) atTop (𝓝 0)) :
    IsPreconnected {x | MapClusterPt x atTop u} := by
  set C := {x | MapClusterPt x atTop u}
  have hCcl : IsClosed C := isClosed_setOfPred_clusterPt
  refine (isPreconnected_iff_subset_of_fully_disjoint_closed hCcl).2 fun s t hs ht hCst hst ↦ ?_
  by_contra! h
  obtain ⟨⟨q, hqC, hqs⟩, ⟨p, hpC, hpt⟩⟩ := And.imp not_subset.1 not_subset.1 h
  -- The two pieces of the cluster set have disjoint `δ`-thickenings.
  obtain ⟨δ, hδ, hPQ⟩ := (hst.mono (inter_subset_right (s := C)) (inter_subset_right (s := C)))
    |>.exists_thickenings ((hK.isCompact_setOf_mapClusterPt hu).inter_right hs)
      (hCcl.inter ht)
  set U := thickening (δ / 2) (C ∩ s)
  set V := thickening (δ / 2) (C ∩ t)
  have hUV : ∀ x, x ∈ U → x ∈ V → False := fun x hxU hxV ↦ hPQ.ne_of_mem
    (thickening_mono (half_le_self hδ.le) _ hxU) (thickening_mono (half_le_self hδ.le) _ hxV) rfl
  -- Passing from `U` to `V` with steps shorter than `δ / 2`, the sequence leaves `U ∪ V`.
  have hout : ∃ᶠ n in atTop, u n ∈ K \ (U ∪ V) := by
    rw [frequently_atTop]
    intro N
    obtain ⟨M, hM⟩ := eventually_atTop.1 ((hd.eventually (gt_mem_nhds (half_pos hδ))).and hu)
    obtain ⟨n, hn, hnU⟩ := frequently_atTop.1 (hpC.frequently (isOpen_thickening.mem_nhds
      (self_subset_thickening (half_pos hδ) (C ∩ s) ⟨hpC, (hCst hpC).resolve_right hpt⟩))) (max N M)
    obtain ⟨m, hm, hmV⟩ := frequently_atTop.1 (hqC.frequently (isOpen_thickening.mem_nhds
      (self_subset_thickening (half_pos hδ) (C ∩ t) ⟨hqC, (hCst hqC).resolve_left hqs⟩))) n
    induction m, hm using Nat.le_induction with
    | base => exact (hUV _ hnU hmV).elim
    | succ m hnm ih =>
      by_cases hmV' : u m ∈ V
      · exact ih hmV'
      have hMm := hM m ((le_of_max_le_right hn).trans hnm)
      by_cases hmU : u m ∈ U
      · obtain ⟨z, hz, hdz⟩ := mem_thickening_iff.1 hmU
        refine (hPQ.ne_of_mem (mem_thickening_iff.2 ⟨z, hz, ?_⟩)
          (thickening_mono (half_le_self hδ.le) _ hmV) rfl).elim
        linarith [dist_triangle (u (m + 1)) (u m) z, hMm.1]
      · exact ⟨m, (le_of_max_le_left hn).trans hnm, hMm.2, by simp [hmU, hmV']⟩
  -- A cluster point outside `U ∪ V` contradicts `C ⊆ s ∪ t`.
  obtain ⟨z, ⟨-, hzUV⟩, hz⟩ :=
    (hK.diff (isOpen_thickening.union isOpen_thickening)).exists_mapClusterPt_of_frequently hout
  rcases hCst hz with hzs | hzt
  · exact hzUV (Or.inl (self_subset_thickening (half_pos hδ) (C ∩ s) ⟨hz, hzs⟩))
  · exact hzUV (Or.inr (self_subset_thickening (half_pos hδ) (C ∩ t) ⟨hz, hzt⟩))

/-- **Ostrowski's theorem.** The cluster points of a sequence in a pseudometric space whose steps
`dist (u (n + 1)) (u n)` tend to `0` form a connected set, provided the sequence eventually
takes values in a compact set. -/
theorem isConnected_setOf_mapClusterPt_atTop_of_tendsto_dist (hK : IsCompact K)
    (hu : ∀ᶠ n in atTop, u n ∈ K)
    (hd : Tendsto (fun n ↦ dist (u (n + 1)) (u n)) atTop (𝓝 0)) :
    IsConnected {x | MapClusterPt x atTop u} :=
  ⟨let ⟨x, _, hx⟩ := hK.exists_mapClusterPt_of_frequently hu.frequently; ⟨x, hx⟩,
    isPreconnected_setOf_mapClusterPt_atTop_of_tendsto_dist hK hu hd⟩

/-- **A sequence with vanishing steps whose cluster points lie in a totally disconnected set
converges.** If a sequence eventually takes values in a compact set, its steps tend to `0` and its
cluster points lie in a totally disconnected set `C`, then it converges to a point of `C`: its set
of cluster points is nonempty and preconnected, hence a single point. -/
theorem exists_tendsto_atTop_of_setOf_mapClusterPt_subset_of_isTotallyDisconnected_of_tendsto_dist
    (hK : IsCompact K) (hu : ∀ᶠ n in atTop, u n ∈ K)
    (hd : Tendsto (fun n ↦ dist (u (n + 1)) (u n)) atTop (𝓝 0)) {C : Set X}
    (hC : IsTotallyDisconnected C) (hsub : {x | MapClusterPt x atTop u} ⊆ C) :
    ∃ x ∈ C, Tendsto u atTop (𝓝 x) := by
  obtain ⟨p, -, hp⟩ := hK.exists_mapClusterPt_of_frequently hu.frequently
  have hone : ∀ x ∈ K, MapClusterPt x atTop u → x = p := fun x _ hx ↦
    hC _ hsub (isPreconnected_setOf_mapClusterPt_atTop_of_tendsto_dist hK hu hd) hx hp
  exact ⟨p, hsub hp, hK.tendsto_nhds_of_unique_mapClusterPt hu hone⟩

end PseudoMetric

/-- **A sequence with vanishing steps and finitely many cluster points converges.** If a sequence
in a metric space eventually takes values in a compact set, its steps tend to `0` and its cluster
points lie in a finite set `C`, then it converges to a point of `C`. -/
theorem exists_tendsto_atTop_of_setOf_mapClusterPt_subset_of_tendsto_dist [MetricSpace X]
    {u : ℕ → X} {K : Set X} (hK : IsCompact K) (hu : ∀ᶠ n in atTop, u n ∈ K)
    (hd : Tendsto (fun n ↦ dist (u (n + 1)) (u n)) atTop (𝓝 0)) {C : Set X} (hC : C.Finite)
    (hsub : {x | MapClusterPt x atTop u} ⊆ C) : ∃ x ∈ C, Tendsto u atTop (𝓝 x) :=
  exists_tendsto_atTop_of_setOf_mapClusterPt_subset_of_isTotallyDisconnected_of_tendsto_dist hK
    hu hd hC.isDiscrete.isTotallyDisconnected hsub

end TauCeti

/-- **Cluster points of an asymptotically fixed sequence are fixed.** If a family `u` in a
metric space is moved less and less by `f`, in the sense that `dist (f (u i)) (u i) → 0` along
`l`, then every cluster point of `u` along `l` at which `f` is continuous is a fixed point of `f`.
For an orbit `u n = f^[n] x` the hypothesis says that the steps `dist (u (n + 1)) (u n)` tend
to `0`. -/
theorem MapClusterPt.isFixedPt_of_tendsto_dist {X ι : Type*} [MetricSpace X] {l : Filter ι}
    {u : ι → X} {f : X → X} {z : X} (hz : MapClusterPt z l u) (hf : ContinuousAt f z)
    (hd : Tendsto (fun i ↦ dist (f (u i)) (u i)) l (𝓝 0)) : Function.IsFixedPt f z := by
  have hc := (hz.continuousAt_comp (hf.dist continuousAt_id)).clusterPt.mono hd
  exact dist_eq_zero.1 (eq_of_nhds_neBot hc.neBot)
