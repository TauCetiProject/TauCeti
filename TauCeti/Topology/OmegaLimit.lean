/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Dynamics.Flow
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.MetricSpace.Bounded
public import Mathlib.Topology.MetricSpace.Thickening
public import Mathlib.Topology.Order.IntermediateValue
public import TauCeti.Topology.MapClusterPt
import Mathlib.Dynamics.OmegaLimit
import Mathlib.Topology.Order.Compact
import TauCeti.Topology.Connected.TotallyDisconnected
import TauCeti.Topology.Frontier

/-!
# The ω-limit set of a curve

For a curve `u : ℝ → X`, the ω-limit set is the cluster set along `atTop`, equivalently the nested
intersection of the closed tails `closure (u '' Ici T)` for `T ≥ a`. We use `MapClusterPt` because
a curve supplies only a time parameter, whereas Mathlib’s `omegaLimit` also takes a set of initial
points. In a Hausdorff space the ω-limit set is preconnected if `u` is continuous on `Ici a` and
maps that half-line into a compact set.

For continuous curves on a closed ray in a linear continuum, the image has compact closure
in a weakly locally compact R₁ space exactly when the ω-limit set is nonempty and compact.
In a proper pseudometric space this says the image is bounded exactly when the ω-limit set
is nonempty and bounded. This recovers compact orbit closures in Poincaré–Bendixson arguments.

The preconnectedness result is used in
`TauCeti/Analysis/Calculus/Morse/Convergence.lean`, where the ω-limit set of a negative gradient
trajectory is shown to consist of critical points and, being preconnected inside a finite critical
locus, to be a single point.

## Main results

* `TauCeti.setOf_mapClusterPt_atTop_eq_iInter` — the ω-limit set of a curve is the intersection of
  the closures of its tails.
* `TauCeti.isPreconnected_setOf_mapClusterPt_atTop` — the ω-limit set of a curve in a Hausdorff
  space is preconnected if it is continuous on `Ici a` and maps `Ici a` into a compact set `K`.
* `TauCeti.exists_tendsto_atTop_of_setOf_mapClusterPt_subset_of_isTotallyDisconnected` — such a
  curve whose ω-limit set lies in a totally disconnected set converges to a point of that set.
* `TauCeti.exists_tendsto_atTop_of_setOf_mapClusterPt_subset` — the case of a finite set.
* `ContinuousOn.isCompact_closure_image_Ici_iff_nonempty_isCompact_setOf_mapClusterPt` —
  the compact closure criterion for continuous curves in weakly locally compact R₁ spaces.
* `ContinuousOn.isBounded_image_Ici_iff_nonempty_isBounded_setOf_mapClusterPt` — in a proper
  pseudometric space a continuous curve on a closed ray has bounded image exactly when its
  ω-limit set is nonempty and bounded.
* `TauCeti.eventually_mem_thickening_setOf_mapClusterPt_atTop` — in a proper pseudometric space a
  curve with bounded image of a half-line eventually lies in every thickening of its ω-limit set.
* `Flow.mapClusterPt_atTop_flow` — the ω-limit set of an orbit of a flow of `ℝ` is invariant
  under the flow.

## References

* M. Audin, M. Damian, *Morse Theory and Floer Homology*, Springer Universitext, 2014, Chapter 2.
-/

public section

namespace TauCeti

open Filter Set Topology

variable {X : Type*} [TopologicalSpace X] {u : ℝ → X} {K : Set X} {a : ℝ}

/-- **The ω-limit set of a curve is the intersection of the closures of its tails.** The
intersection may be taken over the tails starting at any time `T ≥ a`, since those still form a
basis of `atTop`; the half-line `Set.Ici a` is the domain on which the curve is later assumed
continuous. -/
theorem setOf_mapClusterPt_atTop_eq_iInter (u : ℝ → X) (a : ℝ) :
    {x | MapClusterPt x atTop u} = ⋂ T : ↥(Ici a), closure (u '' Ici (T : ℝ)) := by
  ext x
  simp only [mem_ofPred_eq, MapClusterPt, clusterPt_iff_forall_mem_closure, mem_iInter]
  refine ⟨fun h T => h _ (image_mem_map (Ici_mem_atTop _)), fun h s hs => ?_⟩
  obtain ⟨T, hT⟩ := mem_atTop_sets.mp (mem_map.mp hs)
  refine closure_mono ?_ (h ⟨max T a, mem_Ici.mpr (le_max_right T a)⟩)
  rintro _ ⟨t, ht, rfl⟩
  exact hT t ((le_max_left _ _).trans ht)

/-- The ω-limit set of a curve in a Hausdorff space is preconnected if the curve is continuous
on a half-line and maps it into a compact set. -/
theorem isPreconnected_setOf_mapClusterPt_atTop [T2Space X] (hK : IsCompact K)
    (hu : ContinuousOn u (Ici a)) (hmaps : MapsTo u (Ici a) K) :
    IsPreconnected {x | MapClusterPt x atTop u} := by
  have hev : ∀ᶠ t in atTop, u t ∈ K := (eventually_ge_atTop a).mono hmaps
  exact ((atTop_basis' a).isConnected_setOf_mapClusterPt
    (fun _ _ ↦ isPreconnected_Ici) (fun _ ht ↦ hu.mono (Ici_subset_Ici.mpr ht))
    hK hev).isPreconnected

/-- A continuous curve on a closed ray in a linear continuum has image with compact closure
in a weakly locally compact R₁ space exactly when its cluster set at infinity is nonempty
and compact. -/
theorem _root_.ContinuousOn.isCompact_closure_image_Ici_iff_nonempty_isCompact_setOf_mapClusterPt
    {T X : Type*} [ConditionallyCompleteLinearOrder T] [DenselyOrdered T]
    [TopologicalSpace T] [OrderTopology T] [TopologicalSpace X] [R1Space X]
    [WeaklyLocallyCompactSpace X] {γ : T → X} {a : T} (hγ : ContinuousOn γ (Ici a)) :
    IsCompact (closure (γ '' Ici a)) ↔
      {x | MapClusterPt x atTop γ}.Nonempty ∧ IsCompact {x | MapClusterPt x atTop γ} := by
  constructor
  · intro hc
    have he : ∀ᶠ t in atTop, γ t ∈ closure (γ '' Ici a) :=
      (eventually_ge_atTop a).mono fun t ht ↦ subset_closure (mem_image_of_mem γ ht)
    obtain ⟨x, _, hx⟩ := hc.exists_mapClusterPt_of_frequently he.frequently
    exact ⟨⟨x, hx⟩, hc.of_isClosed_subset isClosed_setOfPred_clusterPt fun _ hy ↦
      mapClusterPt_atTop_iff_forall_mem_closure.mp hy a⟩
  · rintro ⟨⟨x, hx⟩, hc⟩
    obtain ⟨U, ho, hU, hcl⟩ := exists_isOpen_superset_and_isCompact_closure hc
    have hfront : IsCompact (frontier U) :=
      hcl.of_isClosed_subset isClosed_frontier frontier_subset_closure
    -- Frequent crossings would give a cluster point on the frontier of U.
    have hav : ∀ᶠ t in atTop, γ t ∉ frontier U := by
      by_contra! h
      obtain ⟨y, hy, hcy⟩ := hfront.exists_mapClusterPt_of_frequently h
      exact Set.disjoint_left.mp (disjoint_frontier_iff_isOpen.mpr ho) hy (hU hcy)
    obtain ⟨b, hab, havoid⟩ :=
      ((eventually_ge_atTop a).and (eventually_forall_ge_atTop.mpr hav)).exists
    -- A connected tail meeting U cannot leave it without crossing the frontier.
    have htail := isPreconnected_Ici.image γ (hγ.mono (Ici_subset_Ici.mpr hab))
    have hsub : γ '' Ici b ⊆ U := by
      apply htail.subset_of_disjoint_frontier
      · rw [Set.disjoint_left]
        rintro _ ⟨t, ht, rfl⟩ hf
        exact havoid t ht hf
      · obtain ⟨t, ht, hmem⟩ := frequently_atTop.mp
          (mapClusterPt_iff_frequently.mp hx _ (ho.mem_nhds (hU hx))) b
        exact ⟨γ t, mem_image_of_mem γ ht, hmem⟩
    have hinit : IsCompact (γ '' Icc a b) :=
      isCompact_Icc.image_of_continuousOn (hγ.mono Icc_subset_Ici_self)
    rw [← Icc_union_Ici_eq_Ici hab, image_union, closure_union]
    exact hinit.closure.union (hcl.of_isClosed_subset isClosed_closure (closure_mono hsub))

open Bornology (IsBounded) in
/-- A continuous curve on a closed ray in a linear continuum has bounded image in a
proper pseudometric space exactly when its cluster set at infinity is nonempty and bounded. -/
theorem _root_.ContinuousOn.isBounded_image_Ici_iff_nonempty_isBounded_setOf_mapClusterPt
    {T X : Type*} [ConditionallyCompleteLinearOrder T] [DenselyOrdered T]
    [TopologicalSpace T] [OrderTopology T] [PseudoMetricSpace X] [ProperSpace X]
    {γ : T → X} {a : T} (hγ : ContinuousOn γ (Ici a)) :
    IsBounded (γ '' Ici a) ↔
      {x | MapClusterPt x atTop γ}.Nonempty ∧ IsBounded {x | MapClusterPt x atTop γ} := by
  rw [← Metric.isBounded_closure_iff (s := γ '' Ici a)]
  refine Iff.trans ⟨fun h ↦ Metric.isCompact_of_isClosed_isBounded isClosed_closure h,
    IsCompact.isBounded⟩ ?_
  rw [hγ.isCompact_closure_image_Ici_iff_nonempty_isCompact_setOf_mapClusterPt]
  exact and_congr_right' ⟨IsCompact.isBounded,
    Metric.isCompact_of_isClosed_isBounded isClosed_setOfPred_clusterPt⟩

open Bornology (IsBounded) in
/-- **A bounded curve approaches its ω-limit set.** In a proper pseudometric space, a curve whose
image of a half-line `[a, ∞)` is bounded eventually lies in the `ε`-thickening of its ω-limit set,
for every `ε > 0`. -/
theorem eventually_mem_thickening_setOf_mapClusterPt_atTop {X : Type*} [PseudoMetricSpace X]
    [ProperSpace X] {u : ℝ → X} {a ε : ℝ} (hb : IsBounded (u '' Ici a)) (hε : 0 < ε) :
    ∀ᶠ t in atTop, u t ∈ Metric.thickening ε {x | MapClusterPt x atTop u} :=
  hb.isCompact_closure.tendsto_nhdsSet_of_mapClusterPt
    ((eventually_ge_atTop a).mono fun _ ht ↦ subset_closure (mem_image_of_mem u ht))
    (fun _ _ hx ↦ hx) (Metric.thickening_mem_nhdsSet _ hε)

/-- **A curve whose ω-limit points lie in a totally disconnected set converges.** If a curve,
continuous on a half-line `[a, ∞)`, maps it into a compact set and its ω-limit set lies in a totally
disconnected set `C`, then it converges to a point of `C`: its ω-limit set is nonempty and
preconnected, hence a single point. This applies for instance when the points of `C` are isolated
in `C` (`IsDiscrete C`), as for the nondegenerate periodic orbits of a time-periodic vector field
in the space of loops. -/
theorem exists_tendsto_atTop_of_setOf_mapClusterPt_subset_of_isTotallyDisconnected [T2Space X]
    (hK : IsCompact K) (hu : ContinuousOn u (Ici a)) (hmaps : MapsTo u (Ici a) K) {C : Set X}
    (hC : IsTotallyDisconnected C) (hsub : {x | MapClusterPt x atTop u} ⊆ C) :
    ∃ x ∈ C, Tendsto u atTop (𝓝 x) := by
  have hev : ∀ᶠ t in atTop, u t ∈ K := by
    filter_upwards [eventually_ge_atTop a] with t ht using hmaps ht
  obtain ⟨p, -, hp⟩ := hK.exists_mapClusterPt (tendsto_principal.mpr hev)
  have hone : ∀ x ∈ K, MapClusterPt x atTop u → x = p := fun x _ hx ↦
    hC _ hsub (isPreconnected_setOf_mapClusterPt_atTop hK hu hmaps) hx hp
  exact ⟨p, hsub hp, hK.tendsto_nhds_of_unique_mapClusterPt hev hone⟩

/-- **A curve with finitely many ω-limit points converges.** If a curve, continuous on a half-line
`[a, ∞)`, maps it into a compact set and its ω-limit set lies in a finite set `C`, then it
converges to a point of `C`: its ω-limit set is nonempty and preconnected, hence a single point. -/
theorem exists_tendsto_atTop_of_setOf_mapClusterPt_subset [T2Space X] (hK : IsCompact K)
    (hu : ContinuousOn u (Ici a)) (hmaps : MapsTo u (Ici a) K) {C : Set X} (hC : C.Finite)
    (hsub : {x | MapClusterPt x atTop u} ⊆ C) : ∃ x ∈ C, Tendsto u atTop (𝓝 x) :=
  exists_tendsto_atTop_of_setOf_mapClusterPt_subset_of_isTotallyDisconnected hK hu hmaps
    hC.isDiscrete.isTotallyDisconnected hsub

end TauCeti

namespace Flow

open Filter Topology

/-- **The ω-limit set of an orbit of a flow is invariant.** If `z` is a cluster point at `+∞` of
the orbit `t ↦ φ t y` of a flow of `ℝ`, so is `φ s z` for every time `s`. This is Mathlib's
`Flow.isInvariant_omegaLimit` for the ω-limit set of the single point `y`. -/
theorem mapClusterPt_atTop_flow {α : Type*} [TopologicalSpace α] {φ : Flow ℝ α} {y z : α}
    (hz : MapClusterPt z atTop fun t ↦ φ t y) (s : ℝ) :
    MapClusterPt (φ s z) atTop fun t ↦ φ t y := by
  have hω := (mem_omegaLimit_singleton_iff_mapClusterPt (f := atTop) (ϕ := φ) y z).2 hz
  exact (mem_omegaLimit_singleton_iff_mapClusterPt (f := atTop) (ϕ := φ) y _).1
    (isInvariant_omegaLimit atTop φ {y} (fun t ↦ tendsto_atTop_add_const_left _ t tendsto_id) s hω)

end Flow
