/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.ClusterPt
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Mathlib.Topology.Separation.Hausdorff
public import TauCeti.Topology.Continuum
import TauCeti.Topology.Compactness.Compact
import TauCeti.Topology.MetricSpace.Equicontinuity

/-!
# Sets of cluster points

For a map converging along a nontrivial filter in a Hausdorff space,
`Filter.Tendsto.mapClusterPt_iff_eq` characterizes its cluster points, and
`Filter.Tendsto.setOf_mapClusterPt_eq_singleton` gives their set.
In a pseudometric space, `MapClusterPt.tendsto_of_tendsto_dist` shows that a map whose distance to
each point of a set `D` converges tends to each of its cluster points in the closure of `D`.
For a map eventually taking values in a compact set,
`IsCompact.exists_mapClusterPt_of_comp` lifts cluster points through continuous postcomposition.
If a relation `p x i` frequently holds along a filter for some point `x` of a compact set `K`,
`IsCompact.exists_forall_mem_nhds_frequently_exists_mem` finds a point of `K` at which these
points `x` accumulate: near it the relation still frequently holds.
`Filter.HasBasis.isConnected_setOf_mapClusterPt`
proves connectedness for maps continuous on a preconnected basis and eventually contained in
a compact set, using `TauCeti.isConnected_iInter_of_directed` for the closures of basis images.
-/

public section

open Filter Set Topology

/-- A cluster point of a map converging along a nontrivial filter in a Hausdorff space is
exactly its limit. -/
theorem Filter.Tendsto.mapClusterPt_iff_eq {ι X : Type*}
    [TopologicalSpace X] [T2Space X] {u : ι → X} {f : Filter ι} [NeBot f] {p q : X}
    (h : Tendsto u f (𝓝 p)) : MapClusterPt q f u ↔ q = p := by
  constructor
  · intro hq
    have hc : ClusterPt q (𝓝 p) := hq.clusterPt.mono h
    exact eq_of_nhds_neBot hc.neBot
  · rintro rfl
    exact h.mapClusterPt

/-- If `u` converges to `p` along the nontrivial filter `f` in a Hausdorff space, then its set
of cluster points along `f` is exactly `{p}`. -/
theorem Filter.Tendsto.setOf_mapClusterPt_eq_singleton {ι X : Type*}
    [TopologicalSpace X] [T2Space X] {u : ι → X} {f : Filter ι} [NeBot f] {p : X}
    (h : Tendsto u f (𝓝 p)) : {q | MapClusterPt q f u} = {p} := by
  ext q
  exact h.mapClusterPt_iff_eq.trans mem_singleton_iff.symm

/-- **Convergence to a cluster point.** Let `x` be a family in a pseudometric space whose distance
to each point of a set `D` converges along a filter `l`. Then `x` converges along `l` to each of its
cluster points in the closure of `D`. For a Fejér monotone sequence, whose distances to the points
of `D` decrease, one convergent subsequence with limit in `closure D` thus gives convergence of the
whole sequence. -/
theorem MapClusterPt.tendsto_of_tendsto_dist {ι X : Type*} [PseudoMetricSpace X] {l : Filter ι}
    {x : ι → X} {D : Set X} {z : X} (hclu : MapClusterPt z l x) (hz : z ∈ closure D)
    (hD : ∀ c ∈ D, ∃ a : ℝ, Tendsto (fun i ↦ dist (x i) c) l (𝓝 a)) : Tendsto x l (𝓝 z) := by
  have : l.NeBot := (hclu.neBot.mono inf_le_right).of_map
  -- The limit of the distance to `c ∈ D` is the distance `dist z c` from the cluster point.
  have hDz (c : X) (hc : c ∈ D) : Tendsto (fun i ↦ dist (x i) c) l (𝓝 (dist z c)) := by
    obtain ⟨a, ha⟩ := hD c hc
    rwa [(ha.mapClusterPt_iff_eq).1
      (hclu.continuousAt_comp (LipschitzWith.dist_left c).continuous.continuousAt)]
  -- The distance functions `dist (x i)` are `1`-Lipschitz, so this extends to `closure D`.
  have hzz := TauCeti.tendsto_of_mem_closure_of_lipschitzWith
    (.of_forall fun i ↦ LipschitzWith.dist_right (x i))
    (((LipschitzWith.dist_right z).continuous.tendsto z).mono_left nhdsWithin_le_nhds) hDz hz
  rw [dist_self] at hzz
  exact tendsto_iff_dist_tendsto_zero.2 hzz

/-- Every cluster point of `g ∘ u` lifts to a cluster point of `u` in the compact set `K`,
provided `u` eventually takes values in `K` and `g` is continuous on `K` with Hausdorff codomain. -/
theorem IsCompact.exists_mapClusterPt_of_comp {ι X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y] {u : ι → X} {g : X → Y}
    {f : Filter ι} {K : Set X} {y : Y}
    (hK : IsCompact K) (hu : ∀ᶠ i in f, u i ∈ K) (hg : ContinuousOn g K)
    (hy : MapClusterPt y f (g ∘ u)) : ∃ z ∈ K, MapClusterPt z f u ∧ g z = y := by
  obtain ⟨U, hUf, hUy⟩ := mapClusterPt_iff_ultrafilter.mp hy
  have huU := hu.filter_mono hUf
  obtain ⟨z, hzK, hUz⟩ := hK.exists_tendsto_of_eventually_mem huU
  have hUz' := tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within u hUz huU
  exact ⟨z, hzK, hUz.mapClusterPt.mono hUf, tendsto_nhds_unique ((hg z hzK).tendsto.comp hUz') hUy⟩

/-- **Accumulation within a compact set.** Let `p x i` relate the points `x` of a compact set `K`
to the indices `i` of a filter `l`. If, frequently along `l`, the relation `p x i` holds for some
`x ∈ K`, then there is a point `a ∈ K` such that for every neighbourhood `s` of `a`, frequently
along `l`, the relation `p x i` holds for some `x ∈ s`. -/
theorem IsCompact.exists_forall_mem_nhds_frequently_exists_mem {ι X : Type*} [TopologicalSpace X]
    {K : Set X} (hK : IsCompact K) {l : Filter ι} {p : X → ι → Prop}
    (h : ∃ᶠ i in l, ∃ x ∈ K, p x i) : ∃ a ∈ K, ∀ s ∈ 𝓝 a, ∃ᶠ i in l, ∃ x ∈ s, p x i := by
  by_contra! H
  choose! s hs hev using H
  -- Finitely many of the neighbourhoods `s a` cover `K`, and each eventually sees no relation.
  obtain ⟨t, htK, hKt⟩ := hK.elim_nhds_subcover s hs
  refine h ((t.eventually_all.2 fun a ha ↦ hev a (htK a ha)).mono ?_)
  rintro i hi ⟨x, hxK, hx⟩
  obtain ⟨a, hat, hxa⟩ := mem_iUnion₂.1 (hKt hxK)
  exact hi a hat x hxa hx

/-- For a nontrivial filter with a preconnected basis, the cluster points of a map into a
Hausdorff space form a connected set if the map is continuous on each basis set and
eventually takes values in a compact set. -/
theorem Filter.HasBasis.isConnected_setOf_mapClusterPt {τ ι X : Type*} [TopologicalSpace τ]
    [TopologicalSpace X] [T2Space X] {f : Filter τ} [NeBot f] {p : ι → Prop} {s : ι → Set τ}
    {v : τ → X} {K : Set X}
    (hb : f.HasBasis p s) (hp : ∀ i, p i → IsPreconnected (s i))
    (hv : ∀ i, p i → ContinuousOn v (s i)) (hK : IsCompact K)
    (h : ∀ᶠ t in f, v t ∈ K) : IsConnected {y | MapClusterPt y f v} := by
  have hb' := hb.restrict_subset h
  let U : Set ι := {i | p i ∧ s i ⊆ {t | v t ∈ K}}
  let D (S : Set τ) := closure (v '' S)
  let C (i : U) := D (s i.val)
  obtain ⟨i, hi, _⟩ := hb'.mem_iff.mp univ_mem
  have : Nonempty U := ⟨⟨i, hi⟩⟩
  have hmono : Monotone D := fun _ _ hij ↦ closure_mono (image_mono hij)
  have heq : {y | MapClusterPt y f v} = ⋂ i, C i := by
    ext y
    simp only [mem_ofPred_eq, MapClusterPt, (hb'.map v).clusterPt_iff_forall_mem_closure,
      mem_iInter, C, D, Subtype.forall, U]
  have hdir : Directed (· ⊇ ·) C := by
    intro i j
    obtain ⟨k, hk, hsub⟩ := hb'.mem_iff.mp
      (inter_mem (hb'.mem_of_mem i.property) (hb'.mem_of_mem j.property))
    exact ⟨⟨k, hk⟩, hmono (hsub.trans inter_subset_left), hmono (hsub.trans inter_subset_right)⟩
  have hcompact (i : U) : IsCompact (C i) := hK.of_isClosed_subset isClosed_closure
    (closure_minimal (image_subset_iff.mpr i.property.2) hK.isClosed)
  have hnonempty (i : U) : (C i).Nonempty :=
    ((Filter.nonempty_of_mem (hb'.mem_of_mem i.property)).image _).closure
  have hpreconnected (i : U) : IsPreconnected (C i) :=
    ((hp i.val i.property.1).image v (hv i.val i.property.1)).closure
  exact heq.symm ▸ TauCeti.isConnected_iInter_of_directed hdir hnonempty hcompact hpreconnected
