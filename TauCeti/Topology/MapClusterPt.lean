/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.ClusterPt
public import Mathlib.Topology.Separation.Hausdorff
public import TauCeti.Topology.Continuum
import TauCeti.Topology.Compactness.Compact

/-!
# Sets of cluster points

For a map converging along a nontrivial filter in a Hausdorff space,
`Filter.Tendsto.mapClusterPt_iff_eq` characterizes its cluster points, and
`Filter.Tendsto.setOf_mapClusterPt_eq_singleton` gives their set.
For a map eventually taking values in a compact set,
`IsCompact.exists_mapClusterPt_of_comp` lifts cluster points through continuous postcomposition.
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
