/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.ConstMulAction
public import Mathlib.Topology.Bases
public import Mathlib.Topology.ClusterPt
public import Mathlib.Topology.GDelta.Basic
public import Mathlib.Topology.Separation.Hausdorff
public import TauCeti.Topology.Continuum
import TauCeti.Topology.Compactness.Compact

/-!
# Sets of cluster points

For a family of maps continuous in a parameter,
`TauCeti.isGδ_setOf_forall_mapClusterPt` describes the parameters for which
every point of a fixed set is a cluster point.

For a map converging along a nontrivial filter in a Hausdorff space,
`Filter.Tendsto.mapClusterPt_iff_eq` characterizes its cluster points, and
`Filter.Tendsto.setOf_mapClusterPt_eq_singleton` gives their set.
`MapClusterPt.eq_of_tendsto_comp` identifies the image of a cluster point with the limit of
the composite when the outer map is continuous at that point and its codomain is Hausdorff.
An inducing map preserves and reflects cluster points
(`Topology.IsInducing.mapClusterPt_comp_iff`); in particular so does multiplication by an
element of a group or by a nonzero element of a group with zero
(`TauCeti.mapClusterPt_const_smul_iff`, `TauCeti.mapClusterPt_const_smul_iff₀`).
For a map eventually taking values in a compact set,
`IsCompact.exists_mapClusterPt_of_comp` lifts cluster points through continuous postcomposition.
If a relation `p x i` frequently holds along a filter for some point `x` of a compact set `K`,
`IsCompact.exists_forall_mem_nhds_frequently_exists_mem` finds a point of `K` at which these
points `x` accumulate: near it the relation still frequently holds.
`Filter.HasBasis.isConnected_setOf_mapClusterPt`
proves connectedness for maps continuous on a preconnected basis and eventually contained in
a compact set, using `TauCeti.isConnected_iInter_of_directed` for the closures of basis images.
In an R₁ space, `IsCompact.isCompact_setOf_mapClusterPt` shows that the cluster points of a map
eventually taking values in a compact set form a compact set.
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

/-- If `q ∘ f` tends to `b` in a Hausdorff space and `q` is continuous at a cluster value `y`
of `f` along the same filter, then `q y = b`. -/
theorem MapClusterPt.eq_of_tendsto_comp {ι Y B : Type*}
    [TopologicalSpace Y] [TopologicalSpace B] [T2Space B] {l : Filter ι} {f : ι → Y}
    {q : Y → B} {y : Y} {b : B} (hy : MapClusterPt y l f) (hq : ContinuousAt q y)
    (h : Tendsto (q ∘ f) l (𝓝 b)) : q y = b := by
  have : NeBot l := (hy.clusterPt.neBot.mono inf_le_right).of_map
  exact h.mapClusterPt_iff_eq.1 (hy.continuousAt_comp hq)

/-- An inducing map preserves and reflects cluster points: `f x` is a cluster point of `f ∘ u`
exactly when `x` is a cluster point of `u`. -/
theorem Topology.IsInducing.mapClusterPt_comp_iff {ι X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {f : X → Y} (hf : IsInducing f) {l : Filter ι} {u : ι → X} {x : X} :
    MapClusterPt (f x) l (f ∘ u) ↔ MapClusterPt x l u :=
  mapClusterPt_comp.trans hf.mapClusterPt_iff

/-- Cluster points are compatible with multiplication by an element of a group. -/
theorem TauCeti.mapClusterPt_const_smul_iff {ι G X : Type*} [Group G] [TopologicalSpace X]
    [MulAction G X] [ContinuousConstSMul G X] {l : Filter ι} {u : ι → X} {x : X} (c : G) :
    MapClusterPt (c • x) l (fun n ↦ c • u n) ↔ MapClusterPt x l u :=
  (Homeomorph.smul c).isInducing.mapClusterPt_comp_iff

/-- Cluster points are compatible with multiplication by a nonzero element of a group with
zero. -/
theorem TauCeti.mapClusterPt_const_smul_iff₀ {ι G₀ X : Type*} [GroupWithZero G₀]
    [TopologicalSpace X] [MulAction G₀ X] [ContinuousConstSMul G₀ X] {l : Filter ι} {u : ι → X}
    {x : X} {c : G₀} (hc : c ≠ 0) :
    MapClusterPt (c • x) l (fun n ↦ c • u n) ↔ MapClusterPt x l u :=
  (Homeomorph.smulOfNeZero c hc).isInducing.mapClusterPt_comp_iff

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

/-- The cluster points of a map eventually taking values in a compact set `K` of an R₁ space
form a compact set: it is closed and contained in the closure of `K`. -/
theorem IsCompact.isCompact_setOf_mapClusterPt {ι X : Type*} [TopologicalSpace X] [R1Space X]
    {u : ι → X} {l : Filter ι} {K : Set X} (hK : IsCompact K) (hu : ∀ᶠ i in l, u i ∈ K) :
    IsCompact {x | MapClusterPt x l u} :=
  hK.closure.of_isClosed_subset isClosed_setOfPred_clusterPt fun _ hx ↦
    ClusterPt.mem_closure_of_mem hx _ (mem_map.2 hu)

/-- Suppose each map in a family depends continuously on a parameter. For a countably
generated filter and a second countable target, the parameters for which every point
of a given set is a cluster point form a Gδ set. -/
theorem TauCeti.isGδ_setOf_forall_mapClusterPt {A X ι : Type*} [TopologicalSpace A]
    [TopologicalSpace X] [SecondCountableTopology X] {l : Filter ι}
    [l.IsCountablyGenerated] {F : ι → A → X} (hF : ∀ t, Continuous (F t)) (K : Set X) :
    IsGδ {a | ∀ y ∈ K, MapClusterPt y l (fun t ↦ F t a)} := by
  obtain ⟨b, hb, -, hb'⟩ := TopologicalSpace.exists_countable_basis X
  have : Countable b := countable_coe_iff.mpr hb
  obtain ⟨s, hs⟩ := l.exists_antitone_basis
  let S (p : ℕ × b) := {a : A | (K ∩ p.2.val).Nonempty → ∃ t ∈ s p.1, F t a ∈ p.2.val}
  have hopen (p : ℕ × b) : IsOpen (S p) := by
    by_cases h : (K ∩ p.2.val).Nonempty
    · simp only [S, h, true_implies, ofPred_exists, ofPred_and]
      apply isOpen_iUnion
      intro t
      by_cases ht : t ∈ s p.1
      · simp only [ht, ofPred_true, univ_inter]
        exact (hb'.isOpen p.2.property).preimage (hF t)
      simp [ht]
    simp only [S, h, false_implies, ofPred_true, isOpen_univ]
  have he : {a | ∀ y ∈ K, MapClusterPt y l (fun t ↦ F t a)} = ⋂ p, S p := by
    ext a
    rw [mem_ofPred_eq, mem_iInter]
    constructor
    · rintro h ⟨n, W⟩ ⟨y, hy, hw⟩
      have hl := hb'.nhds_hasBasis.mapClusterPt_iff_frequently.mp (h y hy)
      exact hs.toHasBasis.frequently_iff.mp (hl _ ⟨W.property, hw⟩) n trivial
    intro h y hy
    rw [hb'.nhds_hasBasis.mapClusterPt_iff_frequently]
    rintro W ⟨hw, hyw⟩
    exact hs.toHasBasis.frequently_iff.mpr fun n _ ↦ h (n, ⟨W, hw⟩) ⟨y, hy, hyw⟩
  rw [he]
  exact IsGδ.iInter_of_isOpen hopen
