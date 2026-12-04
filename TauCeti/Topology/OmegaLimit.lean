/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Dynamics.Flow
public import Mathlib.Dynamics.OmegaLimit
public import Mathlib.Topology.ClusterPt
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Order.IntermediateValue
public import TauCeti.Topology.Continuum
import TauCeti.Topology.Connected.TotallyDisconnected

/-!
# ω-limit sets of curves and flow orbits

For a map `u : τ → X` and a filter `f` on `τ`, we use `MapClusterPt` to describe the cluster
set `{x | MapClusterPt x f u}`. If the filter is nontrivial and has a preconnected basis, the map
is continuous on its basis sets, and the map eventually takes values in a compact subset of a
Hausdorff space, then the cluster set is connected. It is the intersection of the downward
directed family of closures of the images of basis sets that map into the compact set; the
proof applies `TauCeti.isConnected_iInter_of_directed`.

For a curve `u : ℝ → X`, the ω-limit set is the cluster set along `atTop`, equivalently the nested
intersection of the closed tails `closure (u '' Ici T)` for `T ≥ a`. The general criterion applies
if `u` is continuous on `Ici a` and maps that half-line into a compact set.

For a flow `φ` and an initial point `x`, we use Mathlib's `omegaLimit f φ {x}` directly. It
agrees with the cluster set of the orbit along `f`, so the same criterion gives connectedness
for an eventually compactly confined orbit and a nontrivial time filter with a preconnected
basis in a Hausdorff phase space.

This file is written for the Morse-theoretic
`TauCeti/Analysis/Calculus/Morse/Convergence.lean`, where the ω-limit set of a negative gradient
trajectory is shown to consist of critical points and, being preconnected inside a finite critical
locus, to be a single point.

## Main results

* `TauCeti.setOf_mapClusterPt_atTop_eq_iInter` — the ω-limit set of a curve is the intersection of
  the closures of its tails.
* `TauCeti.isConnected_setOf_mapClusterPt_of_hasBasis` — the cluster set is connected under the
  preconnected basis, basiswise continuity, and eventual compact containment hypotheses above.
* `TauCeti.isPreconnected_setOf_mapClusterPt_atTop` — the ω-limit set of such a curve, continuous
  on the half-line carrying that tail, is preconnected.
* `TauCeti.exists_tendsto_atTop_of_setOf_mapClusterPt_subset_of_isTotallyDisconnected` — such a
  curve whose ω-limit set lies in a totally disconnected set converges to a point of that set.
* `TauCeti.exists_tendsto_atTop_of_setOf_mapClusterPt_subset` — the case of a finite set.
* `Flow.mapClusterPt_atTop_flow` — the ω-limit set of an orbit of a flow of `ℝ` is invariant
  under the flow.
* `Flow.isConnected_omegaLimit_of_hasBasis` — the `omegaLimit` of an eventually compactly
  confined orbit in a Hausdorff phase space is connected for a nontrivial time filter with a
  preconnected basis.

## References

* M. Audin, M. Damian, *Morse Theory and Floer Homology*, Springer Universitext, 2014, Chapter 2.
* G. Teschl, *Ordinary Differential Equations and Dynamical Systems*,
  AMS Graduate Studies in Mathematics 140, 2012, Lemma 6.6.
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

/-- For a nontrivial filter with a preconnected basis, the cluster points of a map into a
Hausdorff space form a connected set if the map is continuous on each basis set and
eventually takes values in a compact set. -/
theorem isConnected_setOf_mapClusterPt_of_hasBasis {τ ι : Type*} [TopologicalSpace τ]
    [T2Space X] {f : Filter τ} [NeBot f] {p : ι → Prop} {s : ι → Set τ} {v : τ → X}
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
  exact heq.symm ▸ isConnected_iInter_of_directed hdir hnonempty hcompact hpreconnected

/-- The ω-limit set of a curve in a Hausdorff space is preconnected if the curve is continuous
on a half-line and maps it into a compact set. -/
theorem isPreconnected_setOf_mapClusterPt_atTop [T2Space X] (hK : IsCompact K)
    (hu : ContinuousOn u (Ici a)) (hmaps : MapsTo u (Ici a) K) :
    IsPreconnected {x | MapClusterPt x atTop u} := by
  have hev : ∀ᶠ t in atTop, u t ∈ K := (eventually_ge_atTop a).mono hmaps
  exact (isConnected_setOf_mapClusterPt_of_hasBasis (atTop_basis' a)
    (fun _ _ ↦ isPreconnected_Ici) (fun _ ht ↦ hu.mono (Ici_subset_Ici.mpr ht))
    hK hev).isPreconnected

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

open Filter Set Topology

/-- **The ω-limit set of an orbit of a flow is invariant.** If `z` is a cluster point at `+∞` of
the orbit `t ↦ φ t y` of a flow of `ℝ`, so is `φ s z` for every time `s`. This is Mathlib's
`Flow.isInvariant_omegaLimit` for the ω-limit set of the single point `y`. -/
theorem mapClusterPt_atTop_flow {α : Type*} [TopologicalSpace α] {φ : Flow ℝ α} {y z : α}
    (hz : MapClusterPt z atTop fun t ↦ φ t y) (s : ℝ) :
    MapClusterPt (φ s z) atTop fun t ↦ φ t y := by
  have hω := (mem_omegaLimit_singleton_iff_mapClusterPt (f := atTop) (ϕ := φ) y z).2 hz
  exact (mem_omegaLimit_singleton_iff_mapClusterPt (f := atTop) (ϕ := φ) y _).1
    (isInvariant_omegaLimit atTop φ {y} (fun t ↦ tendsto_atTop_add_const_left _ t tendsto_id) s hω)

/-- The `omegaLimit` of an orbit in a Hausdorff phase space is connected if the nontrivial time
filter has a preconnected basis and the orbit is eventually contained in a compact set.
For compactly confined forward orbits in Euclidean space, see Teschl,
*Ordinary Differential Equations and Dynamical Systems*, Lemma 6.6. -/
theorem isConnected_omegaLimit_of_hasBasis {τ X ι : Type*} [TopologicalSpace τ]
    [AddZero τ] [TopologicalSpace X] [T2Space X] (φ : Flow τ X) {f : Filter τ} [NeBot f]
    {p : ι → Prop} {s : ι → Set τ} {x : X} {K : Set X}
    (hb : f.HasBasis p s) (hp : ∀ i, p i → IsPreconnected (s i))
    (hK : IsCompact K) (h : ∀ᶠ t in f, φ t x ∈ K) :
    IsConnected (omegaLimit f φ {x}) := by
  have horbit : Continuous (fun t ↦ φ t x) := φ.continuous continuous_id continuous_const
  have heq : omegaLimit f φ {x} = {y | MapClusterPt y f fun t ↦ φ t x} := by
    ext y
    exact mem_omegaLimit_singleton_iff_mapClusterPt (f := f) (ϕ := φ) x y
  rw [heq]
  exact TauCeti.isConnected_setOf_mapClusterPt_of_hasBasis hb hp
    (fun _ _ ↦ horbit.continuousOn) hK h

end Flow
