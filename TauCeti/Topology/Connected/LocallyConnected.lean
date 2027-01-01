/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Connected.LocallyConnected
public import Mathlib.Topology.Separation.Hausdorff
import TauCeti.Topology.Compactness.Compact
import TauCeti.Topology.Connected.BoundaryBumping
import TauCeti.Topology.Connected.FiniteComponents
import TauCeti.Topology.Sets.VietorisTopology

/-!
# Two criteria for local connectedness

An R₁ space whose connected components are open, for instance a preconnected Hausdorff space, is
locally connected if every point has arbitrarily small neighbourhoods with finite frontier.

If a preconnected, locally compact Hausdorff space is not locally connected, it has a closed
connected subset `k` with more than one point near which there are connected sets disjoint from `k`:
for any two open sets that meet `k`, some connected set disjoint from `k` meets both. So a
preconnected, locally compact Hausdorff space without such a subset is locally connected. For
compact connected metric spaces this follows from the existence of a continuum of convergence.

## Main results

* `TauCeti.locallyConnectedSpace_of_forall_finite_frontier`: finite frontiers give local
  connectedness, in an R₁ space whose connected components are open.
* `TauCeti.exists_nontrivial_forall_exists_isConnected_disjoint`: what the failure of local
  connectedness gives in a preconnected, locally compact Hausdorff space.

## References

* K. Kuratowski, *Topology*, Volume II, Academic Press and PWN, 1968. §51, IV, Theorem 1.
* S. B. Nadler, *Continuum Theory: An Introduction*, Dekker, 1992. 5.12 and 10.16.
-/

public section

open Filter Set Topology TopologicalSpace

namespace TauCeti

variable {X : Type*} [TopologicalSpace X]

/-- **Finite frontiers give local connectedness.** An R₁ space whose connected components
are open, for instance a preconnected Hausdorff space, is locally connected if every point has
arbitrarily small neighbourhoods with finite frontier. The condition on the components, stated as
discreteness of the space of components, holds in every locally connected space.

The subspace `{0} ∪ {1 / n | n ≥ 1}` of `ℝ`, where the frontiers can be taken empty, shows that the
condition on the components is needed. If one adds to it a point whose only neighbourhood is the
whole space, the frontiers have at most one point and the space is preconnected, but it is neither
R₁ nor locally connected. -/
theorem locallyConnectedSpace_of_forall_finite_frontier
    [DiscreteTopology (ConnectedComponents X)] [R1Space X]
    (h : ∀ x : X, ∀ w ∈ 𝓝 x, ∃ v ∈ 𝓝 x, v ⊆ w ∧ (frontier v).Finite) :
    LocallyConnectedSpace X := by
  refine locallyConnectedSpace_iff_connected_subsets.2 fun x w hw ↦ ?_
  -- a neighbourhood `a` with finite frontier inside `w` and the component of `x`
  obtain ⟨a, ha, haw, haf⟩ := h x _ (inter_mem hw
    ((ConnectedComponents.discreteTopology_iff.1 ‹_› x).mem_nhds mem_connectedComponent))
  -- separate `x` from the frontier of `a`, to find `v` whose closure lies in `a`
  obtain ⟨s, t, hs, ht, hxs, hat, hst⟩ := SeparatedNhds.of_isCompact_isCompact_isClosed
    isCompact_singleton haf.isCompact isClosed_frontier
    (disjoint_singleton_left.2 fun hx ↦ hx.2 (mem_interior_iff_mem_nhds.2 ha))
  obtain ⟨v, hv, hvs, hvf⟩ := h x _ (inter_mem ha (hs.mem_nhds (hxs rfl)))
  have hvt : Disjoint (closure v) t :=
    (hst.mono_left (hvs.trans inter_subset_right)).closure_left ht
  have hva : closure v ⊆ a := fun y hy ↦ interior_subset <| closure_sdiff_frontier a ▸
    ⟨closure_mono (hvs.trans inter_subset_left) hy, fun hya ↦ disjoint_left.1 hvt hy (hat hya)⟩
  have hvx : (ConnectedComponents.mk '' closure v).Finite :=
    (finite_singleton (x : ConnectedComponents X)).subset <| image_subset_iff.2 fun y hy ↦
      ConnectedComponents.coe_eq_coe'.2 (haw (hva hy)).2
  -- `closure v` has finitely many components, so that of `x` is a neighbourhood of `x`
  have hfin := finite_connectedComponents_iff_finite_image_connectedComponentIn.1
    (isClosed_closure.finite_connectedComponents_of_finite_frontier
      (hvf.subset frontier_closure_subset) hvx)
  rw [← univ_inter (closure v)] at hfin
  have hx := hfin.connectedComponentIn_inter_mem_nhdsWithin (mem_univ x)
    (mem_of_superset hv subset_closure)
  rw [nhdsWithin_univ, univ_inter] at hx
  exact ⟨_, hx, isPreconnected_connectedComponentIn,
    fun y hy ↦ (haw (hva (connectedComponentIn_subset _ _ hy))).1⟩

/-- A locally compact space that is not locally connected has a point `p` with a compact
neighbourhood `f` such that points of `f` outside the component of `p` in `f` accumulate at `p`. -/
private theorem exists_mem_closure_sdiff_connectedComponentIn [LocallyCompactSpace X]
    (h : ¬ LocallyConnectedSpace X) :
    ∃ p : X, ∃ f ∈ 𝓝 p, IsCompact f ∧ p ∈ closure (f \ connectedComponentIn f p) := by
  simp only [locallyConnectedSpace_iff_connected_subsets, not_forall, not_exists, not_and] at h
  obtain ⟨p, w, hw, hpw⟩ := h
  obtain ⟨f, hf, hfw, hfc⟩ := local_compact_nhds hw
  have hd : connectedComponentIn f p ∉ 𝓝 p := fun hd ↦
    hpw _ hd isPreconnected_connectedComponentIn ((connectedComponentIn_subset f p).trans hfw)
  exact ⟨p, f, hf, hfc, mem_closure_iff_frequently.2
    ((not_eventually.1 hd).and_eventually hf |>.mono fun x ⟨hxd, hxf⟩ ↦ ⟨hxf, hxd⟩)⟩

/-- **What failure of local connectedness gives.** If a preconnected, locally compact Hausdorff
space is not locally connected, it has a closed connected subset `k` with more than one point such
that, for all open `u` and `v` that meet `k`, some connected set disjoint from `k` meets both `u`
and `v`. In the closure of the graph of `sin (1 / x)`, `0 < x ≤ 1`, the segment `{0} × [-1, 1]` is
such a set. -/
theorem exists_nontrivial_forall_exists_isConnected_disjoint [LocallyCompactSpace X]
    [PreconnectedSpace X] [T2Space X] (h : ¬ LocallyConnectedSpace X) :
    ∃ k : Set X, IsClosed k ∧ IsConnected k ∧ k.Nontrivial ∧
      ∀ u v : Set X, IsOpen u → IsOpen v → (k ∩ u).Nonempty → (k ∩ v).Nonempty →
        ∃ c : Set X, IsConnected c ∧ Disjoint c k ∧ (c ∩ u).Nonempty ∧ (c ∩ v).Nonempty := by
  obtain ⟨p, f, hf, hfc, hp⟩ := exists_mem_closure_sdiff_connectedComponentIn h
  have hfu : f ≠ univ := by
    rintro rfl
    simp [connectedComponentIn_univ, PreconnectedSpace.connectedComponent_eq_univ] at hp
  -- the component of `x` in `f` as a compact set, empty for `x ∉ f`
  let c (x : X) : Compacts X := ⟨connectedComponentIn f x, hfc.connectedComponentIn x⟩
  -- its limit `k` along an ultrafilter that converges to `p`, of points of `f` outside the
  -- component of `p`
  obtain ⟨g, hgf, hgp⟩ := mem_closure_iff_ultrafilter.1 hp
  obtain ⟨k, hkf, hk⟩ :=
    (Compacts.isCompact_subsets_of_isCompact hfc).exists_tendsto_of_eventually_mem
      (U := g) (u := c) (Eventually.of_forall fun x ↦ connectedComponentIn_subset f x)
  have hpk : p ∈ k := Compacts.isClosed_setOfPred_mem.mem_of_tendsto
    ((tendsto_id.mono_left hgp).prodMk_nhds hk)
    (Eventually.mono hgf fun x ⟨hxf, _⟩ ↦ mem_connectedComponentIn hxf)
  have hkc : IsPreconnected (k : Set X) :=
    isClosed_setOfPred_isPreconnected.mem_of_tendsto hk
      (Eventually.of_forall fun x ↦ isPreconnected_connectedComponentIn)
  -- by boundary bumping each component, and so `k`, meets the closure of `fᶜ`, which misses `p`
  obtain ⟨z, hzk, hz⟩ : ((k : Set X) ∩ closure fᶜ).Nonempty := by
    refine (Compacts.isClosed_inter_nonempty_of_isClosed isClosed_closure).mem_of_tendsto hk
      (Eventually.mono hgf fun x ⟨hxf, _⟩ ↦ ?_)
    have hcl := hfc.isClosed.connectedComponentIn (x := x)
    simpa only [c, mem_ofPred_eq, Compacts.coe_mk, hcl.closure_eq] using
      hfu.closure_connectedComponentIn_inter_closure_compl_nonempty_of_isCompact hxf
        (c x).isCompact.closure
  have hpz : p ≠ z := by
    rintro rfl
    rw [closure_compl] at hz
    exact hz (mem_interior_iff_mem_nhds.2 hf)
  refine ⟨k, k.isCompact.isClosed, ⟨⟨p, hpk⟩, hkc⟩, ⟨p, hpk, z, hzk, hpz⟩,
    fun u v hu hv hku hkv ↦ ?_⟩
  obtain ⟨x, ⟨hxf, hxd⟩, hxu, hxv⟩ := (Eventually.and hgf
    ((hk.eventually_mem ((Compacts.isOpen_inter_nonempty_of_isOpen hu).mem_nhds hku)).and
      (hk.eventually_mem ((Compacts.isOpen_inter_nonempty_of_isOpen hv).mem_nhds hkv)))).exists
  refine ⟨connectedComponentIn f x, isConnected_connectedComponentIn_iff.2 hxf,
    disjoint_left.2 fun y hyx hyk ↦ hxd ?_, hxu, hxv⟩
  -- `k` lies in the component of `p`, so a common point would put `x` in that component
  rw [connectedComponentIn_eq (hkc.subset_connectedComponentIn hpk hkf hyk),
    ← connectedComponentIn_eq hyx]
  exact mem_connectedComponentIn hxf

end TauCeti
