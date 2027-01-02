/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.GroupAction.Defs
public import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.Connected.Clopen

/-!
# Connected fibres which are locally orbits

Let a group `G` act on a topological space `X`, and let `f` be a map on `X` which is constant on the
orbits. If the fibre of `f` through `x` is connected, the orbit of `x` is closed, and near each of
its points the orbit fills the fibre, then the fibre is the orbit: the orbit is open and closed in
the fibre.

The fibre itself need not be connected. It suffices that its image under an open map `q : X → Q`
is, provided that the fibres of `q` lie in orbits of `G`. A typical `q` is the quotient map by a
subgroup of `G`; for a connected fibre, take `q = id`.

## Main results

* `TauCeti.MulAction.preimage_singleton_eq_orbit_of_isPreconnected_image`: a fibre of an invariant
  map which is locally an orbit, and has connected image under `q`, is an orbit.
-/

public section

open Filter MulAction Set Topology

namespace TauCeti.MulAction

/-- **A connected fibre which is locally an orbit is an orbit.** Let `G` act on a topological space
`X`, let `f` be a `G`-invariant map on `X`, and let `q : X → Q` be an open map whose fibres lie in
orbits of `G`. Suppose that the orbit of `x` is closed, that the image under `q` of the fibre of `f`
through `x` is preconnected, and that the points of this fibre near each point `y` of the orbit of
`x` lie in the orbit of `y`. Then the fibre of `f` through `x` is the orbit of `x`. -/
theorem preimage_singleton_eq_orbit_of_isPreconnected_image {G X Q Y : Type*} [Group G]
    [MulAction G X] [TopologicalSpace X] [TopologicalSpace Q] {f : X → Y}
    (hf : ∀ (g : G) (y : X), f (g • y) = f y) {q : X → Q} (hq : IsOpenMap q)
    (hqG : ∀ y y', q y = q y' → y ∈ orbit G y') {x : X} (hx : IsClosed (orbit G x))
    (hconn : IsPreconnected (q '' (f ⁻¹' {f x})))
    (hloc : ∀ y ∈ orbit G x, ∀ᶠ y' in 𝓝 y, f y' = f y → y' ∈ orbit G y) :
    f ⁻¹' {f x} = orbit G x := by
  have hforb {y y' : X} (hy : y ∈ orbit G y') : f y = f y' := by
    obtain ⟨g, rfl⟩ := hy
    exact hf g y'
  refine Subset.antisymm (fun z hz ↦ ?_) fun y hy ↦ hforb hy
  -- Being in the orbit of `x` depends only on the image under `q`.
  have hqO {y y' : X} (hy : q y = q y') (hy' : y' ∈ orbit G x) : y ∈ orbit G x :=
    orbit_eq_iff.2 hy' ▸ hqG y y' hy
  -- The points near which the fibre lies in the orbit of `x` form an open set `V`.
  let V : Set X := {y | ∀ᶠ y' in 𝓝 y, f y' = f x → y' ∈ orbit G x}
  have hV (y) (hy : y ∈ orbit G x) : y ∈ V := by
    filter_upwards [hloc y hy] with y' hy' hfy'
    exact orbit_eq_iff.2 hy ▸ hy' (hfy'.trans (hforb hy).symm)
  -- A point of the fibre with the same image as a point of `V` lies in the orbit of `x`.
  have hVO {y y' : X} (hy : f y = f x) (hy' : y' ∈ V) (hq' : q y' = q y) : y ∈ orbit G x :=
    hqO hq'.symm (hy'.self_of_nhds ((hforb (hqG _ _ hq')).trans hy))
  -- The images of `V` and of the complement of the orbit are open and cover the image of the fibre,
  -- and they do not meet there.
  rcases isPreconnected_iff_subset_of_disjoint.1 hconn (q '' V) (q '' (orbit G x)ᶜ)
      (hq _ isOpen_setOfPred_eventually_nhds) (hq _ hx.isOpen_compl)
      (by
        rintro _ ⟨y, -, rfl⟩
        exact (em (y ∈ orbit G x)).imp (fun hy ↦ ⟨y, hV y hy, rfl⟩) fun hy ↦ ⟨y, hy, rfl⟩)
      (eq_empty_iff_forall_notMem.2 fun _ ⟨⟨y, hy, hyq⟩, ⟨_, hy₁, h₁⟩, _, hy₂, h₂⟩ ↦
        hy₂ (hqO (h₂.trans hyq.symm) (hVO hy hy₁ (h₁.trans hyq.symm)))) with hs | hs
  · obtain ⟨y, hy, hyz⟩ := hs ⟨z, hz, rfl⟩
    exact hVO hz hy hyz
  · obtain ⟨y, hy, hyx⟩ := hs ⟨x, rfl, rfl⟩
    exact absurd (hqO hyx (mem_orbit_self x)) hy

end TauCeti.MulAction
