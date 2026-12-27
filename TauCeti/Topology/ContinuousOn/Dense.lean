/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Order.Basic
public import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Topology.Order.DenselyOrdered

/-!
# Extending local identities from locally dense sets

Two maps into a Hausdorff space that agree near a point `x` within a set `s` whose closure is a
neighbourhood of `x`, and that are continuous within `s` at every point near `x`, agree on a full
neighbourhood of `x`. This is a germ-level analogue of `Set.EqOn.of_subset_closure`. For
example, it extends identities across a coordinate hyperplane whose complement is dense.

In a densely ordered space, a function with values in a T1 space which is continuous on `[s, t]` and
takes equal values at the points of a dense set in `(s, t)` is constant on `[s, t]`
(`Dense.apply_eq_of_mem_Icc`).
-/

public section

open Set Topology

/-- Maps into a Hausdorff space that agree near `x` within a set `s` whose closure is a
neighbourhood of `x`, and that are continuous within `s` at every point near `x`, agree on a full
neighbourhood of `x`. -/
theorem Filter.EventuallyEq.eventuallyEq_nhds_of_closure_mem_nhds {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y] {s : Set X} {x : X} {f g : X → Y}
    (hfg : f =ᶠ[𝓝[s] x] g) (hs : closure s ∈ 𝓝 x)
    (hf : ∀ᶠ z in 𝓝 x, ContinuousWithinAt f s z) (hg : ∀ᶠ z in 𝓝 x, ContinuousWithinAt g s z) :
    f =ᶠ[𝓝 x] g := by
  filter_upwards [hs, hf, hg, (eventually_nhdsWithin_iff.mp hfg).eventually_nhds]
    with z hzs hfz hgz hz
  have := mem_closure_iff_nhdsWithin_neBot.mp hzs
  exact tendsto_nhds_unique_of_eventuallyEq hfz hgz (eventually_nhdsWithin_iff.mpr hz)

/-- Let `D` be a dense set in a densely ordered space. If `f` has values in a T1 space, is
continuous on `[s, t]` and takes equal values at any two points of `D` in `(s, t)`, then `f` is
constant on `[s, t]`. -/
theorem Dense.apply_eq_of_mem_Icc {X Y : Type*} [LinearOrder X] [DenselyOrdered X]
    [TopologicalSpace X] [OrderTopology X] [TopologicalSpace Y] [T1Space Y] {D : Set X}
    (hD : Dense D) {f : X → Y} {s t : X} (hf : ContinuousOn f (Icc s t))
    (h : ∀ q ∈ D, ∀ r ∈ D, s < q → q ≤ r → r < t → f q = f r) {u : X} (hu : u ∈ Icc s t) :
    f u = f s := by
  rcases (hu.1.trans hu.2).eq_or_lt with rfl | hst
  · rw [Icc_self, mem_singleton_iff] at hu
    rw [hu]
  obtain ⟨p, hpD, hp⟩ := hD.exists_mem_open isOpen_Ioo (nonempty_Ioo.2 hst)
  have hp' : ∀ v ∈ Ioo s t ∩ D, f v = f p := fun v hv ↦ (le_total v p).elim
    (fun hvp ↦ h v hv.2 p hpD hv.1.1 hvp hp.2)
    fun hpv ↦ (h p hpD v hv.2 hp.1 hpv hv.1.2).symm
  have hcl : ∀ v ∈ Icc s t, f v = f p := fun v hv ↦ by
    refine ((hf v hv).mono (inter_subset_left.trans Ioo_subset_Icc_self)).eq_const_of_mem_closure
      ?_ hp'
    rw [← closure_Ioo hst.ne] at hv
    exact closure_minimal (hD.open_subset_closure_inter isOpen_Ioo) isClosed_closure hv
  exact (hcl u hu).trans (hcl s ⟨le_rfl, hst.le⟩).symm
