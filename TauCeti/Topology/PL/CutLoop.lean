/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.PathConnected
public import Mathlib.Topology.Instances.AddCircle.Defs
public import TauCeti.Topology.PL.Map

import Mathlib.Tactic.TypeStar
import Mathlib.Topology.Instances.AddCircle.Real
import TauCeti.Topology.Order.Interval.Basic
import TauCeti.Topology.Path.Map

/-!
# Cutting a periodic PL curve near a closed set

If the closed set omits a point of the curve, the inverse additive circle chart at
that point lifts the curve's trace in the set to a compact subset of an open real
interval. Choose a closed subinterval whose interior contains this lift.

For a curve bigon whose closed region omits a point of the curve, the cut gives an
injective PL path with the same trace as the curve in an open neighborhood of the
bigon. Its endpoints lie outside the neighborhood, and the affine parameter
identifies points on the path with their original curve parameters.

## Main result

* `TauCeti.exists_pl_cut_path_near_periodic_trace` gives the neighborhood and the
  path for a periodic curve of any positive real period.
-/

public section

open Set Function Topology
open scoped unitInterval

namespace TauCeti

private theorem interval_around_compact_circle_trace {p : ℝ} [Fact (0 < p)]
    {C : Set (AddCircle p)} (hC : IsCompact C) {z : AddCircle p} (hz : z ∉ C) :
    ∃ u v : ℝ, u < v ∧ InjOn (fun r : ℝ ↦ (r : AddCircle p)) (Icc u v) ∧
      C ⊆ (fun r : ℝ ↦ (r : AddCircle p)) '' Ioo u v := by
  obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective z
  let τ := AddCircle.openPartialHomeomorphCoe p a
  have htarget : C ⊆ τ.target := by
    simpa only [τ, AddCircle.openPartialHomeomorphCoe_target, subset_compl_singleton_iff] using hz
  have hK : IsCompact (τ.symm '' C) :=
    hC.image_of_continuousOn (τ.symm.continuousOn.mono htarget)
  have hKI : τ.symm '' C ⊆ Ioo a (a + p) :=
    (τ.mapsTo_symm.mono_left htarget).image_subset
  have hp : 0 < p := Fact.out
  have hmid : a + p / 2 ∈ Ioo a (a + p) :=
    ⟨lt_add_of_pos_right a (half_pos hp), add_lt_add_right (half_lt_self hp) a⟩
  -- The midpoint ensures the interval is nondegenerate even when the trace is empty.
  obtain ⟨u, v, hinside, hbound⟩ :=
    (hK.insert _).exists_Icc_between (insert_nonempty _ _) (insert_subset hmid hKI)
  have hmid' := hinside (mem_insert _ _)
  refine ⟨u, v, hmid'.1.trans hmid'.2, τ.injOn.mono hbound, ?_⟩
  have hCimage : τ '' (τ.symm '' C) = C :=
    τ.toPartialEquiv.image_symm_image_of_subset_target htarget
  change C ⊆ τ '' Ioo u v
  rw [← hCimage]
  exact image_mono ((subset_insert _ _).trans hinside)

private theorem neighborhood_of_closed_periodic_trace {p : ℝ} [Fact (0 < p)] {M : Type*}
    [TopologicalSpace M] [T2Space M] (f : AddCircle p → M) (hf : Continuous f)
    {K : Set M} (hK : IsClosed K) (houtside : ∃ z, f z ∉ K) :
    ∃ u v : ℝ, u < v ∧ InjOn (fun r : ℝ ↦ (r : AddCircle p)) (Icc u v) ∧
      ∃ U : Set M, IsOpen U ∧ K ⊆ U ∧ f (u : AddCircle p) ∉ U ∧
        f (v : AddCircle p) ∉ U ∧
        range f ∩ U ⊆ (f ∘ fun r : ℝ ↦ (r : AddCircle p)) '' Icc u v := by
  obtain ⟨z, hz⟩ := houtside
  obtain ⟨u, v, huv, hi, hinside⟩ :=
    interval_around_compact_circle_trace (hK.preimage hf).isCompact hz
  let A := (fun r : ℝ ↦ (r : AddCircle p)) '' Ioo u v
  have hAo : IsOpen A := QuotientAddGroup.isOpenMap_coe _ isOpen_Ioo
  let U := Set.kernImage f A
  have hUo : IsOpen U := isClosedMap_iff_kernImage.mp hf.isClosedMap hAo
  have hKU : K ⊆ U := Set.subset_kernImage_iff.mpr hinside
  have hu : (u : AddCircle p) ∉ A :=
    (hi.mem_image_iff Ioo_subset_Icc_self (left_mem_Icc.mpr huv.le)).not.mpr left_notMem_Ioo
  have hv : (v : AddCircle p) ∉ A :=
    (hi.mem_image_iff Ioo_subset_Icc_self (right_mem_Icc.mpr huv.le)).not.mpr right_notMem_Ioo
  refine ⟨u, v, huv, hi, U, hUo, hKU, fun h ↦ hu (h rfl), fun h ↦ hv (h rfl), ?_⟩
  have htrace : range f ∩ U ⊆ f '' A := by
    rintro _ ⟨⟨q, rfl⟩, hq⟩
    exact mem_image_of_mem f (hq rfl)
  rw [image_comp]
  exact htrace.trans (image_mono (image_mono Ioo_subset_Icc_self))

/-- If an injective periodic PL curve in a Hausdorff subspace has a point outside a
closed set `K`, there is an injective PL path along the curve whose image contains the
whole curve trace in an open neighborhood of `K`. The path's endpoints lie outside the
neighborhood, and its original real parameter runs affinely from `u` to `v`. -/
theorem exists_pl_cut_path_near_periodic_trace
    {p : ℝ} [Fact (0 < p)] {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    {Y : Set E} [T2Space Y] (f : AddCircle p → Y) (hf : Injective f) {raw : ℝ → E}
    (hraw : IsPLOn raw univ) (hread : ∀ r : ℝ, raw r = (f (r : AddCircle p) : E))
    {K : Set Y} (hK : IsClosed K) (houtside : ∃ z, f z ∉ K) :
    ∃ U : Set Y, IsOpen U ∧ K ⊆ U ∧ ∃ u v : ℝ, u < v ∧
      f (u : AddCircle p) ∉ U ∧ f (v : AddCircle p) ∉ U ∧
      ∃ α : Path (f (u : AddCircle p)) (f (v : AddCircle p)),
        Injective α ∧ IsPLOn (α.map continuous_subtypeVal).extend (Icc 0 1) ∧
        range α ⊆ range f ∧ range f ∩ U ⊆ range α ∧
        ∀ t : I, α t = f ((Path.segment u v t : ℝ) : AddCircle p) := by
  let c : ℝ → Y := fun r ↦ f (r : AddCircle p)
  have hc : Continuous c :=
    IsInducing.subtypeVal.continuous_iff.mpr ((continuousOn_univ.mp hraw.continuousOn).congr hread)
  have hfc : Continuous f :=
    (QuotientAddGroup.isQuotientMap_mk (AddSubgroup.zmultiples p)).continuous_iff.mpr hc
  obtain ⟨u, v, huv, hi, U, hUo, hKU, huU, hvU, htrace⟩ :=
    neighborhood_of_closed_periodic_trace f hfc hK houtside
  let α := (Path.segment u v).map hc
  have hseg : range (Path.segment u v) = Icc u v :=
    (Path.range_segment u v).trans (segment_eq_Icc huv.le)
  have hαrange : range α = c '' Icc u v := by
    change range ((Path.segment u v).map hc) = _
    rw [Path.map_coe, range_comp, hseg]
  have hα : Injective α :=
    (Set.InjOn.injective_iff (Icc u v) (hf.comp_injOn hi) hseg.subset).2
      (Path.segment_injective_of_ne huv.ne)
  have hPL : IsPLOn (α.map continuous_subtypeVal).extend (Icc 0 1) := by
    have hsegment : IsPLOn (Path.segment u v).extend (Icc 0 1) :=
      (isPLOn_continuousAffineMap (ContinuousAffineMap.lineMap u v) _).congr
        (Path.eqOn_extend_segment u v)
    refine (hraw.comp hsegment (fun _ _ ↦ mem_univ _)).congr ?_
    intro t _
    exact Path.extend_apply_of_apply raw (fun s : I ↦ (hread (Path.segment u v s)).symm) t
  refine ⟨U, hUo, hKU, u, v, huv, huU, hvU, α, hα, hPL, ?_, ?_, fun _ ↦ rfl⟩
  · exact range_comp_subset_range (fun t : I ↦ ((Path.segment u v t : ℝ) : AddCircle p)) f
  · exact htrace.trans_eq hαrange.symm

end TauCeti
