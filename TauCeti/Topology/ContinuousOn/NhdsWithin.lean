/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.ContinuousOn

/-!
# Relative neighbourhoods, continuous maps and product filters

For joint limits in an index and a point, a property that holds throughout `s` eventually
along `l` also holds along `l ×ˢ 𝓝[s] x`
(`Filter.Eventually.eventually_prod_nhdsWithin_of_forall_mem`).

For a map `f : Y → X` continuous within `U` at `z`, a neighbourhood `t` of `f z` within `s` pulls
back to a neighbourhood of `z` within the part of `U` lying over `s ∩ A`, for any further set `A`
(`ContinuousWithinAt.inter_preimage_inter_mem_nhdsWithin`). For the inverse of a chart, possibly
extended through a model with corners, this lets a property of maps that is local on the domain
of a manifold be checked in the chart domains of relative neighbourhoods.

A map continuous on a neighbourhood of a point is continuous at every point near it
(`ContinuousOn.eventually_continuousAt`).

The traces `V ∩ K` of open sets `V` on a fixed set `K` are the subsets of `K` which are
neighbourhoods within `K` of each of their points (`TauCeti.exists_isOpen_eq_inter_iff`). Unions
and finite intersections of traces are traces (`TauCeti.exists_isOpen_iUnion_eq_inter`,
`TauCeti.exists_isOpen_inter_eq_inter`).
-/

public section

open Filter Set Topology

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- **Relative neighbourhoods pulled back to a set.** For `f` continuous within `U` at `z`, a
neighbourhood `t` of `f z` within `s` pulls back to a neighbourhood of `z` within the part of `U`
lying over `s ∩ A`. -/
theorem ContinuousWithinAt.inter_preimage_inter_mem_nhdsWithin {f : Y → X} {U : Set Y}
    {s t A : Set X} {z : Y} (hf : ContinuousWithinAt f U z) (ht : t ∈ 𝓝[s] f z) :
    U ∩ f ⁻¹' (t ∩ A) ∈ 𝓝[U ∩ f ⁻¹' (s ∩ A)] z := by
  have hcont : ContinuousWithinAt f (U ∩ f ⁻¹' (s ∩ A)) z := hf.mono inter_subset_left
  have hpre : f ⁻¹' t ∈ 𝓝[U ∩ f ⁻¹' (s ∩ A)] z :=
    hcont.tendsto_nhdsWithin (fun _ hw ↦ hw.2.1) ht
  filter_upwards [self_mem_nhdsWithin, hpre] with w hw hwt
  exact ⟨hw.1, hwt, hw.2.2⟩

/-- A map continuous on a neighbourhood `U` of `p` is continuous at every point near `p`. -/
theorem ContinuousOn.eventually_continuousAt {f : Y → X} {U : Set Y} {p : Y}
    (hf : ContinuousOn f U) (hU : U ∈ 𝓝 p) : ∀ᶠ q in 𝓝 p, ContinuousAt f q :=
  (eventually_eventually_nhds.2 hU).mono fun _ hq ↦ hf.continuousAt hq

/-- A property holding throughout `s` eventually along `l` also holds along the product of `l`
with any neighbourhood filter relative to `s`. -/
theorem Filter.Eventually.eventually_prod_nhdsWithin_of_forall_mem {ι : Type*} {l : Filter ι}
    {s : Set X} {p : ι → X → Prop} (h : ∀ᶠ i in l, ∀ y ∈ s, p i y) (x : X) :
    ∀ᶠ q in l ×ˢ 𝓝[s] x, p q.1 q.2 :=
  (h.prod_mk self_mem_nhdsWithin).mono fun _ hq ↦ hq.1 _ hq.2

/-! ### Traces of open sets -/

namespace TauCeti

variable {K D D' : Set X}

/-- A set is the trace on `K` of an open set when it is contained in `K` and is a neighbourhood,
within `K`, of each of its points. -/
theorem exists_isOpen_eq_inter_iff :
    (∃ V, IsOpen V ∧ D = V ∩ K) ↔ D ⊆ K ∧ ∀ p ∈ D, D ∈ 𝓝[K] p := by
  refine ⟨?_, fun ⟨hsub, h⟩ ↦ ?_⟩
  · rintro ⟨V, hV, rfl⟩
    exact ⟨inter_subset_right, fun p hp ↦
      inter_mem (mem_nhdsWithin_of_mem_nhds (hV.mem_nhds hp.1)) self_mem_nhdsWithin⟩
  choose! V hV hpV hVD using fun p hp ↦ mem_nhdsWithin.1 (h p hp)
  refine ⟨⋃ p ∈ D, V p, isOpen_biUnion hV, Subset.antisymm
    (fun p hp ↦ ⟨mem_biUnion hp (hpV p hp), hsub hp⟩) ?_⟩
  rintro q ⟨hq, hq'⟩
  obtain ⟨p, hp, hqp⟩ := mem_iUnion₂.1 hq
  exact hVD p hp ⟨hqp, hq'⟩

/-- A union of traces on `K` of open sets is the trace of an open set. -/
theorem exists_isOpen_iUnion_eq_inter {ι : Sort*} {D : ι → Set X}
    (hD : ∀ i, ∃ V, IsOpen V ∧ D i = V ∩ K) : ∃ V, IsOpen V ∧ ⋃ i, D i = V ∩ K := by
  choose V hV hDV using hD
  exact ⟨⋃ i, V i, isOpen_iUnion hV, by rw [iUnion_inter]; exact iUnion_congr hDV⟩

/-- The intersection of two traces on `K` of open sets is the trace of an open set. -/
theorem exists_isOpen_inter_eq_inter (hD : ∃ V, IsOpen V ∧ D = V ∩ K)
    (hD' : ∃ V, IsOpen V ∧ D' = V ∩ K) : ∃ V, IsOpen V ∧ D ∩ D' = V ∩ K := by
  obtain ⟨V, hV, rfl⟩ := hD
  obtain ⟨V', hV', rfl⟩ := hD'
  exact ⟨V ∩ V', hV.inter hV', (inter_inter_distrib_right V V' K).symm⟩

/-- The intersection of the trace on `K` of an open set with an open set is the trace of an open
set. -/
theorem exists_isOpen_inter_eq_inter_of_isOpen (hD : ∃ V, IsOpen V ∧ D = V ∩ K)
    (hD' : IsOpen D') : ∃ V, IsOpen V ∧ D ∩ D' = V ∩ K := by
  obtain ⟨V, hV, rfl⟩ := hD
  exact ⟨V ∩ D', hV.inter hD', inter_right_comm _ _ _⟩

end TauCeti
