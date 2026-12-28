/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Set.Card
public import Mathlib.Topology.Order.Cadlag
import TauCeti.Data.Set.Card
import TauCeti.Topology.Order.Cadlag
import TauCeti.Topology.Order.LeftRight

/-!
# The counting function of a locally finite set

Let `A` be a subset of a linear order with a topology. Its counting function
`t ↦ (A ∩ Iic t).ncard` is studied here, mostly for `A` *locally finite*, which means that
`A ∩ Iic t` is finite for every `t`. The limits from the left only need the initial segments
`Iic t` to be closed, and the regularity results an order-closed topology.

* `TauCeti.isCadlag_ncard_inter_Iic`: the counting function of a locally finite set is càdlàg.
* `Set.Finite.tendsto_ncard_inter_Iic_nhdsLT`: its limit from the left at `t` is the number
  `(A ∩ Iio t).ncard` of points of `A` strictly before `t`, if there are finitely many. If `t` is
  not isolated on its left, `(A ∩ Iio t).ncard` is the value of `Function.leftLim`, for every set
  `A` (`Set.leftLim_ncard_inter_Iic`). So, by `Set.Finite.ncard_inter_Iic_of_mem`, the counting
  function of a locally finite set `A` jumps by one at the points of `A` that are not isolated on
  their left.
* `TauCeti.continuousAt_ncard_inter_Iic_iff`: if `t` is not isolated on its left, the counting
  function of a locally finite set is continuous at `t` exactly when `t ∉ A`.
* `Set.Infinite.tendsto_ncard_inter_Iic_nhdsLT`: if `A` has infinitely many points before `t`, but
  finitely many before each `s < t`, the counting function tends to infinity at `t` from the left.
  So, in the order topology, it is not càdlàg (`Set.Infinite.not_isCadlag_ncard_inter_Iic`).

As `Set.ncard` is `0` on infinite sets, the counting function takes the value `0` at the times `t`
for which `A ∩ Iic t` is infinite.
-/

public section

open Filter Function Set Topology

variable {X : Type*} [LinearOrder X] [TopologicalSpace X] {A : Set X} {t : X}

section ClosedIicTopology

variable [ClosedIicTopology X]

/-- The limit from the left at `t` of the counting function of `A` is the number of points of `A`
strictly before `t`, if there are finitely many. -/
theorem Set.Finite.tendsto_ncard_inter_Iic_nhdsLT (hA : (A ∩ Iio t).Finite) :
    Tendsto (fun u ↦ (A ∩ Iic u).ncard) (𝓝[<] t) (𝓝 (A ∩ Iio t).ncard) :=
  tendsto_nhds_of_eventually_eq <| hA.eventually_nhdsLT_inter_Iic_eq.mono fun _ hu ↦ by rw [hu]

/-- If `A` has infinitely many points before `t`, but finitely many before each `s < t`, then its
counting function tends to infinity at `t` from the left. -/
theorem Set.Infinite.tendsto_ncard_inter_Iic_nhdsLT (hA : (A ∩ Iio t).Infinite)
    (hfin : ∀ s < t, (A ∩ Iic s).Finite) :
    Tendsto (fun u ↦ (A ∩ Iic u).ncard) (𝓝[<] t) atTop := by
  refine tendsto_atTop.2 fun n ↦ ?_
  obtain ⟨F, hFA, hF, hFn⟩ := hA.exists_subset_ncard_eq n
  filter_upwards [(hF.inter_of_left (Iio t)).eventually_nhdsLT_inter_Iic_eq, self_mem_nhdsWithin]
    with u hu hut
  have hFu : F ⊆ A ∩ Iic u := fun s hs ↦
    ⟨(hFA hs).1, (hu.ge ⟨hs, (hFA hs).2⟩).2⟩
  exact hFn ▸ ncard_le_ncard hFu (hfin u hut)

variable (A t) in
/-- If `t` is not isolated on its left, the left limit at `t` of the counting function of `A` is
`(A ∩ Iio t).ncard`, the number of points of `A` strictly before `t`. If there are infinitely many,
both sides are `0`, by the conventions for `Set.ncard` and `Function.leftLim`. -/
theorem Set.leftLim_ncard_inter_Iic [h : (𝓝[<] t).NeBot] :
    leftLim (fun u ↦ (A ∩ Iic u).ncard) t = (A ∩ Iio t).ncard := by
  -- `leftLim` refers to the order topology, for which `t` is not isolated on its left either.
  have hbot : ¬IsBot t := fun ht ↦ h.ne (by simp [ht.isMin.Iio_eq])
  have hcov : ¬∃ s, s ⋖ t := fun ⟨_, hs⟩ ↦ h.ne hs.nhdsLT
  let : TopologicalSpace X := Preorder.topology X
  have : OrderTopology X := ⟨rfl⟩
  have : (𝓝[<] t).NeBot := neBot_iff.2 fun h ↦ (nhdsLT_eq_bot_iff.1 h).elim hbot hcov
  by_cases hA : (A ∩ Iio t).Finite
  · exact leftLim_eq_of_tendsto hA.tendsto_ncard_inter_Iic_nhdsLT
  rw [Infinite.ncard hA]
  by_cases hfin : ∀ s < t, (A ∩ Iic s).Finite
  · rw [leftLim_eq_of_not_tendsto _ fun ⟨_, hl⟩ ↦ not_tendsto_nhds_of_tendsto_atTop
      (Infinite.tendsto_ncard_inter_Iic_nhdsLT hA hfin) _ hl]
    exact (Infinite.mono (inter_subset_inter_right A Iio_subset_Iic_self) hA).ncard
  · push Not at hfin
    obtain ⟨s, hst, hs⟩ := hfin
    refine leftLim_eq_of_tendsto (tendsto_nhds_of_eventually_eq ?_)
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hst)] with u hu
    exact (hs.mono (inter_subset_inter_right A (Iic_subset_Iic.2 (le_of_lt hu)))).ncard

end ClosedIicTopology

section OrderClosedTopology

variable [OrderClosedTopology X]

namespace TauCeti

/-- The counting function `t ↦ (A ∩ Iic t).ncard` of a locally finite set `A` is càdlàg. -/
theorem isCadlag_ncard_inter_Iic (hA : ∀ t, (A ∩ Iic t).Finite) :
    IsCadlag fun t ↦ (A ∩ Iic t).ncard where
  isRightContinuous := isRightContinuous_of_forall_lt fun _ T htT ↦ tendsto_nhds_of_eventually_eq <|
    ((hA T).eventually_nhdsGT_inter_Iic_eq htT).mono fun _ hu ↦ by rw [hu]
  tendsto_nhdsLT t := ⟨_, ((hA t).subset
    (inter_subset_inter_right A Iio_subset_Iic_self)).tendsto_ncard_inter_Iic_nhdsLT⟩

/-- The counting function of a locally finite set `A` is continuous outside `A`. -/
theorem continuousAt_ncard_inter_Iic (hA : ∀ t, (A ∩ Iic t).Finite) (ht : t ∉ A) :
    ContinuousAt (fun u ↦ (A ∩ Iic u).ncard) t := by
  have h : A ∩ Iic t = A ∩ Iio t := by rw [← insert_Iio, inter_insert_of_notMem ht]
  refine continuousAt_iff_continuous_left'_right'.2
    ⟨?_, (isCadlag_ncard_inter_Iic hA).isRightContinuous t⟩
  simpa only [ContinuousWithinAt, h] using (h ▸ hA t).tendsto_ncard_inter_Iic_nhdsLT

/-- If `t` is not isolated on its left, the counting function of a locally finite set `A` is
continuous at `t` exactly when `t` does not belong to `A`. -/
theorem continuousAt_ncard_inter_Iic_iff [(𝓝[<] t).NeBot] (hA : ∀ t, (A ∩ Iic t).Finite) :
    ContinuousAt (fun u ↦ (A ∩ Iic u).ncard) t ↔ t ∉ A := by
  refine ⟨fun h ht ↦ ?_, continuousAt_ncard_inter_Iic hA⟩
  have hlt : (A ∩ Iio t).Finite := (hA t).subset (inter_subset_inter_right A Iio_subset_Iic_self)
  have := tendsto_nhds_unique (h.tendsto.mono_left nhdsWithin_le_nhds)
    hlt.tendsto_ncard_inter_Iic_nhdsLT
  grind [hlt.ncard_inter_Iic_of_mem ht]

end TauCeti

end OrderClosedTopology

section OrderTopology

variable [OrderTopology X]

/-- If `A` has infinitely many points before `t`, but finitely many before each `s < t`, then its
counting function is not càdlàg. -/
theorem Set.Infinite.not_isCadlag_ncard_inter_Iic (hA : (A ∩ Iio t).Infinite)
    (hfin : ∀ s < t, (A ∩ Iic s).Finite) : ¬IsCadlag fun u ↦ (A ∩ Iic u).ncard := by
  -- The point `t` is not isolated on its left, as `A` has infinitely many points before it.
  have : (𝓝[<] t).NeBot := neBot_iff.2 fun h ↦ by
    rcases nhdsLT_eq_bot_iff.1 h with ht | ⟨s, hst⟩
    · exact hA (by simp [ht.isMin.Iio_eq])
    · exact hA (hst.Iio_eq ▸ hfin s hst.lt)
  intro h
  obtain ⟨_, hl⟩ := h.tendsto_nhdsLT t
  exact not_tendsto_nhds_of_tendsto_atTop (hA.tendsto_ncard_inter_Iic_nhdsLT hfin) _ hl

end OrderTopology
