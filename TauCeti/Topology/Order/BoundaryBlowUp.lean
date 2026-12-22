/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Semicontinuity.Basic

/-!
# Functions that blow up at the boundary of their domain

Let `g` be continuous on a set `U` whose closure is compact, and suppose that `g` tends to
infinity (`Filter.atTop`) along `U` at every point of `closure U \ U`. Then `g` behaves on `U` as
a continuous function does on a compact set: its sublevels in `U` at nonmaximal levels are
compact, and it attains its minimum on `U` when `U` is nonempty and the codomain is linearly
ordered. For closed `U` the blow-up hypothesis is void and these are the usual statements for a
compact set.

For a lower semicontinuous function on a possibly unbounded domain, a single sublevel is
compact as soon as its level is strictly below the lower limits at the boundary and at infinity.

## Main results

* `LowerSemicontinuousOn.isCompact_inter_preimage_Iic_of_lt_liminf`: compactness of a sublevel
  under strict lower limit bounds.
* `ContinuousOn.isCompact_inter_preimage_Iic_of_tendsto_atTop`: the sublevel `U ∩ g ⁻¹' Iic r` is
  compact for every level `r` that is not a maximal element.
* `ContinuousOn.exists_isMinOn_of_tendsto_atTop`: if `U` is nonempty, then `g` has a minimizer on
  `U`.
-/

public section

open Filter Set Topology

/-- A sublevel of a lower semicontinuous function is compact if its level is strictly below
the lower limit both at each missing boundary point and at infinity within the domain. -/
theorem LowerSemicontinuousOn.isCompact_inter_preimage_Iic_of_lt_liminf
    {X α : Type*} [TopologicalSpace X] [CompleteLinearOrder α] {g : X → α} {U : Set X}
    (hg : LowerSemicontinuousOn g U) {r : α}
    (hbd : ∀ y ∈ closure U \ U, r < liminf g (𝓝[U] y))
    (hinf : r < liminf g (cocompact X ⊓ 𝓟 U)) : IsCompact (U ∩ g ⁻¹' Iic r) := by
  obtain ⟨K, hK, hsub⟩ := mem_cocompact.1
    (eventually_inf_principal.1 (eventually_lt_of_lt_liminf hinf))
  refine hK.of_isClosed_subset (closure_subset_iff_isClosed.1 fun y hy ↦ ?_) ?_
  · have hle : liminf g (𝓝[U] y) ≤ r :=
      liminf_le_of_frequently_le (frequently_nhdsWithin_iff.2
        ((mem_closure_iff_frequently.1 hy).mono fun _ hz ↦ ⟨hz.2, hz.1⟩))
    have hyU : y ∈ U := by
      by_contra hn
      exact (hbd y ⟨closure_mono inter_subset_left hy, hn⟩).not_ge hle
    exact ⟨hyU, (hg.lowerSemicontinuousWithinAt hyU).le_liminf.trans hle⟩
  · rintro x ⟨hx, hxr⟩
    by_contra hxK
    exact (hsub hxK hx).not_ge hxr

variable {X α : Type*} [TopologicalSpace X] [TopologicalSpace α] {g : X → α} {U : Set X}

/-- If `g` is continuous on `U`, the closure of `U` is compact and `g` tends to infinity along `U`
at every point of `closure U \ U`, then the sublevel `U ∩ g ⁻¹' Iic r` is compact, for every
level `r` that is not a maximal element of the codomain. -/
theorem ContinuousOn.isCompact_inter_preimage_Iic_of_tendsto_atTop [Preorder α]
    [ClosedIicTopology α] (hg : ContinuousOn g U)
    (hU : IsCompact (closure U)) (hbar : ∀ y ∈ closure U \ U, Tendsto g (𝓝[U] y) atTop) {r : α}
    (hr : ¬IsMax r) : IsCompact (U ∩ g ⁻¹' Iic r) := by
  refine hU.of_isClosed_subset (closure_subset_iff_isClosed.1 fun y hy ↦ ?_)
    (inter_subset_left.trans subset_closure)
  have hne : (𝓝[U ∩ g ⁻¹' Iic r] y).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hy
  have hle : 𝓝[U ∩ g ⁻¹' Iic r] y ≤ 𝓝[U] y := nhdsWithin_mono y inter_subset_left
  have hev : ∀ᶠ x in 𝓝[U ∩ g ⁻¹' Iic r] y, g x ≤ r := eventually_mem_nhdsWithin.mono fun _ hx ↦ hx.2
  by_cases hyU : y ∈ U
  · exact ⟨hyU, le_of_tendsto ((hg y hyU).mono_left hle) hev⟩
  · obtain ⟨b, hb⟩ := not_isMax_iff.1 hr
    have hy' : y ∈ closure U \ U := ⟨closure_mono inter_subset_left hy, hyU⟩
    obtain ⟨x, hxb, hxr⟩ := ((((hbar y hy').mono_left hle).eventually_ge_atTop b).and hev).exists
    exact absurd (hxb.trans hxr) hb.not_ge

/-- A function `g` that is continuous on a nonempty set `U` with compact closure, and that tends
to infinity along `U` at every point of `closure U \ U`, attains its minimum on `U`. -/
theorem ContinuousOn.exists_isMinOn_of_tendsto_atTop [LinearOrder α] [ClosedIicTopology α]
    (hg : ContinuousOn g U)
    (hU : IsCompact (closure U)) (hne : U.Nonempty)
    (hbar : ∀ y ∈ closure U \ U, Tendsto g (𝓝[U] y) atTop) : ∃ z ∈ U, IsMinOn g U z := by
  by_cases h : ∃ x₀ ∈ U, ¬IsMax (g x₀)
  · obtain ⟨x₀, hx₀, hmax⟩ := h
    obtain ⟨z, hz, hmin⟩ := (hg.isCompact_inter_preimage_Iic_of_tendsto_atTop hU hbar
      hmax).exists_isMinOn ⟨x₀, hx₀, le_rfl⟩ (hg.mono inter_subset_left)
    refine ⟨z, hz.1, fun x hx ↦ ?_⟩
    rcases le_total (g x) (g x₀) with hxle | hxle
    · exact hmin ⟨hx, hxle⟩
    · exact (mem_preimage.1 hz.2).trans hxle
  · -- Every value of `g` on `U` is a greatest element, so every point of `U` is a minimizer.
    obtain ⟨z, hz⟩ := hne
    refine ⟨z, hz, fun x hx ↦ (le_total (g z) (g x)).elim id fun hxz ↦ ?_⟩
    have hmax : IsMax (g x) := not_not.1 fun hx' ↦ h ⟨x, hx, hx'⟩
    exact hmax hxz
