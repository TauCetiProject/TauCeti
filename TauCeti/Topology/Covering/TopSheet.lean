/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Compactness.LocallyCompact
public import Mathlib.Topology.Connected.Basic
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Separation.Hausdorff

/-!
# The top sheet of a proper local homeomorphism with a separating height

Let `g : X → Y` be continuous, locally injective and open at the points of an open set `S`, and
proper from `S` to an open set `B` of a locally compact Hausdorff space: the part of `S` over a
compact subset of `B` is compact. Let `h : X → ℝ` be a continuous height separating the points of
each fibre of `g` in `S`. The *top sheet* is the set of the points of `S` which are highest in
their fibre. It is open, and closed in `S`: a point above a point of `S` persists nearby since
`g` is open, and a point of a nearby fibre lies close to the given point, where `g` is injective,
or stays below a level under it, by properness.

Hence a preconnected subset of `S` containing one point of the top sheet lies in it, and `g` is
injective there. For the projection of an embedded surface to a plane, with the coordinate
orthogonal to the plane as height, this shows that a connected piece of the surface containing a
highest point is a graph over the plane.

## Main results

* `TauCeti.injOn_of_isPreconnected_of_forall_le`: injectivity on a preconnected set containing a
  highest point.
-/

public section

open Filter Set
open scoped Topology

namespace TauCeti

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y]
  [LocallyCompactSpace Y] {S S₀ : Set X} {B : Set Y} {g : X → Y} {h : X → ℝ}

/-- **The top sheet is open.** For `g` locally injective at the points of the open set `S` and
proper from `S` to the open set `B`, with a continuous height `h` separating the points of the
fibres, the points of `S` which are highest in their fibre form an open set. -/
theorem isOpen_setOf_forall_le (hS : IsOpen S) (hB : IsOpen B) (hgB : MapsTo g S B)
    (hg : Continuous g) (hh : Continuous h) (hinj : ∀ x ∈ S, ∃ N ∈ 𝓝 x, InjOn g N)
    (hproper : ∀ C ⊆ B, IsCompact C → IsCompact (S ∩ g ⁻¹' C))
    (hgh : InjOn (fun x ↦ (g x, h x)) S) :
    IsOpen {x | x ∈ S ∧ ∀ y ∈ S, g y = g x → h y ≤ h x} := by
  refine isOpen_iff_mem_nhds.2 fun x ⟨hxS, hxA⟩ ↦ ?_
  obtain ⟨N, hN, hNinj⟩ := hinj x hxS
  obtain ⟨N₁, hN₁, hN₁o, hxN₁⟩ := mem_nhds_iff.1 (Filter.inter_mem hN (hS.mem_nhds hxS))
  have hΦ : IsCompact (S ∩ g ⁻¹' {g x} ∩ N₁ᶜ) :=
    (hproper {g x} (singleton_subset_iff.2 (hgB hxS)) isCompact_singleton).inter_right
      hN₁o.isClosed_compl
  obtain ⟨c, hcx, hc⟩ : ∃ c < h x, ∀ y ∈ S ∩ g ⁻¹' {g x} ∩ N₁ᶜ, h y < c := by
    rcases (S ∩ g ⁻¹' {g x} ∩ N₁ᶜ).eq_empty_or_nonempty with he | hne
    · exact ⟨h x - 1, by linarith, by simp [he]⟩
    · obtain ⟨z, hz, hzmax⟩ := hΦ.exists_isMaxOn hne hh.continuousOn
      have hzx : h z < h x := by
        refine lt_of_le_of_ne (hxA z hz.1.1 hz.1.2) fun heq ↦ hz.2 ?_
        have hzx : z = x := hgh hz.1.1 hxS (Prod.ext hz.1.2 heq)
        exact hzx ▸ hxN₁
      refine ⟨(h z + h x) / 2, by linarith, fun y hy ↦ ?_⟩
      have := hzmax hy
      rw [mem_ofPred_eq] at this
      linarith
  obtain ⟨C, hC, hCB, hCc⟩ := local_compact_nhds (hB.mem_nhds (hgB hxS))
  set K := S ∩ g ⁻¹' C ∩ (N₁ᶜ ∩ h ⁻¹' Ici c)
  have hKc : IsCompact K := (hproper C hCB hCc).inter_right
    (hN₁o.isClosed_compl.inter (isClosed_Ici.preimage hh))
  have hgK : g x ∉ g '' K := by
    rintro ⟨y, ⟨⟨hyS, -⟩, hyN, hyc⟩, hyx⟩
    exact not_le.2 (hc y ⟨⟨hyS, hyx⟩, hyN⟩) hyc
  have hW : N₁ ∩ h ⁻¹' Ioi c ∩ g ⁻¹' (C ∩ (g '' K)ᶜ) ∈ 𝓝 x :=
    Filter.inter_mem (Filter.inter_mem (hN₁o.mem_nhds hxN₁)
      ((isOpen_Ioi.preimage hh).mem_nhds hcx)) (hg.continuousAt.preimage_mem_nhds
        (Filter.inter_mem hC ((hKc.image hg).isClosed.isOpen_compl.mem_nhds hgK)))
  refine mem_of_superset hW ?_
  rintro x' ⟨⟨hx'N, hx'c⟩, hx'C, hx'K⟩
  refine ⟨(hN₁ hx'N).2, fun y hyS hy ↦ ?_⟩
  by_cases hyN : y ∈ N₁
  · exact (congrArg h (hNinj (hN₁ hyN).1 (hN₁ hx'N).1 hy)).le
  · by_contra hlt
    refine hx'K ⟨y, ⟨⟨hyS, ?_⟩, hyN, ?_⟩, hy⟩
    · rw [mem_preimage, hy]
      exact hx'C
    · exact (le_of_lt hx'c).trans (le_of_not_ge hlt)

omit [T2Space Y] [LocallyCompactSpace Y] in
/-- **The top sheet is closed in `S`.** For `g` open at the points of the open set `S`, with a
continuous height `h`, a point of `S` in the closure of the set of the points of `S` which are
highest in their fibre is highest in its fibre. -/
theorem forall_le_of_mem_closure_setOf_forall_le (hS : IsOpen S) (hg : Continuous g)
    (hh : Continuous h) (hopen : ∀ x ∈ S, ∀ V ∈ 𝓝 x, g '' V ∈ 𝓝 (g x)) {x : X}
    (hx : x ∈ closure {x | x ∈ S ∧ ∀ y ∈ S, g y = g x → h y ≤ h x}) {y : X} (hyS : y ∈ S)
    (hy : g y = g x) : h y ≤ h x := by
  by_contra hlt
  rw [not_le] at hlt
  set c := (h x + h y) / 2 with hc
  have hV : S ∩ h ⁻¹' Ioi c ∈ 𝓝 y :=
    Filter.inter_mem (hS.mem_nhds hyS) ((isOpen_Ioi.preimage hh).mem_nhds (by
      rw [mem_preimage, mem_Ioi, hc]
      linarith))
  have hW : g ⁻¹' (g '' (S ∩ h ⁻¹' Ioi c)) ∩ h ⁻¹' Iio c ∈ 𝓝 x :=
    Filter.inter_mem (hg.continuousAt.preimage_mem_nhds (hy ▸ hopen y hyS _ hV))
      ((isOpen_Iio.preimage hh).mem_nhds (by
        rw [mem_preimage, mem_Iio, hc]
        linarith))
  obtain ⟨x', ⟨⟨y', ⟨hy'S, hy'c⟩, hy'⟩, hx'c⟩, -, hx'A⟩ := mem_closure_iff_nhds.1 hx _ hW
  exact absurd (hx'A y' hy'S hy') (not_le.2 (lt_trans hx'c hy'c))

/-- **Injectivity on a preconnected set containing a highest point.** Let `g` be continuous,
locally injective and open at the points of the open set `S`, and proper from `S` to an open set
`B` of a locally compact Hausdorff space; let `h` be a continuous height such that `(g, h)` is
injective on `S`. If a preconnected subset `S₀` of `S` contains a point `x₀` which is highest in
its fibre in `S`, then `g` is injective on `S₀`. -/
theorem injOn_of_isPreconnected_of_forall_le (hS : IsOpen S) (hB : IsOpen B) (hgB : MapsTo g S B)
    (hg : Continuous g) (hh : Continuous h) (hinj : ∀ x ∈ S, ∃ N ∈ 𝓝 x, InjOn g N)
    (hopen : ∀ x ∈ S, ∀ V ∈ 𝓝 x, g '' V ∈ 𝓝 (g x))
    (hproper : ∀ C ⊆ B, IsCompact C → IsCompact (S ∩ g ⁻¹' C))
    (hgh : InjOn (fun x ↦ (g x, h x)) S) (hS₀ : IsPreconnected S₀) (hS₀S : S₀ ⊆ S) {x₀ : X}
    (hx₀ : x₀ ∈ S₀) (hmax : ∀ y ∈ S, g y = g x₀ → h y ≤ h x₀) : InjOn g S₀ := by
  have hsub : S₀ ⊆ {x | x ∈ S ∧ ∀ y ∈ S, g y = g x → h y ≤ h x} :=
    hS₀.subset_of_closure_inter_subset (isOpen_setOf_forall_le hS hB hgB hg hh hinj hproper hgh)
      ⟨x₀, hx₀, hS₀S hx₀, hmax⟩ fun x hx ↦ ⟨hS₀S hx.2, fun y hyS hy ↦
        forall_le_of_mem_closure_setOf_forall_le hS hg hh hopen hx.1 hyS hy⟩
  intro x hx y hy hxy
  exact hgh (hS₀S hx) (hS₀S hy) (Prod.ext hxy
    (le_antisymm ((hsub hy).2 x (hS₀S hx) hxy) ((hsub hx).2 y (hS₀S hy) hxy.symm)))

/-- A compact sheet above a connected base projects bijectively on any inner region whose
fibres lie in a single connected core. The graph height distinguishes all points of each fibre.
The compact set `K` controls the sheet up to the relative boundary of the open base. -/
theorem bijOn_of_isPreconnected_of_fibres_subset {B₀ : Set Y} {D K : Set X}
    (hS : IsOpen S) (hB : IsOpen B) (hBc : IsPreconnected B) (hB₀ : B₀ ⊆ B)
    (hg : Continuous g) (hh : Continuous h) (hK : IsCompact K) (hSK : S = K ∩ g ⁻¹' B)
    (hinj : ∀ x ∈ S, ∃ N ∈ 𝓝 x, InjOn g N)
    (hopen : ∀ x ∈ S, ∀ V ∈ 𝓝 x, g '' V ∈ 𝓝 (g x))
    (hgh : InjOn (fun x ↦ (g x, h x)) S) (hD : IsConnected D) (hDS : D ⊆ S)
    (hcore : S ∩ g ⁻¹' B₀ ⊆ D) : BijOn g (S ∩ g ⁻¹' B₀) B₀ := by
  have hgB : MapsTo g S B := fun x hx ↦ (hSK ▸ hx).2
  have hproper (C : Set Y) (hCB : C ⊆ B) (hc : IsCompact C) : IsCompact (S ∩ g ⁻¹' C) := by
    rw [hSK, inter_assoc, ← preimage_inter, inter_eq_right.2 hCB]
    exact hK.inter_right (hc.isClosed.preimage hg)
  have hgS : IsOpen (g '' S) := by
    refine isOpen_iff_mem_nhds.2 ?_
    rintro _ ⟨x, hx, rfl⟩
    exact hopen x hx S (hS.mem_nhds hx)
  have hsurj : B ⊆ g '' S := by
    apply hBc.subset_of_closure_inter_subset hgS
    · obtain ⟨x, hx⟩ := hD.nonempty
      exact ⟨g x, hgB (hDS hx), mem_image_of_mem g (hDS hx)⟩
    · have hcl : closure (g '' S) ⊆ g '' K := closure_minimal
        (image_mono (hSK ▸ inter_subset_left)) (hK.image hg).isClosed
      rintro y ⟨hy, hyB⟩
      obtain ⟨x, hx, rfl⟩ := hcl hy
      exact ⟨x, hSK ▸ ⟨hx, hyB⟩, rfl⟩
  refine ⟨fun _ h ↦ h.2, fun x hx y hy hxy ↦ ?_, fun k hk ↦ ?_⟩
  · have hc := hproper {g x} (singleton_subset_iff.2 (hgB hx.1)) isCompact_singleton
    obtain ⟨z, hz, hzmax⟩ := hc.exists_isMaxOn ⟨x, hx.1, rfl⟩ hh.continuousOn
    have heq : g z = g x := hz.2
    have hzD : z ∈ D := hcore ⟨hz.1, show g z ∈ B₀ from heq.symm ▸ (show g x ∈ B₀ from hx.2)⟩
    have hDinj := injOn_of_isPreconnected_of_forall_le hS hB hgB hg hh hinj hopen hproper hgh
      hD.isPreconnected hDS hzD (fun w hw hgw ↦ hzmax ⟨hw, hgw.trans heq⟩)
    exact hDinj (hcore hx) (hcore hy) hxy
  · obtain ⟨x, hx, rfl⟩ := hsurj (hB₀ hk)
    exact ⟨x, ⟨hx, hk⟩, rfl⟩

end TauCeti
