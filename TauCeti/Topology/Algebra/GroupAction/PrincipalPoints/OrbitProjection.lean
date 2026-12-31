/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Finiteness
public import Mathlib.Topology.IsLocalHomeomorph
public import TauCeti.Topology.Algebra.GroupAction.CleanNeighbourhood
public import TauCeti.Topology.Algebra.GroupAction.GermKernel
public import TauCeti.Topology.Algebra.GroupAction.PrincipalPoints

import TauCeti.GroupTheory.GroupAction.Stabilizer.Basic
import TauCeti.Topology.Algebra.GroupAction.FreeLocus
import TauCeti.Topology.Algebra.GroupAction.Quotient

/-!
# The orbit projection at principal points

Let `G` act by homeomorphisms on a topological space `X`. If the orbit projection is a local
homeomorphism at `x`, each element fixing `x` acts as the identity near `x`. Indeed, by
continuity the element carries sufficiently nearby points into the domain of the same quotient
chart. Injectivity in that chart forces those points to be fixed.

For the converse, suppose `x` has a neighbourhood which every element outside its stabilizer
moves off itself. If the stabilizer is finitely generated and each of its elements acts as the
identity near `x`, intersect the neighbourhoods fixed by the generators. On a sufficiently
small open neighbourhood inside this intersection, points in the same orbit must be equal.
With a finite stabilizer, these conditions also characterize `principalPoints G X`, since a
subgroup of the stabilizer with the same order must be the whole stabilizer.

## Main results

* `TauCeti.MulAction.stabilizer_eq_germKernel_of_isLocalHomeomorphOn_quotientMk` gives the
  necessary condition for an action by homeomorphisms.
* `TauCeti.MulAction.isLocalHomeomorphOn_quotientMk_iff_stabilizer_eq_germKernel` gives the
  criterion with a finitely generated stabilizer and the neighbourhood hypothesis above.
* `TauCeti.MulAction.IsGClean.isLocalHomeomorphOn_quotientMk_iff_mem_principalPoints` gives the
  principal point criterion for a clean neighbourhood and a finite stabilizer.

## Reference

The local identification of orbits by the center stabilizer is motivated by
`exists_originalModuli_stabilizer_ball` in Shuxue Zhuyi's public Lean development.
[Public source](https://github.com/shuxuezhuyi/lean-low-dimensional-topology/blob/32410dd4a6d25ba4f63e21e4a71680a7dfb45d85/LowDimensionalTopology/Geometry/Teichmuller/OriginalModuliStabilizerBall.lean#L73-L117)
[Apache License 2.0](https://github.com/shuxuezhuyi/lean-low-dimensional-topology/blob/32410dd4a6d25ba4f63e21e4a71680a7dfb45d85/LICENSE)
-/

public section

open Filter MulAction Set Topology

namespace TauCeti.MulAction

variable {G X : Type*} [Group G] [MulAction G X] [TopologicalSpace X] {x : X} {U : Set X}

/-- A finitely generated subgroup fixes some neighbourhood of `x` pointwise if and only if
all its elements belong to the germ kernel at `x`. -/
theorem eventually_le_stabilizer_iff_le_germKernel {H : Subgroup G} (hH : H.FG) :
    (∀ᶠ y in 𝓝 x, H ≤ stabilizer G y) ↔ H ≤ germKernel G x := by
  refine ⟨fun h g hg ↦ mem_germKernel.2 (h.mono fun _ hy ↦ mem_stabilizer_iff.1 (hy hg)), ?_⟩
  intro h
  obtain ⟨S, rfl, hS⟩ := (Subgroup.fg_iff H).mp hH
  have hfix : ∀ᶠ y in 𝓝 x, ∀ g ∈ S, g ∈ stabilizer G y :=
    hS.eventually_all.2 fun g hg ↦ (mem_germKernel.1 (h (Subgroup.subset_closure hg))).mono
      fun _ hy ↦ mem_stabilizer_iff.2 hy
  exact hfix.mono fun _ hy ↦ (Subgroup.closure_le _).2 hy

/-- If the orbit projection is a local homeomorphism at `x`, then each element of the
stabilizer of `x` acts as the identity near `x`. -/
theorem stabilizer_eq_germKernel_of_isLocalHomeomorphOn_quotientMk [ContinuousConstSMul G X]
    (h : IsLocalHomeomorphOn (Quotient.mk (orbitRel G X)) {x}) :
    stabilizer G x = germKernel G x := by
  obtain ⟨e, hxe, he⟩ := h x (mem_singleton x)
  have hinj : InjOn (Quotient.mk (orbitRel G X)) e.source := by
    rw [he]
    exact e.injOn
  refine le_antisymm ?_ (germKernel_le_stabilizer x)
  intro g hg
  exact mem_germKernel_iff_mem_interior_fixedBy.2
    (TauCeti.mem_interior_fixedBy_of_injOn_quotientMk (e.open_source.mem_nhds hxe) hinj
      (mem_stabilizer_iff.1 hg))

/-- Suppose `x` has a finitely generated stabilizer and a neighbourhood `U` such that any
translate of `U` meeting `U` is by an element of the stabilizer. Then the orbit projection is a
local homeomorphism at `x` exactly when its stabilizer is the germ kernel. -/
theorem isLocalHomeomorphOn_quotientMk_iff_stabilizer_eq_germKernel [ContinuousConstSMul G X]
    (hfg : (stabilizer G x).FG) (hU : U ∈ 𝓝 x)
    (hslice : ∀ (g : G) (y : X), y ∈ U → g • y ∈ U → g ∈ stabilizer G x) :
    IsLocalHomeomorphOn (Quotient.mk (orbitRel G X)) {x} ↔ stabilizer G x = germKernel G x := by
  refine ⟨stabilizer_eq_germKernel_of_isLocalHomeomorphOn_quotientMk, fun h ↦ ?_⟩
  have hfix : ∀ᶠ y in 𝓝 x, stabilizer G x ≤ stabilizer G y :=
    (eventually_le_stabilizer_iff_le_germKernel hfg).2 h.le
  have hW : U ∩ {y | stabilizer G x ≤ stabilizer G y} ∈ 𝓝 x := inter_mem hU hfix
  obtain ⟨V, hV, hVo, hxV⟩ := mem_nhds_iff.1 hW
  have hinj : InjOn (Quotient.mk (orbitRel G X)) V := by
    intro y hy z hz hyz
    obtain ⟨g, rfl⟩ := orbitRel_apply.1 (Quotient.exact hyz)
    obtain ⟨hzU, hzfix⟩ := hV hz
    exact mem_stabilizer_iff.1 (hzfix (hslice g z hzU (hV hy).1))
  rw [← hVo.coe_quotientMkOn hinj]
  refine (IsLocalHomeomorphOn.OpenPartialHomeomorph.isLocalHomeomorphOn _).mono ?_
  simpa only [IsOpen.quotientMkOn_source, singleton_subset_iff] using hxV

/-- If any element carrying a point of the neighbourhood `U` back into `U` fixes `x`, the
stabilizer of each sufficiently nearby point is contained in that of `x`. -/
theorem eventually_stabilizer_le_of_mem_nhds (hU : U ∈ 𝓝 x)
    (hslice : ∀ (g : G) (y : X), y ∈ U → g • y ∈ U → g ∈ stabilizer G x) :
    ∀ᶠ y in 𝓝 x, stabilizer G y ≤ stabilizer G x := by
  filter_upwards [hU] with y hy
  exact fun g hg ↦ hslice g y hy (by rwa [mem_stabilizer_iff.1 hg])

/-- If nearby stabilizers lie in the finite stabilizer of `x`, local constancy of the orbit type
is equivalent to local constancy of the stabilizer itself. -/
theorem mem_principalPoints_iff_eventually_stabilizer_eq [Finite (stabilizer G x)]
    (hle : ∀ᶠ y in 𝓝 x, stabilizer G y ≤ stabilizer G x) :
    x ∈ principalPoints G X ↔ ∀ᶠ y in 𝓝 x, stabilizer G y = stabilizer G x := by
  refine ⟨fun h ↦ ?_, fun h ↦ mem_principalPoints.2 (h.mono fun y hy ↦ ⟨1, ?_⟩)⟩
  · filter_upwards [hle, mem_principalPoints.1 h] with y hy ⟨g, hg⟩
    exact Subgroup.eq_of_le_of_card_ge hy (by rw [← hg, TauCeti.card_stabilizer_smul])
  · simpa only [one_smul] using hy

/-- If nearby stabilizers lie in the finite stabilizer of `x`, then `x` is principal exactly
when each element of its stabilizer acts as the identity near `x`. -/
theorem mem_principalPoints_iff_stabilizer_eq_germKernel [Finite (stabilizer G x)]
    (hle : ∀ᶠ y in 𝓝 x, stabilizer G y ≤ stabilizer G x) :
    x ∈ principalPoints G X ↔ stabilizer G x = germKernel G x := by
  calc
    x ∈ principalPoints G X ↔ ∀ᶠ y in 𝓝 x, stabilizer G y = stabilizer G x :=
      mem_principalPoints_iff_eventually_stabilizer_eq hle
    _ ↔ ∀ᶠ y in 𝓝 x, stabilizer G x ≤ stabilizer G y := by
      simp only [le_antisymm_iff, eventually_and, hle, true_and]
    _ ↔ stabilizer G x ≤ germKernel G x := eventually_le_stabilizer_iff_le_germKernel inferInstance
    _ ↔ stabilizer G x = germKernel G x :=
      ⟨fun h ↦ le_antisymm h (germKernel_le_stabilizer x), Eq.le⟩

/-- If `x` has finite stabilizer and a neighbourhood meeting only translates by its stabilizer,
then the orbit projection is a local homeomorphism at `x` exactly when `x` is principal. -/
theorem isLocalHomeomorphOn_quotientMk_iff_mem_principalPoints [ContinuousConstSMul G X]
    [Finite (stabilizer G x)] (hU : U ∈ 𝓝 x)
    (hslice : ∀ (g : G) (y : X), y ∈ U → g • y ∈ U → g ∈ stabilizer G x) :
    IsLocalHomeomorphOn (Quotient.mk (orbitRel G X)) {x} ↔ x ∈ principalPoints G X :=
  (isLocalHomeomorphOn_quotientMk_iff_stabilizer_eq_germKernel inferInstance hU hslice).trans
    (mem_principalPoints_iff_stabilizer_eq_germKernel
      (eventually_stabilizer_le_of_mem_nhds hU hslice)).symm

/-- At a point with a finite stabilizer and a clean neighbourhood, the orbit projection is a
local homeomorphism exactly when the point is principal. -/
theorem IsGClean.isLocalHomeomorphOn_quotientMk_iff_mem_principalPoints [ContinuousConstSMul G X]
    [Finite (stabilizer G x)] (hU : IsGClean G x U) :
    IsLocalHomeomorphOn (Quotient.mk (orbitRel G X)) {x} ↔ x ∈ principalPoints G X :=
  TauCeti.MulAction.isLocalHomeomorphOn_quotientMk_iff_mem_principalPoints hU.mem_nhds
    fun _ _ hy hgy ↦ mem_stabilizer_iff.2 ((hU.smul_mem_iff hy).1 hgy)

/-- For an action by homeomorphisms, the image of the principal points is open in the orbit
space. -/
theorem isOpen_image_principalPoints [ContinuousConstSMul G X] :
    IsOpen (Quotient.mk (orbitRel G X) '' principalPoints G X) :=
  MulAction.isOpenQuotientMap_quotientMk.isOpenMap _ isOpen_principalPoints

end TauCeti.MulAction
