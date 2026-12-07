/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Ring.Basic
import Mathlib.Topology.Separation.Hausdorff

/-!
# Induced and infimum topological ring structures, continuous ring projections

Mathlib provides `Topology.IsInducing.isTopologicalAddGroup`, `isTopologicalAddGroup_induced`,
`isTopologicalAddGroup_sInf`, `isTopologicalAddGroup_iInf`, and `isTopologicalAddGroup_inf` for
additive group topologies, while `RingTopology` bundles `CompleteLattice` operations only for
unital associative rings. This file supplies the direct `IsTopologicalRing` counterparts for
not-necessarily-unital, not-necessarily-associative rings:

* `Topology.IsInducing.isTopologicalRing` and `TauCeti.isTopologicalRing_induced`: pulling back a
  ring topology along a ring homomorphism yields a ring topology.
* `TauCeti.isTopologicalRing_sInf`, `TauCeti.isTopologicalRing_iInf`, and
  `TauCeti.isTopologicalRing_inf`: infima of ring topologies are ring topologies.

It also records a pole criterion: a function `f` for which a factor `g` tending to `0` makes
`g * f` tend to a nonzero limit is not continuous at the point
(`TauCeti.not_continuousAt_of_tendsto_zero_of_tendsto_mul`, and the version along punctured
neighbourhoods `TauCeti.not_continuousAt_of_tendsto_mul_nhdsNE`).

It also states continuity of the bundled projections `RingHom.fst` and `RingHom.snd`
(`RingHom.continuous_fst`, `RingHom.continuous_snd`), for use where continuity of a bundled ring
homomorphism is an argument.
-/

public section

/-- A ring homomorphism that is a topological inducing map pulls back a topological ring structure
from its codomain to its domain. -/
theorem Topology.IsInducing.isTopologicalRing {R S F : Type*} [NonUnitalNonAssocRing R]
    [NonUnitalNonAssocRing S] [TopologicalSpace R] [TopologicalSpace S] [IsTopologicalRing S]
    [FunLike F R S] [NonUnitalRingHomClass F R S] (f : F) (hf : Topology.IsInducing f) :
    IsTopologicalRing R where
  toContinuousAdd := hf.continuousAdd f
  toContinuousMul := hf.continuousMul f
  toContinuousNeg := hf.continuousNeg (map_neg f)

namespace TauCeti

/-- Pulling back the topology of a topological ring along a ring homomorphism produces a
topological ring topology on the domain. -/
theorem isTopologicalRing_induced {R S F : Type*} [NonUnitalNonAssocRing R]
    [NonUnitalNonAssocRing S] [TopologicalSpace S] [IsTopologicalRing S] [FunLike F R S]
    [NonUnitalRingHomClass F R S] (f : F) :
    @IsTopologicalRing R (TopologicalSpace.induced f ‹_›) _ :=
  letI := TopologicalSpace.induced f ‹_›
  Topology.IsInducing.isTopologicalRing f ⟨rfl⟩

/-- The infimum of a set of ring topologies on `R` is a ring topology. -/
theorem isTopologicalRing_sInf {R : Type*} [NonUnitalNonAssocRing R]
    {ts : Set (TopologicalSpace R)} (h : ∀ t ∈ ts, @IsTopologicalRing R t _) :
    @IsTopologicalRing R (sInf ts) _ :=
  let _ := sInf ts
  { toContinuousAdd := continuousAdd_sInf fun t ht ↦ (h t ht).toContinuousAdd
    toContinuousMul := continuousMul_sInf fun t ht ↦ (h t ht).toContinuousMul
    toContinuousNeg := continuousNeg_sInf fun t ht ↦ (h t ht).toContinuousNeg }

/-- An indexed infimum of ring topologies on `R` is a ring topology. -/
theorem isTopologicalRing_iInf {ι : Sort*} {R : Type*} [NonUnitalNonAssocRing R]
    {ts : ι → TopologicalSpace R} (h : ∀ i, @IsTopologicalRing R (ts i) _) :
    @IsTopologicalRing R (⨅ i, ts i) _ :=
  isTopologicalRing_sInf (Set.forall_mem_range.mpr h)

/-- The infimum of two ring topologies on `R` is a ring topology. -/
theorem isTopologicalRing_inf {R : Type*} [NonUnitalNonAssocRing R]
    {t₁ t₂ : TopologicalSpace R} (h₁ : @IsTopologicalRing R t₁ _)
    (h₂ : @IsTopologicalRing R t₂ _) :
    @IsTopologicalRing R (t₁ ⊓ t₂) _ := by
  rw [inf_eq_iInf]
  refine isTopologicalRing_iInf fun b ↦ ?_
  cases b <;> assumption

open Filter Topology in
/-- Pole criterion: if `g` tends to `0` along a filter `l` finer than the neighbourhoods of `a`,
while `g * f` tends to a nonzero limit along `l`, then `f` is not continuous at `a`, whatever value
it takes there. -/
theorem not_continuousAt_of_tendsto_zero_of_tendsto_mul {X R : Type*} [TopologicalSpace X]
    [MulZeroClass R] [TopologicalSpace R] [ContinuousMul R] [T2Space R] {f g : X → R} {a : X}
    {l : Filter X} [l.NeBot] (hl : l ≤ 𝓝 a) (hg : Tendsto g l (𝓝 0)) {c : R} (hc : c ≠ 0)
    (h : Tendsto (fun x ↦ g x * f x) l (𝓝 c)) : ¬ ContinuousAt f a := by
  intro hf
  have h0 := hg.mul (hf.tendsto.mono_left hl)
  rw [zero_mul] at h0
  exact hc (tendsto_nhds_unique h h0)

open Filter Topology in
/-- The pole criterion along punctured neighbourhoods: if `g` is continuous at `a` with `g a = 0`
and `g * f` tends to a nonzero limit along `𝓝[≠] a`, then `f` is not continuous at `a`. -/
theorem not_continuousAt_of_tendsto_mul_nhdsNE {X R : Type*} [TopologicalSpace X]
    [MulZeroClass R] [TopologicalSpace R] [ContinuousMul R] [T2Space R] {f g : X → R} {a : X}
    [(𝓝[≠] a).NeBot] (hg : ContinuousAt g a) (hga : g a = 0) {c : R} (hc : c ≠ 0)
    (h : Tendsto (fun x ↦ g x * f x) (𝓝[≠] a) (𝓝 c)) : ¬ ContinuousAt f a :=
  not_continuousAt_of_tendsto_zero_of_tendsto_mul nhdsWithin_le_nhds
    (hga ▸ hg.tendsto.mono_left nhdsWithin_le_nhds) hc h

end TauCeti

/-- The first projection `A × B →+* A` is continuous, stated for the bundled ring homomorphism so
that it matches arguments asking for continuity of a bundled ring homomorphism, such as that of
`TauCeti.StableComponentGroup.map`. -/
theorem RingHom.continuous_fst {A B : Type*} [NonAssocSemiring A] [TopologicalSpace A]
    [NonAssocSemiring B] [TopologicalSpace B] : Continuous (RingHom.fst A B) :=
  _root_.continuous_fst

/-- The second projection `A × B →+* B` is continuous, stated for the bundled ring homomorphism
so that it matches arguments asking for continuity of a bundled ring homomorphism, such as that of
`TauCeti.StableComponentGroup.map`. -/
theorem RingHom.continuous_snd {A B : Type*} [NonAssocSemiring A] [TopologicalSpace A]
    [NonAssocSemiring B] [TopologicalSpace B] : Continuous (RingHom.snd A B) :=
  _root_.continuous_snd
