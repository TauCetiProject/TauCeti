/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.FiberBundle.Basic

/-!
# Hausdorffness of the total space of a fiber bundle

Mathlib records that each fiber of a fiber bundle inherits the separation axioms of the model
fiber (`FiberBundle.t2Space`). This file proves the corresponding statement for the total space:
if the base and the model fiber are Hausdorff, so is the total space.

Two points of the total space over distinct base points are separated by preimages under the
projection. Two points over the same base point lie in the source of one local trivialization,
which is a homeomorphism onto an open subset of the Hausdorff space `B × F`.

The main application is to tangent bundles: the tangent bundle of a Hausdorff manifold is
Hausdorff, which is what uniqueness of integral curves of vector fields on the tangent bundle,
such as the geodesic spray, requires.

Uniqueness of limits in the Hausdorff model fiber also separates sections at a point: two sections
whose bundled maps are continuous at a point `z` agree at `z` as soon as they agree at points
arbitrarily close to `z` (`ContinuousAt.section_eq_of_frequently_eq`), in particular when `z` is
not isolated and they agree on a punctured neighbourhood of `z`
(`Bundle.apply_eq_of_eventually_nhdsNE`).
-/

public section

open Bundle
open scoped Topology

namespace TauCeti.FiberBundle

variable {B F : Type*} {E : B → Type*} [TopologicalSpace B] [TopologicalSpace F]
  [TopologicalSpace (TotalSpace F E)] [∀ b, TopologicalSpace (E b)] [FiberBundle F E]

/-- The total space of a fiber bundle with Hausdorff base and Hausdorff model fiber is
Hausdorff. -/
instance t2Space_totalSpace [T2Space B] [T2Space F] : T2Space (TotalSpace F E) := by
  refine t2Space_iff_disjoint_nhds.2 fun x y hxy ↦ ?_
  by_cases h : x.proj = y.proj
  · -- Both points lie in the source of the trivialization at their common base point.
    let e := trivializationAt F E x.proj
    have hx : x ∈ e.source := FiberBundle.mem_trivializationAt_proj_source
    have hy : y ∈ e.source := e.mem_source.2 (h ▸ mem_baseSet_trivializationAt F E x.proj)
    exact (e.continuousAt hx).tendsto.disjoint
      (disjoint_nhds_nhds.2 fun hexy ↦ hxy (e.injOn hx hy hexy)) (e.continuousAt hy).tendsto
  · -- Points over distinct base points are separated through the projection.
    have hproj := FiberBundle.continuous_proj F E
    exact (hproj.tendsto x).disjoint (disjoint_nhds_nhds.2 h) (hproj.tendsto y)

end TauCeti.FiberBundle

/-- Two sections of a fiber bundle whose bundled maps are continuous at a point `z` agree at `z` as
soon as they agree at points arbitrarily close to `z`: read both in the trivialization at `z`, where
they are continuous functions whose limits at `z` agree. No separation of the base or of the total
space is needed. -/
theorem ContinuousAt.section_eq_of_frequently_eq {B F : Type*} [TopologicalSpace B]
    [TopologicalSpace F] [T2Space F] {V : B → Type*} [TopologicalSpace (TotalSpace F V)]
    [∀ x, TopologicalSpace (V x)] [FiberBundle F V] {s t : Π x, V x} {z : B}
    (hs : ContinuousAt (fun y ↦ TotalSpace.mk' F y (s y)) z)
    (ht : ContinuousAt (fun y ↦ TotalSpace.mk' F y (t y)) z)
    (h : ∃ᶠ y in 𝓝 z, s y = t y) : s z = t z := by
  have : ∀ w, Nonempty (V w) := fun w ↦ ⟨s w⟩
  have hz := mem_baseSet_trivializationAt F V z
  have key := tendsto_nhds_unique_of_frequently_eq
    ((FiberBundle.continuousAt_totalSpace F _).1 hs).2
    ((FiberBundle.continuousAt_totalSpace F _).1 ht).2
    (h.mono fun y hy ↦ by dsimp only; rw [hy])
  dsimp only at key
  rw [← (trivializationAt F V z).symm_apply_apply_mk hz (s z), key,
    (trivializationAt F V z).symm_apply_apply_mk hz]

/-- Two sections of a fiber bundle whose bundled maps are continuous at a non-isolated point `z`
and which agree on a punctured neighbourhood of `z` agree at `z`. -/
theorem Bundle.apply_eq_of_eventually_nhdsNE {B F : Type*} [TopologicalSpace B]
    [TopologicalSpace F] [T2Space F] {V : B → Type*} [TopologicalSpace (TotalSpace F V)]
    [∀ x, TopologicalSpace (V x)] [FiberBundle F V] {s t : Π x, V x} {z : B}
    [(𝓝[≠] z).NeBot] (hs : ContinuousAt (fun y ↦ TotalSpace.mk' F y (s y)) z)
    (ht : ContinuousAt (fun y ↦ TotalSpace.mk' F y (t y)) z)
    (h : ∀ᶠ y in 𝓝[≠] z, s y = t y) : s z = t z :=
  hs.section_eq_of_frequently_eq ht (h.frequently.filter_mono nhdsWithin_le_nhds)
