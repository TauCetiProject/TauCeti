/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Compactification.OnePoint.Basic

/-!
# Basic topological lemmas for the one-point compactification

Mathlib characterizes open images under the canonical inclusion `X → OnePoint X`
(`OnePoint.isOpen_image_coe`). This file records the singleton specialization: a point of `X` is
isolated in `OnePoint X` if and only if it is isolated in `X` (`OnePoint.isOpen_singleton_coe`).
For a discrete space `X`, a map into `OnePoint X` is continuous exactly when its fibres over the
points of `X` are clopen (`OnePoint.continuous_iff_isClopen_preimage_coe`).

The one-point compactification of a weakly locally compact `R₁` space is an `R₁` space
(`OnePoint.instR1Space`). Mathlib records that it is normal, which does not imply this. The
one-point compactification of `X` is Hausdorff if and only if `X` is Hausdorff and locally compact
(`OnePoint.t2Space_iff`).
-/

public section

open Filter Set Topology

namespace OnePoint

/-- A singleton `{x}` of a point of `X` is open in `OnePoint X` if and only if `{x}` is open
in `X`. -/
@[simp]
theorem isOpen_singleton_coe {X : Type*} [TopologicalSpace X] {x : X} :
    IsOpen ({(x : OnePoint X)} : Set (OnePoint X)) ↔ IsOpen ({x} : Set X) := by
  rw [← image_singleton, isOpen_image_coe]

/-- A map into the one-point compactification of a discrete space is continuous if and only if
its fibre over every point of the space is clopen. -/
theorem continuous_iff_isClopen_preimage_coe {X W : Type*} [TopologicalSpace X]
    [DiscreteTopology X] [TopologicalSpace W] {f : W → OnePoint X} :
    Continuous f ↔ ∀ x : X, IsClopen (f ⁻¹' {(x : OnePoint X)}) := by
  refine ⟨fun hf x ↦ ⟨isClosed_singleton.preimage hf,
    (isOpen_singleton_coe.mpr (isOpen_discrete _)).preimage hf⟩, fun h ↦ ?_⟩
  rw [continuous_def]
  intro U hU
  by_cases hinf : ∞ ∈ U
  · rw [isOpen_iff_of_mem hinf] at hU
    have hfin : ((↑) ⁻¹' U : Set X)ᶜ.Finite := hU.2.finite_of_discrete
    have hpre : f ⁻¹' U = (⋃ x ∈ ((↑) ⁻¹' U : Set X)ᶜ, f ⁻¹' {(x : OnePoint X)})ᶜ := by
      ext w
      simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_iUnion, Set.mem_singleton_iff,
        exists_prop, not_exists, not_and]
      generalize f w = p
      induction p using OnePoint.rec with
      | infty => exact ⟨fun _ x _ h ↦ OnePoint.coe_ne_infty x h.symm, fun _ ↦ hinf⟩
      | coe y => exact ⟨fun hy x hx h ↦ hx (OnePoint.coe_injective h ▸ hy), fun h ↦
          not_not.mp fun hy ↦ h y hy rfl⟩
    rw [hpre]
    exact (hfin.isClosed_biUnion fun x _ ↦ (h x).isClosed).isOpen_compl
  · have hpre : f ⁻¹' U = ⋃ x ∈ ((↑) ⁻¹' U : Set X), f ⁻¹' {(x : OnePoint X)} := by
      ext w
      simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_singleton_iff, exists_prop]
      generalize f w = p
      induction p using OnePoint.rec with
      | infty => exact ⟨fun h ↦ absurd h hinf, fun ⟨x, _, h⟩ ↦ absurd h.symm (coe_ne_infty x)⟩
      | coe y => exact ⟨fun hy ↦ ⟨y, hy, rfl⟩, fun ⟨x, hx, h⟩ ↦ coe_injective h ▸ hx⟩
    rw [hpre]
    exact isOpen_biUnion fun x _ ↦ (h x).isOpen

/-- The one-point compactification of a weakly locally compact `R₁` space is an `R₁` space. Being
compact, it is then also regular. -/
instance instR1Space {X : Type*} [TopologicalSpace X] [WeaklyLocallyCompactSpace X] [R1Space X] :
    R1Space (OnePoint X) := by
  -- This is the first step of Mathlib's proof that `OnePoint X` is normal, not exported there.
  have hinf (x : X) : Disjoint (𝓝 (x : OnePoint X)) (𝓝 ∞) := by
    rw [nhds_infty_eq, disjoint_sup_right, nhds_coe_eq, coclosedCompact_eq_cocompact,
      disjoint_map coe_injective, ← principal_singleton, disjoint_principal_right, compl_infty]
    exact ⟨disjoint_nhds_cocompact x, range_mem_map⟩
  refine ⟨fun x y ↦ ?_⟩
  induction x using OnePoint.rec <;> induction y using OnePoint.rec
  · exact .inl specializes_rfl
  · exact .inr (hinf _).symm
  · exact .inr (hinf _)
  · rw [nhds_coe_eq, nhds_coe_eq, disjoint_map coe_injective, specializes_coe]
    exact specializes_or_disjoint_nhds _ _

/-- The one-point compactification of `X` is Hausdorff if and only if `X` is Hausdorff and locally
compact. -/
theorem t2Space_iff {X : Type*} [TopologicalSpace X] :
    T2Space (OnePoint X) ↔ T2Space X ∧ LocallyCompactSpace X :=
  ⟨fun _ ↦ ⟨isOpenEmbedding_coe.isEmbedding.t2Space, isOpenEmbedding_coe.locallyCompactSpace⟩,
    fun ⟨_, _⟩ ↦ inferInstance⟩

end OnePoint
