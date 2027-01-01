/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Basic
public import Mathlib.Topology.FiberBundle.Basic

/-!
# Continuity of fibrewise maps of total spaces

A fibrewise map `g` from the total space of `E₂` to that of `F₂` over a base `B` is often obtained
from a continuous fibrewise map `f` from the total space of `E₁` to that of `F₁` by reading it
through maps of total spaces, for instance through chosen charts or a change of fibre universe.
When those maps are continuous, lie over `B` and act fibrewise,
`TauCeti.continuous_totalSpace_conj` shows that `g` is continuous. The total spaces carry
arbitrary topologies: no fibre bundle structure is assumed.
`Homeomorph.continuous_totalSpaceMap_of_apply` transfers continuity to the fibrewise
formulas of a total-space homeomorphism and its inverse.

Conversely, for fibre bundles, a fibrewise map which is continuous on total spaces is continuous on
every fibre (`TauCeti.continuous_fiber_of_continuous_totalSpace`). So a family of linear maps
between fibres which is continuous on total spaces consists of continuous linear maps
(`TauCeti.fiberCLM`).
-/

public section

open Bundle

namespace TauCeti

variable {B M₁ M₂ N₁ N₂ : Type*} {E₁ E₂ : B → Type*} {F₁ F₂ : B → Type*}
  [TopologicalSpace (TotalSpace M₁ E₁)] [TopologicalSpace (TotalSpace M₂ E₂)]
  [TopologicalSpace (TotalSpace N₁ F₁)] [TopologicalSpace (TotalSpace N₂ F₂)]

/-- A fibrewise map `g` of total spaces is continuous when it is a continuous fibrewise map `f`
composed on either side with continuous maps `e` and `e'` of total spaces over the base that act
fibrewise, by `a` and by `b`. -/
theorem continuous_totalSpace_conj
    {e : TotalSpace M₂ E₂ → TotalSpace M₁ E₁} {e' : TotalSpace N₁ F₁ → TotalSpace N₂ F₂}
    (hec : Continuous e) (he'c : Continuous e')
    {a : ∀ p : TotalSpace M₂ E₂, E₁ p.proj} {b : ∀ q : TotalSpace N₁ F₁, F₂ q.proj}
    {f : ∀ q : TotalSpace M₁ E₁, F₁ q.proj} {g : ∀ p : TotalSpace M₂ E₂, F₂ p.proj}
    (he : ∀ p, e p = ⟨p.proj, a p⟩) (he' : ∀ q, e' q = ⟨q.proj, b q⟩)
    (hg : ∀ p, g p = b ⟨p.proj, f ⟨p.proj, a p⟩⟩)
    (hf : Continuous fun q : TotalSpace M₁ E₁ ↦ (⟨q.proj, f q⟩ : TotalSpace N₁ F₁)) :
    Continuous fun p : TotalSpace M₂ E₂ ↦ (⟨p.proj, g p⟩ : TotalSpace N₂ F₂) :=
  (he'c.comp (hf.comp hec)).congr fun p ↦ by
    rw [Function.comp_apply, Function.comp_apply, he, he', hg]

section Fiber

variable {B F F' : Type*} {E E' : B → Type*}
  [TopologicalSpace B] [TopologicalSpace F] [TopologicalSpace F']
  [TopologicalSpace (TotalSpace F E)] [∀ x, TopologicalSpace (E x)] [FiberBundle F E]
  [TopologicalSpace (TotalSpace F' E')] [∀ x, TopologicalSpace (E' x)] [FiberBundle F' E']

/-- A family of maps `φ x : E x → E' x` between the fibres of two fibre bundles over `B`, continuous
as a map of total spaces, is continuous on every fibre. -/
theorem continuous_fiber_of_continuous_totalSpace {φ : ∀ x, E x → E' x}
    (hφ : Continuous fun p : TotalSpace F E ↦ TotalSpace.mk' F' p.proj (φ p.proj p.snd)) (x : B) :
    Continuous (φ x) :=
  (FiberBundle.totalSpaceMk_isInducing F' E' x).continuous_iff.2
    (hφ.comp (FiberBundle.continuous_totalSpaceMk F E x))

variable {𝕜 : Type*} [Semiring 𝕜] [∀ x, AddCommMonoid (E x)] [∀ x, Module 𝕜 (E x)]
  [∀ x, AddCommMonoid (E' x)] [∀ x, Module 𝕜 (E' x)]

/-- The member `ϕ x`, as a continuous linear map, of a family of linear maps between the fibres of
two fibre bundles over `B` which is continuous as a map of total spaces. -/
def fiberCLM (ϕ : ∀ x, E x →ₗ[𝕜] E' x)
    (hϕ : Continuous fun p : TotalSpace F E ↦ TotalSpace.mk' F' p.proj (ϕ p.proj p.snd)) (x : B) :
    E x →L[𝕜] E' x where
  toLinearMap := ϕ x
  cont := continuous_fiber_of_continuous_totalSpace (φ := fun x ↦ ⇑(ϕ x)) hϕ x

/-- The continuous linear map `fiberCLM ϕ hϕ x` is `ϕ x`. -/
@[simp]
theorem fiberCLM_apply (ϕ : ∀ x, E x →ₗ[𝕜] E' x)
    (hϕ : Continuous fun p : TotalSpace F E ↦ TotalSpace.mk' F' p.proj (ϕ p.proj p.snd)) (x : B)
    (v : E x) : fiberCLM ϕ hϕ x v = ϕ x v :=
  (rfl)

/-- The linear map underlying `fiberCLM ϕ hϕ x` is `ϕ x`. -/
@[simp]
theorem toLinearMap_fiberCLM (ϕ : ∀ x, E x →ₗ[𝕜] E' x)
    (hϕ : Continuous fun p : TotalSpace F E ↦ TotalSpace.mk' F' p.proj (ϕ p.proj p.snd)) (x : B) :
    (fiberCLM ϕ hϕ x).toLinearMap = ϕ x :=
  (rfl)

end Fiber

end TauCeti

/-- If a total-space homeomorphism acts by the fibrewise equivalences `e`, their
forward and inverse formulas both give continuous maps of total spaces. -/
theorem Homeomorph.continuous_totalSpaceMap_of_apply {B F₁ F₂ : Type*} {E₁ E₂ : B → Type*}
    [TopologicalSpace (TotalSpace F₁ E₁)] [TopologicalSpace (TotalSpace F₂ E₂)]
    (h : TotalSpace F₁ E₁ ≃ₜ TotalSpace F₂ E₂) {e : ∀ x, E₁ x ≃ E₂ x}
    (he : ∀ x v, h ⟨x, v⟩ = ⟨x, e x v⟩) :
    Continuous (fun p : TotalSpace F₁ E₁ ↦ TotalSpace.mk' F₂ p.proj (e p.proj p.snd)) ∧
    Continuous (fun p : TotalSpace F₂ E₂ ↦ TotalSpace.mk' F₁ p.proj ((e p.proj).symm p.snd)) :=
  ⟨h.continuous.congr fun ⟨x, v⟩ ↦ he x v,
    h.symm.continuous.congr fun ⟨x, v⟩ ↦ h.injective (by
      rw [Homeomorph.apply_symm_apply, he, Equiv.apply_symm_apply])⟩
