/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.VectorBundle.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Pointwise continuous families of linear maps into a vector bundle

Let `E` be a vector bundle and `φ y : W → E (f y)` a family of continuous linear maps from a fixed
finite-dimensional space `W` into its fibres, along a map `f`. If `y ↦ φ y v` is continuous into
the total space for every vector `v`, then `(y, v) ↦ φ y v` is jointly continuous. This is how a
frame of `E` along `f` is seen to be continuous from the continuity of its values.

## Main results

* `TauCeti.continuousOn_continuousLinearMapAt_comp_of_forall`: read in a linear trivialization,
  a pointwise continuous family of linear maps from a finite-dimensional space is a continuous
  family of linear maps into the model fibre, where the trivialization is defined.
* `TauCeti.continuous_totalSpaceMk_apply_of_forall`: pointwise continuous families of
  linear maps from a finite-dimensional space are jointly continuous.
-/

public section

open Bundle Topology

namespace TauCeti

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  {B X : Type*} [TopologicalSpace B] [TopologicalSpace X]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {E : X → Type*} [∀ x, AddCommGroup (E x)] [∀ x, Module 𝕜 (E x)] [∀ x, TopologicalSpace (E x)]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle 𝕜 F E]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace 𝕜 W] [FiniteDimensional 𝕜 W]

omit [VectorBundle 𝕜 F E] in
/-- **A pointwise continuous family in a trivialization.** Read in a linear trivialization `e`, a
family of linear maps `φ y : W → E (f y)` from a finite-dimensional space, continuous into the total
space at every vector, is a family of linear maps `e ∘ φ y : W → F` that is continuous wherever `e`
is defined. -/
theorem continuousOn_continuousLinearMapAt_comp_of_forall {f : B → X} {φ : ∀ y, W →L[𝕜] E (f y)}
    (hφ : ∀ v, Continuous fun y ↦ TotalSpace.mk' F (f y) (φ y v))
    (e : Trivialization F (π F E)) [e.IsLinear 𝕜] :
    ContinuousOn (fun y ↦ (e.continuousLinearMapAt 𝕜 (f y)).comp (φ y)) (f ⁻¹' e.baseSet) := by
  refine continuousOn_clm_apply.2 fun v ↦ ?_
  have h : ContinuousOn (fun y ↦ (e (TotalSpace.mk' F (f y) (φ y v))).2) (f ⁻¹' e.baseSet) :=
    continuous_snd.comp_continuousOn (e.continuousOn.comp (hφ v).continuousOn
      fun y hy ↦ e.mem_source.2 hy)
  refine h.congr fun y (hy : f y ∈ e.baseSet) ↦ ?_
  simp [e.coe_linearMapAt_of_mem hy]

/-- **Pointwise continuity is joint continuity** for families of linear maps `φ y : W → E (f y)`
from a finite-dimensional space into the fibres of a vector bundle: if `y ↦ φ y v` is continuous
into the total space for every `v`, so is `(y, v) ↦ φ y v`. -/
theorem continuous_totalSpaceMk_apply_of_forall {f : B → X} {φ : ∀ y, W →L[𝕜] E (f y)}
    (hφ : ∀ v, Continuous fun y ↦ TotalSpace.mk' F (f y) (φ y v)) :
    Continuous fun q : B × W ↦ TotalSpace.mk' F (f q.1) (φ q.1 q.2) := by
  have hf : Continuous f := (FiberBundle.continuous_proj F E).comp (hφ 0)
  refine continuous_iff_continuousAt.2 fun q₀ ↦ ?_
  let e := trivializationAt F E (f q₀.1)
  have hU : f ⁻¹' e.baseSet ∈ 𝓝 q₀.1 := hf.continuousAt.preimage_mem_nhds
    (e.open_baseSet.mem_nhds (FiberBundle.mem_baseSet_trivializationAt' _))
  -- Read in the trivialization `e`, the family is a continuous family of linear maps into the
  -- model fibre.
  have hc := continuousOn_continuousLinearMapAt_comp_of_forall hφ e
  rw [FiberBundle.continuousAt_totalSpace]
  refine ⟨(hf.comp continuous_fst).continuousAt, ?_⟩
  have h : ContinuousAt (fun q : B × W ↦ (e.continuousLinearMapAt 𝕜 (f q.1)).comp (φ q.1) q.2)
      q₀ :=
    ((hc.continuousAt hU).comp continuous_fst.continuousAt).clm_apply continuous_snd.continuousAt
  refine h.congr ?_
  filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds hU] with q hq
  have hq' : f q.1 ∈ e.baseSet := hq
  simp [e.coe_linearMapAt_of_mem hq', e]

end TauCeti
