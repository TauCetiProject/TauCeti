/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.LocallyConvex.WithSeminorms
public import Mathlib.Topology.VectorBundle.Basic

/-!
# The fibres of a vector bundle are normable

A fibre of a topological vector bundle with normed model fibre is linearly homeomorphic to the
model, so its topology is that of a norm (`VectorBundle.isNormableSpace`), although it carries no
preferred one. This is the hypothesis under which the two arguments of continuous bilinear maps
between fibres can be exchanged (`ContinuousLinearMap.flip`).
-/

public section

open Bundle

/-- Each fibre of a vector bundle with normed model fibre is a normable space. -/
theorem VectorBundle.isNormableSpace (𝕜 : Type*) [NontriviallyNormedField 𝕜] {B : Type*}
    [TopologicalSpace B] (F : Type*) [NormedAddCommGroup F] [NormedSpace 𝕜 F] (V : B → Type*)
    [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)] [∀ x, Module 𝕜 (V x)]
    [∀ x, TopologicalSpace (V x)] [FiberBundle F V] [VectorBundle 𝕜 F V] (x : B) :
    IsNormableSpace 𝕜 (V x) :=
  (VectorBundle.continuousLinearEquivAt 𝕜 F V x).isNormableSpace
