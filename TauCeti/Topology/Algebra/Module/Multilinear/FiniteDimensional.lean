/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.LinearAlgebra.Multilinear.FiniteDimensional
public import Mathlib.Topology.Algebra.Module.Multilinear.Basic

/-!
# Continuous multilinear maps between finite-dimensional spaces

Over a field, the continuous multilinear maps from finitely many finite-dimensional topological
vector spaces to a finite-dimensional one form a finite-dimensional space: forgetting continuity
embeds them linearly in the multilinear maps, which are finite-dimensional
(`Module.Finite.multilinearMap`). This makes the bundle of continuous multilinear maps between
finite-rank vector bundles a finite-rank bundle, so that its sections have coordinates in a finite
basis of the model fibre.

## Main results

* `ContinuousMultilinearMap.instFiniteDimensional`: the continuous multilinear maps between
  finite-dimensional spaces form a finite-dimensional space.
-/

public section

namespace ContinuousMultilinearMap

variable {𝕜 ι : Type*} [Field 𝕜] [Finite ι] {M : ι → Type*} {N : Type*}
  [∀ i, AddCommGroup (M i)] [∀ i, Module 𝕜 (M i)] [∀ i, TopologicalSpace (M i)]
  [∀ i, FiniteDimensional 𝕜 (M i)] [AddCommGroup N] [Module 𝕜 N] [TopologicalSpace N]
  [IsTopologicalAddGroup N] [TopologicalSpace 𝕜] [ContinuousConstSMul 𝕜 N] [FiniteDimensional 𝕜 N]

/-- The continuous multilinear maps from finitely many finite-dimensional spaces to a
finite-dimensional space form a finite-dimensional space. -/
instance instFiniteDimensional : FiniteDimensional 𝕜 (ContinuousMultilinearMap 𝕜 M N) :=
  Module.Finite.of_injective (toMultilinearMapLinear (R' := 𝕜)) toMultilinearMap_injective

end ContinuousMultilinearMap
