/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.UniformSpace.Matrix

/-!
# Entrywise maps of matrices over uniform spaces

Applying a map entrywise to the matrices `Matrix m n α` preserves uniform inducing maps and maps
with dense range, for the entrywise uniformity and topology. For instance the matrices over a
uniform space `α` are uniformly inducing (a uniform embedding when `α` is T0) and dense in the
matrices over its completion.

## Main results

* `IsUniformInducing.matrix_map`: `x ↦ x.map f` is uniform inducing when `f` is.
* `DenseRange.matrix_map`: `x ↦ x.map f` has dense range when `f` has.
-/

public section

open Filter

variable {m n α β : Type*}

/-- Applying a uniform inducing map entrywise is uniform inducing on matrices. -/
theorem IsUniformInducing.matrix_map [UniformSpace α] [UniformSpace β] {f : α → β}
    (hf : IsUniformInducing f) : IsUniformInducing fun x : Matrix m n α ↦ x.map f := by
  refine ⟨?_⟩
  simp_rw [Matrix.uniformity, comap_iInf, comap_comap, ← hf.comap_uniformity, comap_comap,
    Function.comp_def, Matrix.map_apply]

/-- Applying a map with dense range entrywise gives a map with dense range on matrices. -/
theorem DenseRange.matrix_map [TopologicalSpace β] {f : α → β} (hf : DenseRange f) :
    DenseRange fun x : Matrix m n α ↦ x.map f :=
  DenseRange.piMap fun _ ↦ DenseRange.piMap fun _ ↦ hf
