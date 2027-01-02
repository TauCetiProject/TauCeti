/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.UniformSpace.Matrix
import TauCeti.Topology.UniformSpace.AbstractCompletion

/-!
# Entrywise maps of matrices over uniform spaces

Applying a map entrywise to the matrices `Matrix m n α` preserves uniform inducing maps and maps
with dense range, for the entrywise uniformity and topology. For instance the matrices over a
uniform space `α` are uniformly inducing (a uniform embedding when `α` is T0) and dense in the
matrices over its completion.

## Main results

* `UniformContinuousOn.matrix_elem`: entry evaluation of a uniformly continuous matrix-valued
  field is uniformly continuous.
* `IsUniformInducing.matrix_map`: `x ↦ x.map f` is uniform inducing when `f` is.
* `DenseRange.matrix_map`: `x ↦ x.map f` has dense range when `f` has.
-/

public section

variable {m n α β : Type*}

/-- Entry evaluation of a matrix-valued field is uniformly continuous when the field is, for
arbitrary matrix indices and uniform-space entries. -/
theorem UniformContinuousOn.matrix_elem {X R : Type*} [UniformSpace R] [UniformSpace X]
    {A : X → Matrix m n R} {s : Set X} (hA : UniformContinuousOn A s) (i : m) (j : n) :
    UniformContinuousOn (fun x ↦ A x i j) s := by
  have hcomp : UniformContinuous (fun M : Matrix m n R ↦ M i j) :=
    (Pi.uniformContinuous_proj _ j).comp (Pi.uniformContinuous_proj _ i)
  exact hcomp.comp_uniformContinuousOn hA

/-- Applying a uniform inducing map entrywise is uniform inducing on matrices. -/
theorem IsUniformInducing.matrix_map [UniformSpace α] [UniformSpace β] {f : α → β}
    (hf : IsUniformInducing f) : IsUniformInducing fun x : Matrix m n α ↦ x.map f :=
  IsUniformInducing.piMap fun _ ↦ IsUniformInducing.piMap fun _ ↦ hf

/-- Applying a map with dense range entrywise gives a map with dense range on matrices. -/
theorem DenseRange.matrix_map [TopologicalSpace β] {f : α → β} (hf : DenseRange f) :
    DenseRange fun x : Matrix m n α ↦ x.map f :=
  DenseRange.piMap fun _ ↦ DenseRange.piMap fun _ ↦ hf
