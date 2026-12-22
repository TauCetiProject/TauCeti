/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.UniformSpace.UniformEmbedding

/-!
# Totally bounded subtypes

A totally bounded subset `s` of a uniform space is totally bounded as a uniform space, that is,
`univ : Set s` is totally bounded (`TotallyBounded.totallyBounded_univ`).
-/

public section

open Set

variable {α : Type*} [UniformSpace α] {s : Set α}

/-- A totally bounded set is totally bounded as a uniform space. -/
theorem TotallyBounded.totallyBounded_univ (hs : TotallyBounded s) :
    TotallyBounded (univ : Set s) := by
  simpa using totallyBounded_preimage (isUniformInducing_val s) hs
