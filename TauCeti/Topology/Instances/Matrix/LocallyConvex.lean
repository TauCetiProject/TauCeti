/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Module.LocallyConvex
public import Mathlib.Topology.Instances.Matrix

/-!
# Matrices over a locally convex space are locally convex

Mathlib gives `Matrix m n α` the product topology of `m → n → α`, and products of locally convex
spaces are locally convex (`Pi.locallyConvexSpace`). Since `Matrix m n α` is a type synonym, this
instance is not found for matrices automatically; this file transfers it. For instance, the
matrices over `ℝ` or `ℂ` form a real locally convex space.
-/

public section

namespace TauCeti

/-- Matrices over a locally convex space form a locally convex space. -/
instance {m n 𝕜 α : Type*} [Semiring 𝕜] [PartialOrder 𝕜] [AddCommMonoid α] [Module 𝕜 α]
    [TopologicalSpace α] [LocallyConvexSpace 𝕜 α] : LocallyConvexSpace 𝕜 (Matrix m n α) :=
  inferInstanceAs (LocallyConvexSpace 𝕜 (m → n → α))

end TauCeti
