/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Group.PosPart
public import Mathlib.Topology.Algebra.Group.Basic

/-! # Pointwise convergence of additive maps on the positive cone -/

public section

open Filter Topology

/-- Pointwise convergence on the positive cone determines convergence on every vector. -/
theorem TauCeti.tendsto_apply_of_tendsto_apply_nonneg {ι E G F : Type*}
    {l : Filter ι} [AddCommGroup E] [Lattice E] [IsOrderedAddMonoid E]
    [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    [FunLike F E G] [AddMonoidHomClass F E G] (f : ι → F) (a : E → G)
    (ha : ∀ x, 0 ≤ x → Tendsto (fun i => f i x) l (𝓝 (a x))) (x : E) :
    Tendsto (fun i => f i x) l (𝓝 (a x⁺ - a x⁻)) := by
  simpa only [← map_sub, posPart_sub_negPart] using
    (ha x⁺ (posPart_nonneg x)).sub (ha x⁻ (negPart_nonneg x))
