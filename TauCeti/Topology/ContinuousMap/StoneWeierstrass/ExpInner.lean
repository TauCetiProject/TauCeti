/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.Analysis.InnerProductSpace.Continuous
import TauCeti.Topology.ContinuousMap.StoneWeierstrass

/-!
# Density of the exponentials `exp ⟪z, ·⟫` on compact sets

On a compact subset `K` of a real inner product space `E`, the restrictions of the exponentials
`y ↦ exp ⟪z, y⟫`, `z ∈ E`, span a dense subspace of `C(K, ℝ)`. They form a monoid, since
`exp ⟪z, y⟫ * exp ⟪w, y⟫ = exp ⟪z + w, y⟫`, and `exp ⟪p - q, ·⟫` separates `p` from `q`, so the
Stone–Weierstrass theorem applies. No finite dimension is used.

## Main results

* `IsCompact.dense_span_exp_inner`: the exponentials `y ↦ exp ⟪z, y⟫` span a dense subspace of
  `C(K, ℝ)` for every compact `K ⊆ E`.
-/

public section

open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- On a compact subset `K` of a real inner product space, the exponentials `y ↦ exp ⟪z, y⟫`
span a dense subspace of `C(K, ℝ)`. -/
theorem IsCompact.dense_span_exp_inner {K : Set E} (hK : IsCompact K) :
    Dense (Submodule.span ℝ {f : C(K, ℝ) | ∃ z : E, ⇑f = fun y : K ↦ Real.exp ⟪z, (y : E)⟫} :
      Set C(K, ℝ)) := by
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  let M : Submonoid C(K, ℝ) :=
    { carrier := {f | ∃ z : E, ⇑f = fun y : K ↦ Real.exp ⟪z, (y : E)⟫}
      mul_mem' := by
        rintro _ _ ⟨z, hz⟩ ⟨w, hw⟩
        exact ⟨z + w, by ext y; simp [hz, hw, inner_add_left, Real.exp_add]⟩
      one_mem' := ⟨0, by ext; simp⟩ }
  refine M.dense_span_of_separatesPoints (fun φ hφ ↦ by rwa [star_trivial]) fun p q hpq ↦ ?_
  -- `exp ⟪p - q, ·⟫` separates `p` from `q`, since `⟪p - q, p⟫ - ⟪p - q, q⟫ = ‖p - q‖²`.
  refine ⟨⟨fun y : K ↦ Real.exp ⟪(p : E) - q, (y : E)⟫, by fun_prop⟩,
    ⟨(p : E) - q, rfl⟩, fun h ↦ sub_ne_zero.2 (Subtype.coe_injective.ne hpq) ?_⟩
  rw [← inner_self_eq_zero (𝕜 := ℝ), inner_sub_right, Real.exp_injective h, sub_self]
