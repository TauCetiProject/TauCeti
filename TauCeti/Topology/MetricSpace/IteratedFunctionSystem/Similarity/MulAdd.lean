/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.MetricSpace.IteratedFunctionSystem.Similarity.Basic

/-!
# Similarity systems of maps `z ↦ a z + b`

In a normed field the map `z ↦ a z + b` multiplies distances by `‖a‖`. So the maps
`z ↦ a i * z + b i` with `0 < ‖a i‖ < 1` form a similarity system, with the ratios `‖a i‖`.

## Main definitions and results

* `TauCeti.mulAddIFS`: the system of the maps `z ↦ a i * z + b i`.
* `TauCeti.isSimilarity_mulAddIFS`: it is a similarity system.
-/

public section

namespace TauCeti

variable {ι 𝕜 : Type*} [NormedField 𝕜] (a b : ι → 𝕜) (ha₀ : ∀ i, a i ≠ 0) (ha₁ : ∀ i, ‖a i‖ < 1)

/-- The iterated function system of the maps `z ↦ a i * z + b i` of a normed field, where
`0 < ‖a i‖ < 1`. Its ratios are the norms `‖a i‖`. -/
def mulAddIFS : IFS ι 𝕜 where
  toFun i z := a i * z + b i
  ratio i := ‖a i‖₊
  ratio_pos i := nnNorm_pos.2 (ha₀ i)
  ratio_lt_one := ha₁
  lipschitz i := .of_dist_le_mul fun x y ↦ by simp [dist_eq_norm, ← mul_sub]

@[simp]
theorem mulAddIFS_apply (i : ι) (z : 𝕜) : mulAddIFS a b ha₀ ha₁ i z = a i * z + b i :=
  (rfl)

@[simp]
theorem mulAddIFS_ratio (i : ι) : (mulAddIFS a b ha₀ ha₁).ratio i = ‖a i‖₊ :=
  (rfl)

/-- The maps `z ↦ a i * z + b i` form a similarity system. -/
theorem isSimilarity_mulAddIFS : (mulAddIFS a b ha₀ ha₁).IsSimilarity :=
  ⟨fun i x y ↦ by simp [dist_eq_norm, ← mul_sub]⟩

end TauCeti
