/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Basic
public import TauCeti.Topology.MetricSpace.IteratedFunctionSystem.Similarity.Basic

/-!
# Similarity systems of maps `x ↦ a • x + b`

Let `E` be a normed group with an action of a normed ring for which `‖a • x‖ = ‖a‖ * ‖x‖`, for
example a normed space. The map `x ↦ a • x + b` of `E` multiplies distances by `‖a‖`. So the maps
`x ↦ a i • x + b i` with `0 < ‖a i‖ < 1` form a similarity system, with the ratios `‖a i‖`. For a
normed field acting on itself these are the maps `z ↦ a i * z + b i`.

## Main definitions and results

* `TauCeti.smulAddIFS`: the system of the maps `x ↦ a i • x + b i`.
* `TauCeti.isSimilarity_smulAddIFS`: it is a similarity system.
-/

public section

namespace TauCeti

variable {ι 𝕜 E : Type*} [NormedRing 𝕜] [NormedAddCommGroup E] [Module 𝕜 E]
  [NormSMulClass 𝕜 E] (a : ι → 𝕜) (b : ι → E) (ha₀ : ∀ i, a i ≠ 0) (ha₁ : ∀ i, ‖a i‖ < 1)

/-- The iterated function system of the maps `x ↦ a i • x + b i`, where `0 < ‖a i‖ < 1` and the
action satisfies `‖a • x‖ = ‖a‖ * ‖x‖`, as in a normed space. Its ratios are the norms `‖a i‖`. -/
def smulAddIFS : IFS ι E where
  toFun i x := a i • x + b i
  ratio i := ‖a i‖₊
  ratio_pos i := nnNorm_pos.2 (ha₀ i)
  ratio_lt_one i := by exact_mod_cast ha₁ i
  lipschitz i := .of_dist_le_mul fun x y ↦ by rw [dist_add_right, dist_smul₀, coe_nnNorm]

@[simp]
theorem smulAddIFS_apply (i : ι) (x : E) : smulAddIFS a b ha₀ ha₁ i x = a i • x + b i :=
  (rfl)

@[simp]
theorem smulAddIFS_ratio (i : ι) : (smulAddIFS a b ha₀ ha₁).ratio i = ‖a i‖₊ :=
  (rfl)

/-- The maps `x ↦ a i • x + b i` form a similarity system. -/
theorem isSimilarity_smulAddIFS : (smulAddIFS a b ha₀ ha₁).IsSimilarity :=
  ⟨fun i x y ↦ by simp [dist_smul₀]⟩

end TauCeti
