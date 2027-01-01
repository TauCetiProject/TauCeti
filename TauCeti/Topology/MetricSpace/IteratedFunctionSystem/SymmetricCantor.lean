/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Instances.CantorSet
public import TauCeti.Topology.MetricSpace.IteratedFunctionSystem.Similarity.Basic

import TauCeti.Topology.MetricSpace.IteratedFunctionSystem.Similarity.SMulAdd

/-!
# The similarity systems of the symmetric Cantor sets

For `0 < c < 1` the maps `x ↦ c x` and `x ↦ c x + (1 - c)` of `ℝ` form a similarity system
`TauCeti.symmetricCantorIFS c`, indexed by `Bool`. For `c ≤ 1/2` its attractor is the symmetric
Cantor set of ratio `c`. The case `c = 1/3` is the system `TauCeti.cantorIFS` of the maps
`x ↦ x / 3` and `x ↦ (2 + x) / 3`, whose attractor is Mathlib's middle-thirds `cantorSet`.

## Main definitions

* `TauCeti.symmetricCantorIFS`: the similarity system `x ↦ c x`, `x ↦ c x + (1 - c)` on `ℝ`.
* `TauCeti.cantorIFS`: the system of the maps `x ↦ x / 3` and `x ↦ (2 + x) / 3`.

## Main statements

* `TauCeti.isAttractor_symmetricCantorIFS_iff`: the attractors of `symmetricCantorIFS c` are the
  nonempty compact sets `K` with `K = c • K ∪ (c • K + (1 - c))`.
* `TauCeti.isAttractor_cantorIFS`: `cantorSet` is the attractor of `cantorIFS`.
-/

public section

open Set

namespace TauCeti

variable {c : ℝ} {K : Set ℝ}

/-! ### The system of ratio `c` -/

/-- The similarity system `x ↦ c x`, `x ↦ c x + (1 - c)` on `ℝ`, with both ratios equal to `c`.
For `c ≤ 1/2` its attractor is the symmetric Cantor set of ratio `c`. -/
noncomputable def symmetricCantorIFS (c : ℝ) (hc₀ : 0 < c) (hc₁ : c < 1) : IFS Bool ℝ :=
  smulAddIFS (fun _ ↦ c) (fun b ↦ cond b (1 - c) 0) (fun _ ↦ hc₀.ne')
    (fun _ ↦ by rwa [Real.norm_of_nonneg hc₀.le])

@[simp]
theorem symmetricCantorIFS_false (hc₀ : 0 < c) (hc₁ : c < 1) :
    symmetricCantorIFS c hc₀ hc₁ false = fun x ↦ c * x := by
  ext x
  simp [symmetricCantorIFS]

@[simp]
theorem symmetricCantorIFS_true (hc₀ : 0 < c) (hc₁ : c < 1) :
    symmetricCantorIFS c hc₀ hc₁ true = fun x ↦ c * x + (1 - c) := by
  ext x
  simp [symmetricCantorIFS]

@[simp]
theorem symmetricCantorIFS_ratio (hc₀ : 0 < c) (hc₁ : c < 1) (b : Bool) :
    (symmetricCantorIFS c hc₀ hc₁).ratio b = c.toNNReal := by
  rw [symmetricCantorIFS, smulAddIFS_ratio, Real.toNNReal_eq_nnNorm_of_nonneg hc₀.le]

/-- The maps `x ↦ c x` and `x ↦ c x + (1 - c)` form a similarity system. -/
theorem isSimilarity_symmetricCantorIFS (hc₀ : 0 < c) (hc₁ : c < 1) :
    (symmetricCantorIFS c hc₀ hc₁).IsSimilarity :=
  isSimilarity_smulAddIFS _ _ _ _

/-- The attractors of `symmetricCantorIFS c` are the nonempty compact sets equal to the union of
their images under `x ↦ c x` and `x ↦ c x + (1 - c)`. -/
theorem isAttractor_symmetricCantorIFS_iff (hc₀ : 0 < c) (hc₁ : c < 1) :
    (symmetricCantorIFS c hc₀ hc₁).IsAttractor K ↔ IsCompact K ∧ K.Nonempty ∧
      (fun x ↦ c * x) '' K ∪ (fun x ↦ c * x + (1 - c)) '' K = K := by
  rw [IFS.isAttractor_iff, union_comm, union_eq_iUnion]
  have (b : Bool) : symmetricCantorIFS c hc₀ hc₁ b '' K =
      cond b ((fun x ↦ c * x + (1 - c)) '' K) ((fun x ↦ c * x) '' K) := by
    cases b <;> simp only [symmetricCantorIFS_false, symmetricCantorIFS_true,
      Bool.cond_false, Bool.cond_true]
  simp only [this]

/-! ### The middle-thirds system -/

/-- The iterated function system of the maps `x ↦ x / 3` and `x ↦ (2 + x) / 3` of `ℝ`, with both
ratios equal to `1/3`. Its attractor is the middle-thirds Cantor set. -/
noncomputable def cantorIFS : IFS Bool ℝ :=
  symmetricCantorIFS (1 / 3) (by norm_num) (by norm_num)

/-- The middle-thirds system is the symmetric Cantor system of ratio `1/3`, in its normal form
`x ↦ 1 / 3 * x`, `x ↦ 1 / 3 * x + (1 - 1 / 3)`. -/
theorem cantorIFS_def :
    cantorIFS = symmetricCantorIFS (1 / 3) (by norm_num) (by norm_num) := (rfl)

@[simp]
theorem cantorIFS_false : cantorIFS false = fun x ↦ x / 3 := by
  ext x
  rw [cantorIFS_def, symmetricCantorIFS_false]
  ring

@[simp]
theorem cantorIFS_true : cantorIFS true = fun x ↦ (2 + x) / 3 := by
  ext x
  rw [cantorIFS_def, symmetricCantorIFS_true]
  ring

@[simp]
theorem cantorIFS_ratio (b : Bool) : cantorIFS.ratio b = 3⁻¹ := by
  rw [cantorIFS_def, symmetricCantorIFS_ratio, one_div, Real.toNNReal_inv, Real.toNNReal_ofNat]

/-- The maps `x ↦ x / 3` and `x ↦ (2 + x) / 3` form a similarity system. -/
theorem isSimilarity_cantorIFS : cantorIFS.IsSimilarity := by
  rw [cantorIFS_def]
  exact isSimilarity_symmetricCantorIFS _ _

/-- The attractor of `cantorIFS` is the middle-thirds Cantor set. -/
theorem isAttractor_cantorIFS : cantorIFS.IsAttractor cantorSet where
  isCompact := isCompact_cantorSet
  nonempty := ⟨0, zero_mem_cantorSet⟩
  iUnion_image_eq := by
    conv_rhs => rw [cantorSet_eq_union_halves]
    ext x
    simp

end TauCeti
