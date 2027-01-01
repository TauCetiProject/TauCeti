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
# The similarity system of the symmetric Cantor sets

For `0 < c < 1` the maps `x ↦ c x` and `x ↦ c x + (1 - c)` of `ℝ` form a similarity system
`TauCeti.cantorIFS c`, indexed by `Bool`. For `c ≤ 1/2` its attractor is the symmetric Cantor set of
ratio `c`. Mathlib's middle-thirds `cantorSet` is the case `c = 1/3`
(`TauCeti.isAttractor_cantorSet`).
-/

public section

open Set

namespace TauCeti

variable {c : ℝ} {K : Set ℝ}

/-- The similarity system `x ↦ c x`, `x ↦ c x + (1 - c)` on `ℝ`, with both ratios equal to `c`.
For `c ≤ 1/2` its attractor is the symmetric Cantor set of ratio `c`. -/
noncomputable def cantorIFS (c : ℝ) (hc₀ : 0 < c) (hc₁ : c < 1) : IFS Bool ℝ :=
  smulAddIFS (fun _ ↦ c) (fun b ↦ cond b (1 - c) 0) (fun _ ↦ hc₀.ne')
    (fun _ ↦ by rwa [Real.norm_of_nonneg hc₀.le])

/-- The letter `false` of `cantorIFS c` is the scaling by `c`. -/
@[simp]
theorem cantorIFS_apply_false (hc₀ : 0 < c) (hc₁ : c < 1) :
    cantorIFS c hc₀ hc₁ false = fun x ↦ c * x := by
  ext x
  simp [cantorIFS]

/-- The letter `true` of `cantorIFS c` is the scaling by `c` that fixes `1`. -/
@[simp]
theorem cantorIFS_apply_true (hc₀ : 0 < c) (hc₁ : c < 1) :
    cantorIFS c hc₀ hc₁ true = fun x ↦ c * x + (1 - c) := by
  ext x
  simp [cantorIFS]

/-- Both ratios of `cantorIFS c` are `c`. -/
@[simp]
theorem cantorIFS_ratio (hc₀ : 0 < c) (hc₁ : c < 1) (b : Bool) :
    (cantorIFS c hc₀ hc₁).ratio b = c.toNNReal := by
  rw [cantorIFS, smulAddIFS_ratio, Real.toNNReal_eq_nnNorm_of_nonneg hc₀.le]

/-- The maps of `cantorIFS c` are similarities. -/
theorem isSimilarity_cantorIFS (hc₀ : 0 < c) (hc₁ : c < 1) :
    (cantorIFS c hc₀ hc₁).IsSimilarity :=
  isSimilarity_smulAddIFS _ _ _ _

private theorem iUnion_cantorIFS_image (hc₀ : 0 < c) (hc₁ : c < 1) (A : Set ℝ) :
    ⋃ b, cantorIFS c hc₀ hc₁ b '' A =
      (fun x ↦ c * x) '' A ∪ (fun x ↦ c * x + (1 - c)) '' A := by
  rw [union_comm, union_eq_iUnion]
  exact iUnion_congr fun b ↦ by
    cases b <;> simp only [cantorIFS_apply_false, cantorIFS_apply_true, Bool.cond_false,
      Bool.cond_true]

/-- A nonempty compact set equal to the union of its images under `x ↦ c x` and
`x ↦ c x + (1 - c)` is an attractor of `cantorIFS c`. -/
theorem isAttractor_cantorIFS (hc₀ : 0 < c) (hc₁ : c < 1) (hK : IsCompact K)
    (hne : K.Nonempty) (heq : (fun x ↦ c * x) '' K ∪ (fun x ↦ c * x + (1 - c)) '' K = K) :
    (cantorIFS c hc₀ hc₁).IsAttractor K :=
  ⟨hK, hne, (iUnion_cantorIFS_image hc₀ hc₁ K).trans heq⟩

/-- Mathlib's `cantorSet_eq_union_halves`, with the maps written as `x ↦ c x` and
`x ↦ c x + (1 - c)` for `c = 1/3`. -/
theorem image_union_image_cantorSet :
    (fun x ↦ 1 / 3 * x) '' cantorSet ∪ (fun x ↦ 1 / 3 * x + (1 - 1 / 3)) '' cantorSet =
      cantorSet := by
  conv_rhs => rw [cantorSet_eq_union_halves]
  congr 1 <;> exact image_congr fun x _ ↦ by ring

/-- The middle-thirds Cantor set is the attractor of `cantorIFS (1 / 3)`. -/
theorem isAttractor_cantorSet :
    (cantorIFS (1 / 3) (by norm_num) (by norm_num)).IsAttractor cantorSet :=
  isAttractor_cantorIFS _ _ isCompact_cantorSet ⟨0, zero_mem_cantorSet⟩ image_union_image_cantorSet

end TauCeti
