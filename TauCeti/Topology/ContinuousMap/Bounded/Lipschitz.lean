/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import Mathlib.Topology.MetricSpace.Completion
import Mathlib.Topology.MetricSpace.UniformConvergence
import TauCeti.Topology.ContinuousMap.Ascoli

/-!
# Rescaling and finite uniform nets for bounded Lipschitz functions

This module records two basic properties of bounded Lipschitz functions:

* `LipschitzWith.exists_pos_smul_norm_le_one_lipschitzWith_one`: every bounded `K`-Lipschitz
  function `g : E →ᵇ F` on an extended pseudometric space is a positive scalar multiple of a
  `1`-Lipschitz function of norm at most `1`.
* `IsCompact.exists_finset_approx_completion_extension`: on a compact subset `K` of the metric
  completion of a pseudometric space `E`, the extensions of `L`-Lipschitz functions `E →ᵇ F`
  bounded by `C` into a proper normed space `F` admit a finite `η`-net in the uniform metric on
  `K`, by the Arzelà–Ascoli theorem.
-/

public section

open Set
open scoped NNReal BoundedContinuousFunction

/-- Rescaling a bounded `K`-Lipschitz function into the unit ball `BL₁` of `1`-Lipschitz
functions of norm at most `1`. -/
theorem LipschitzWith.exists_pos_smul_norm_le_one_lipschitzWith_one {E F : Type*}
    [PseudoEMetricSpace E] [SeminormedAddCommGroup F] [NormedSpace ℝ F] {g : E →ᵇ F} {K : ℝ≥0}
    (hK : LipschitzWith K g) :
    ∃ (c : ℝ) (f : E →ᵇ F), 0 < c ∧ ‖f‖ ≤ 1 ∧ LipschitzWith 1 f ∧ c • f = g := by
  set c : ℝ := max 1 (max ‖g‖ (K : ℝ))
  have hcpos : 0 < c := zero_lt_one.trans_le (le_max_left _ _)
  let f : E →ᵇ F := c⁻¹ • g
  have hf_norm : ‖f‖ ≤ 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hcpos.le), inv_mul_le_iff₀ hcpos, mul_one]
    exact (le_max_left _ _).trans (le_max_right _ _)
  have hmul_le : ‖c⁻¹‖₊ * K ≤ 1 := by
    rw [← NNReal.coe_le_coe, NNReal.coe_mul, coe_nnNorm,
      Real.norm_of_nonneg (inv_nonneg.2 hcpos.le), NNReal.coe_one, inv_mul_le_iff₀ hcpos, mul_one]
    exact (le_max_right _ _).trans (le_max_right _ _)
  have hf_lip : LipschitzWith 1 f := by
    simpa only [f, FunLike.coe_smul, Pi.smul_def, Function.comp_def] using
      ((lipschitzWith_smul c⁻¹).comp hK).weaken hmul_le
  exact ⟨c, f, hcpos, hf_norm, hf_lip, smul_inv_smul₀ hcpos.ne' g⟩

/-- **Finite uniform approximation of bounded Lipschitz functions.** On a compact subset `K` of
the completion of a pseudometric space `E`, the extensions of `L`-Lipschitz functions `f : E →ᵇ F`
bounded by `C` into a proper normed space `F` admit a finite `η`-net in the uniform metric on
`K`. -/
theorem IsCompact.exists_finset_approx_completion_extension {E F : Type*} [PseudoMetricSpace E]
    [NormedAddCommGroup F] [ProperSpace F] {K : Set (UniformSpace.Completion E)} (hK : IsCompact K)
    (C : ℝ) (L : ℝ≥0) {η : ℝ} (hη : 0 < η) :
    ∃ t : Finset {f : E →ᵇ F // ‖f‖ ≤ C ∧ LipschitzWith L f},
      ∀ f : {f : E →ᵇ F // ‖f‖ ≤ C ∧ LipschitzWith L f}, ∃ g ∈ t, ∀ y ∈ K,
        dist (UniformSpace.Completion.extension f.val y)
          (UniformSpace.Completion.extension g.val y) < η := by
  let ext : {f : E →ᵇ F // ‖f‖ ≤ C ∧ LipschitzWith L f} → UniformSpace.Completion E → F :=
    fun f ↦ UniformSpace.Completion.extension f.val
  have hmem (f : {f : E →ᵇ F // ‖f‖ ≤ C ∧ LipschitzWith L f}) (y : UniformSpace.Completion E) :
      ext f y ∈ Metric.closedBall (0 : F) C := by
    refine UniformSpace.Completion.induction_on y
      (Metric.isClosed_closedBall.preimage (UniformSpace.Completion.continuous_extension
        (f := f.val))) fun x ↦ ?_
    dsimp only [ext]
    rw [UniformSpace.Completion.extension_coe f.property.2.uniformContinuous, Metric.mem_closedBall,
      dist_zero_right]
    exact (f.val.norm_coe_le_norm x).trans f.property.1
  have hequi : EquicontinuousOn ext K :=
    (LipschitzWith.uniformEquicontinuous ext L fun f ↦
      f.property.2.completion_extension).equicontinuous.equicontinuousOn K
  obtain ⟨t, ht_fin, ht_cov⟩ := hequi.exists_finite_approx_of_isCompact hK
    (fun y _ ↦ (isCompact_closedBall (0 : F) C).totallyBounded.subset
      (range_subset_iff.2 fun f ↦ hmem f y))
    (Metric.dist_mem_uniformity hη)
  refine ⟨ht_fin.toFinset, fun f ↦ ?_⟩
  obtain ⟨u, hut, hu⟩ := ht_cov f
  exact ⟨u, ht_fin.mem_toFinset.2 hut, fun y hy ↦ by
    simpa only [ext, mem_ofPred_eq] using hu y hy⟩
