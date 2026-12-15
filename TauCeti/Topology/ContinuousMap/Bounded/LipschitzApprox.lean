/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.ContinuousMap.Bounded.Normed
import TauCeti.Topology.Semicontinuity.Approximation

/-!
# Lipschitz approximation of real bounded continuous functions from below

On a pseudometric space `E`, every real bounded continuous function `f` is the pointwise limit of
a sequence of Lipschitz functions lying below it. Shifting by `‖f‖` makes the function nonnegative,
so we can apply the truncated inf-convolutions `TauCeti.lscApproxAux`. After shifting back, these
are `n`-Lipschitz, lie between `-‖f‖` and `f`, and converge to `f` pointwise as `n → ∞`
(`BoundedContinuousFunction.exists_seq_lipschitzWith_le_tendsto`). Applied to `-f`, this gives
Lipschitz approximations from above. Integrals against bounded Lipschitz functions therefore
control integrals against all bounded continuous functions, with no countability assumption on
`E` or on the index of the measures.
-/

public section

noncomputable section

open Filter Topology TauCeti
open scoped NNReal

namespace BoundedContinuousFunction

variable {E : Type*} [PseudoMetricSpace E]

/-- **Lipschitz approximation from below.** A real bounded continuous function `f` on a
pseudometric space is the pointwise limit of bounded continuous functions `g n` that are
`n`-Lipschitz and satisfy `-‖f‖ ≤ g n ≤ f`. -/
theorem exists_seq_lipschitzWith_le_tendsto (f : E →ᵇ ℝ) :
    ∃ g : ℕ → E →ᵇ ℝ, (∀ n : ℕ, LipschitzWith n (g n)) ∧ (∀ n x, g n x ≤ f x) ∧
      (∀ n x, -‖f‖ ≤ g n x) ∧ ∀ x, Tendsto (fun n ↦ g n x) atTop (𝓝 (f x)) := by
  let F := fun x ↦ ENNReal.ofReal (f x + ‖f‖)
  have hF : Continuous F := ENNReal.continuous_ofReal.comp (f.continuous.add continuous_const)
  have hreal (x : E) : (F x).toReal = f x + ‖f‖ :=
    ENNReal.toReal_ofReal (neg_le_iff_add_nonneg.mp (f.neg_norm_le_apply x))
  let h := fun n x ↦ lscApproxAux F n x - ‖f‖
  have hle (n : ℕ) (x : E) : h n x ≤ f x := by
    refine sub_le_iff_le_add.mpr ?_
    rw [← hreal]
    exact (lscApproxAux_le_toReal_inf F n x).trans (ENNReal.toReal_mono ENNReal.ofReal_ne_top
      inf_le_left)
  have hlow (n : ℕ) (x : E) : -‖f‖ ≤ h n x :=
    neg_le_sub_iff_le_add.mpr (by simpa using lscApproxAux_nonneg F n x)
  have hlip (n : ℕ) : LipschitzWith n (h n) := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    simp only [h, dist_sub_right]
    exact (lipschitzWith_lscApproxAux F n).dist_le_mul x y
  have hbound (n : ℕ) (x : E) : ‖h n x‖ ≤ ‖f‖ := by
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨hlow n x, (hle n x).trans (f.apply_le_norm x)⟩
  refine ⟨fun n ↦ ofNormedAddCommGroup (h n) (hlip n).continuous ‖f‖ (hbound n), hlip,
    hle, hlow, fun x ↦ ?_⟩
  have ht : Tendsto (fun n ↦ ENNReal.ofReal (lscApproxAux F n x)) atTop (𝓝 (F x)) := by
    rw [← iSup_ofReal_lscApproxAux (hF.lowerSemicontinuous x)]
    exact tendsto_atTop_iSup (fun _ _ hmn ↦
      ENNReal.ofReal_le_ofReal (monotone_lscApproxAux F x hmn))
  have ht' := (ENNReal.tendsto_toReal (a := F x) ENNReal.ofReal_ne_top).comp ht
  simpa only [coe_ofNormedAddCommGroup, h, Function.comp_apply,
    ENNReal.toReal_ofReal (lscApproxAux_nonneg F _ x), hreal, add_sub_cancel_right]
    using ht'.sub_const ‖f‖

end BoundedContinuousFunction
