/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.ContinuousMap.Bounded.Normed

/-!
# Lipschitz approximation of real bounded continuous functions from below

On a pseudometric space `E`, every real bounded continuous function `f` is the pointwise limit of
an increasing family of Lipschitz functions lying below it: the inf-convolutions

  `f_n x = ⨅ y, (f y + n · dist x y)`

are `n`-Lipschitz, lie between `-‖f‖` and `f`, and converge to `f` pointwise as `n → ∞`
(`BoundedContinuousFunction.exists_seq_lipschitzWith_le_tendsto`). Applied to `-f`, this gives
Lipschitz approximations from above. Integrals against bounded Lipschitz functions therefore
control integrals against all bounded continuous functions, with no countability assumption on
`E` or on the index of the measures.
-/

public section

noncomputable section

open Filter Topology
open scoped NNReal

namespace BoundedContinuousFunction

variable {E : Type*} [PseudoMetricSpace E]

/-- **Lipschitz approximation from below.** A real bounded continuous function `f` on a
pseudometric space is the pointwise limit of bounded continuous functions `g n` that are
`n`-Lipschitz and satisfy `-‖f‖ ≤ g n ≤ f`. -/
theorem exists_seq_lipschitzWith_le_tendsto (f : E →ᵇ ℝ) :
    ∃ g : ℕ → E →ᵇ ℝ, (∀ n : ℕ, LipschitzWith n (g n)) ∧ (∀ n x, g n x ≤ f x) ∧
      (∀ n x, -‖f‖ ≤ g n x) ∧ ∀ x, Tendsto (fun n ↦ g n x) atTop (𝓝 (f x)) := by
  have hf (y : E) : -‖f‖ ≤ f y := (abs_le.1 ((Real.norm_eq_abs _).symm ▸ f.norm_coe_le_norm y)).1
  -- the inf-convolution with the cone `n · dist`
  set h : ℕ → E → ℝ := fun n x ↦ ⨅ y, (f y + n * dist x y) with hh
  have hb (n : ℕ) (x : E) : BddBelow (Set.range fun y ↦ f y + n * dist x y) :=
    ⟨-‖f‖, Set.forall_mem_range.2 fun y ↦ by nlinarith [hf y, dist_nonneg (x := x) (y := y)]⟩
  have hle (n : ℕ) (x : E) : h n x ≤ f x := by
    simpa using ciInf_le (hb n x) x
  have hlow (n : ℕ) (x : E) : -‖f‖ ≤ h n x :=
    have : Nonempty E := ⟨x⟩
    le_ciInf fun y ↦ by nlinarith [hf y, dist_nonneg (x := x) (y := y)]
  have hlip (n : ℕ) : LipschitzWith n (h n) := by
    refine LipschitzWith.of_le_add_mul _ fun x x' ↦ ?_
    have : Nonempty E := ⟨x⟩
    refine sub_le_iff_le_add.1 (le_ciInf fun y ↦ ?_)
    have := ciInf_le (hb n x) y
    have := dist_triangle x x' y
    simp only [hh, NNReal.coe_natCast] at this ⊢
    nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have hbound (n : ℕ) (x : E) : ‖h n x‖ ≤ ‖f‖ := by
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨hlow n x, (hle n x).trans ((le_abs_self _).trans (f.norm_coe_le_norm x))⟩
  refine ⟨fun n ↦ ofNormedAddCommGroup (h n) (hlip n).continuous ‖f‖ (hbound n), hlip,
    hle, hlow, fun x ↦ ?_⟩
  simp only [coe_ofNormedAddCommGroup]
  refine tendsto_order.2 ⟨fun a ha ↦ ?_, fun a ha ↦ .of_forall fun n ↦ (hle n x).trans_lt ha⟩
  -- near `x` the values of `f` exceed `a`; far from `x` the cone term wins for large `n`
  obtain ⟨δ, hδ, hfδ⟩ := Metric.continuousAt_iff.1 f.continuous.continuousAt ((f x - a) / 2)
    (by linarith)
  obtain ⟨N, hN⟩ := exists_nat_ge (2 * ‖f‖ / δ)
  filter_upwards [eventually_ge_atTop (N + 1)] with n hn
  have hn' : 2 * ‖f‖ < n * δ := by
    have : (N : ℝ) + 1 ≤ n := by exact_mod_cast hn
    rw [div_le_iff₀ hδ] at hN
    nlinarith [norm_nonneg f]
  have hpos : a < f x - ((f x - a) / 2) := by linarith
  have : Nonempty E := ⟨x⟩
  refine hpos.trans_le (le_ciInf fun y ↦ ?_)
  rcases lt_or_ge (dist y x) δ with hy | hy
  · have := hfδ hy
    rw [Real.dist_eq, abs_lt] at this
    nlinarith [dist_nonneg (x := x) (y := y), (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  · rw [dist_comm] at hy
    have := mul_le_mul_of_nonneg_left hy (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
    have := (abs_le.1 ((Real.norm_eq_abs _).symm ▸ f.norm_coe_le_norm x)).2
    nlinarith [hf y]

end BoundedContinuousFunction
