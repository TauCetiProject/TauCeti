/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.MetricSpace.HolderNorm
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Lipschitz lower envelopes

The largest `L`-Lipschitz function below a real function `f` on a pseudometric space is
`x ↦ ⨅ y, f y + L * dist x y`. If `f x ≤ f y + e + L * dist x y` for all `x` and `y`, this function
is finite and lies between `f - e` and `f`
(`TauCeti.exists_lipschitzWith_le_of_forall_le_add`). So a function whose oscillation is Lipschitz
up to an error `e` is Lipschitz up to a uniform error `e`.

A `θ`-Hölder function with constant `H` and `θ ≤ 1` satisfies this at every scale `ε > 0`, with
`L = H ε^(θ - 1)` and `e = H ε^θ`, since `r^θ ≤ ε^θ + ε^(θ - 1) r` for `r ≥ 0`. This gives the
interpolation `HolderWith.exists_lipschitzWith_le`: Hölder functions are uniformly approximated by
Lipschitz functions, with explicit control of the constants.
-/

public section

open scoped NNReal

variable {X : Type*} [PseudoMetricSpace X]

/-- **Lipschitz lower envelope.** If `f x ≤ f y + e + L * dist x y` for all `x` and `y`, there is an
`L`-Lipschitz function `g ≤ f` whose value at `x` is the infimum of `f y + L * dist x y` over `y`.
In particular `f - e ≤ g`, and `g` is above every constant below `f`. -/
theorem TauCeti.exists_lipschitzWith_le_of_forall_le_add {f : X → ℝ} {L : ℝ≥0} {e : ℝ}
    (h : ∀ x y, f x ≤ f y + e + L * dist x y) :
    ∃ g : X → ℝ, LipschitzWith L g ∧ (∀ x, g x ≤ f x) ∧
      ∀ x c, (∀ y, c ≤ f y + L * dist x y) → c ≤ g x := by
  have hbdd (x : X) : BddBelow (Set.range fun y ↦ f y + L * dist x y) :=
    ⟨f x - e, by rintro _ ⟨y, rfl⟩; linarith [h x y]⟩
  refine ⟨fun x ↦ ⨅ y, f y + L * dist x y, .of_le_add_mul L fun x y ↦ ?_, fun x ↦ ?_,
    fun x c hc ↦ ?_⟩
  all_goals have : Nonempty X := ⟨x⟩
  · rw [← sub_le_iff_le_add]
    refine le_ciInf fun z ↦ ?_
    have h₁ := ciInf_le (hbdd x) z
    have h₂ := mul_le_mul_of_nonneg_left (dist_triangle x y z) L.coe_nonneg
    linarith
  · simpa using ciInf_le (hbdd x) x
  · exact le_ciInf hc

/-- For `θ ≤ 1` and `ε > 0`, the power `r^θ` is at most `ε^θ + ε^(θ - 1) r`. -/
theorem Real.rpow_le_rpow_add_rpow_sub_one_mul {r ε θ : ℝ} (hr : 0 ≤ r) (hε : 0 < ε)
    (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1) : r ^ θ ≤ ε ^ θ + ε ^ (θ - 1) * r := by
  rcases le_total r ε with h | h
  · exact (rpow_le_rpow hr h hθ₀).trans (le_add_of_nonneg_right (by positivity))
  · have hr' : 0 < r := hε.trans_le h
    calc r ^ θ = r ^ (θ - 1) * r := by rw [← rpow_add_one hr'.ne', sub_add_cancel]
      _ ≤ ε ^ (θ - 1) * r :=
        mul_le_mul_of_nonneg_right (rpow_le_rpow_of_nonpos hε h (sub_nonpos.2 hθ₁)) hr
      _ ≤ ε ^ θ + ε ^ (θ - 1) * r := le_add_of_nonneg_left (by positivity)

/-- **Lipschitz approximation of Hölder functions.** For `θ ≤ 1`, a real function which is
`θ`-Hölder with constant `H` is, for every scale `ε > 0`, within `H ε^θ` of a function which is
Lipschitz with constant `H ε^(θ - 1)`. The approximation lies below `f` and above every constant
below `f`. -/
theorem HolderWith.exists_lipschitzWith_le {f : X → ℝ} {H θ ε : ℝ≥0} (hf : HolderWith H θ f)
    (hθ : θ ≤ 1) (hε : 0 < ε) :
    ∃ g : X → ℝ, LipschitzWith (H * ε ^ ((θ : ℝ) - 1)) g ∧ (∀ x, g x ≤ f x) ∧
      (∀ x, f x ≤ g x + H * (ε : ℝ) ^ (θ : ℝ)) ∧ ∀ m, (∀ y, m ≤ f y) → ∀ x, m ≤ g x := by
  have key (x y : X) : f x ≤ f y + H * (ε : ℝ) ^ (θ : ℝ) +
      ((H * ε ^ ((θ : ℝ) - 1) : ℝ≥0) : ℝ) * dist x y := ?_
  · obtain ⟨g, hg, hle, hge⟩ := TauCeti.exists_lipschitzWith_le_of_forall_le_add key
    exact ⟨g, hg, hle, fun x ↦ sub_le_iff_le_add.1 (hge x _ fun y ↦ by linarith [key x y]),
      fun m hm x ↦ hge x m fun y ↦ (hm y).trans (le_add_of_nonneg_right (by positivity))⟩
  have h₁ := (le_abs_self _).trans ((Real.dist_eq _ _).symm.trans_le (hf.dist_le x y))
  have h₂ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_add_rpow_sub_one_mul
    (dist_nonneg (x := x) (y := y)) (NNReal.coe_pos.2 hε) θ.coe_nonneg (by exact_mod_cast hθ))
    H.coe_nonneg
  push_cast
  linarith
