/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Module.Basic
public import Mathlib.Topology.ContinuousMap.Algebra
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Continuous functions with a geometric modulus along a sequence of relations

Let `E 0, E 1, …` be relations on a space `X`, where `E m x y` says that `x` and `y` are close to
the order `m`. The continuous functions `f` with `|f x - f y| ≤ K θ ^ m`, for some `K`, whenever
`E m x y` form the submodule `TauCeti.relLipschitz E θ` of `C(X, ℝ)`.

The example in symbolic dynamics is the relation `E m x y` that two sequences `x` and `y` agree on
the first `m` coordinates. For `0 < θ < 1`, the functions in `relLipschitz E θ` are then the
continuous functions that are Lipschitz for the metric `θ ^ min {k | x k ≠ y k}`. For `θ = 0` this
formula is the pseudometric that only compares `x 0` and `y 0`. For `θ < 0` it is no distance, and
`relLipschitz E θ` consists of the constant functions.

## Main definitions

* `TauCeti.relLipschitz E θ`: the submodule of the continuous functions `f` with
  `|f x - f y| ≤ K θ ^ m`, for some `K`, whenever `E m x y`.

## Main results

The first two results assume that `E 0` relates any two points and that `E 1` is reflexive.

* `TauCeti.apply_eq_of_abs_sub_le_mul_pow_of_neg`: for `θ < 0`, a function with
  `|f x - f y| ≤ K θ ^ m` whenever `E m x y` is constant.
* `TauCeti.relLipschitz_mono`: the submodule `relLipschitz E θ` is monotone in `θ`.
* `TauCeti.continuous_of_rel_dist_le_mul_pow`: if, for every `m`, all points near `x` are related to
  `x` by `E m`, then a function to a pseudometric space with `dist (f x) (f y) ≤ K θ ^ m` whenever
  `E m x y`, for a `θ < 1`, is continuous.
-/

public section

open Filter Topology

namespace TauCeti

variable {X : Type*} {E : ℕ → X → X → Prop} {θ : ℝ}

/-- For `θ < 0`, a function with `|f x - f y| ≤ K θ ^ m` whenever `E m x y` is constant, if `E 0`
relates any two points and `E 1` is reflexive. -/
theorem apply_eq_of_abs_sub_le_mul_pow_of_neg (h₀ : ∀ x y, E 0 x y) (h₁ : ∀ x, E 1 x x)
    {f : X → ℝ} {K : ℝ} (hθ : θ < 0)
    (hf : ∀ (m : ℕ) (x y : X), E m x y → |f x - f y| ≤ K * θ ^ m) (a b : X) : f a = f b := by
  have hK : K ≤ 0 := nonpos_of_mul_nonneg_left (by simpa using hf 1 a a (h₁ a)) hθ
  have h : |f a - f b| ≤ K := by simpa using hf 0 a b (h₀ a b)
  exact sub_eq_zero.1 (abs_nonpos_iff.1 (h.trans hK))

variable [TopologicalSpace X]

/-- Let `f` be a function to a pseudometric space with `dist (f x) (f y) ≤ K θ ^ m` whenever
`E m x y`, for a `θ < 1`. If, for every `x` and `m`, all points `y` near `x` satisfy `E m y x`, then
`f` is continuous. -/
theorem continuous_of_rel_dist_le_mul_pow {Y : Type*} [PseudoMetricSpace Y] {f : X → Y} {K : ℝ}
    (hE : ∀ (m : ℕ) (x : X), ∀ᶠ y in 𝓝 x, E m y x) (hθ : θ < 1)
    (hf : ∀ (m : ℕ) (x y : X), E m x y → dist (f x) (f y) ≤ K * θ ^ m) : Continuous f := by
  refine Metric.continuous_iff'.2 fun x ε hε ↦ ?_
  obtain ⟨m, hm⟩ : ∃ m : ℕ, K * θ ^ m < ε := by
    rcases lt_or_ge θ 0 with hθ₀ | hθ₀
    · -- For `θ < 0`, the bound for `m = 1` at the pair `x, x` gives `K ≤ 0`.
      have hK : K ≤ 0 :=
        nonpos_of_mul_nonneg_left (by simpa using hf 1 x x (hE 1 x).self_of_nhds) hθ₀
      exact ⟨0, by simpa using hK.trans_lt hε⟩
    · have hlim : Tendsto (fun m : ℕ ↦ K * θ ^ m) atTop (𝓝 0) := by
        simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hθ₀ hθ).const_mul K
      exact (hlim.eventually_lt_const hε).exists
  filter_upwards [hE m x] with y hy using (hf m y x hy).trans_lt hm

variable (E) in
/-- The continuous functions `f` with `|f x - f y| ≤ K θ ^ m`, for some `K`, whenever `E m x y`. -/
def relLipschitz (θ : ℝ) : Submodule ℝ C(X, ℝ) where
  carrier := {f | ∃ K, ∀ (m : ℕ) (x y : X), E m x y → |f x - f y| ≤ K * θ ^ m}
  zero_mem' := ⟨0, fun m x y _ ↦ by simp⟩
  add_mem' := by
    rintro f g ⟨K, hK⟩ ⟨M, hM⟩
    refine ⟨K + M, fun m x y h ↦ ?_⟩
    rw [add_apply, add_apply, add_sub_add_comm, add_mul]
    exact (abs_add_le _ _).trans (add_le_add (hK m x y h) (hM m x y h))
  smul_mem' := by
    rintro c f ⟨K, hK⟩
    refine ⟨|c| * K, fun m x y h ↦ ?_⟩
    rw [smul_apply, smul_apply, smul_eq_mul, smul_eq_mul, ← mul_sub, abs_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hK m x y h) (abs_nonneg c)

theorem mem_relLipschitz_iff {f : C(X, ℝ)} :
    f ∈ relLipschitz E θ ↔ ∃ K, ∀ (m : ℕ) (x y : X), E m x y → |f x - f y| ≤ K * θ ^ m :=
  Iff.rfl

/-- The submodule `relLipschitz E θ` is monotone in `θ`, if `E 0` relates any two points and `E 1`
is reflexive. -/
theorem relLipschitz_mono (h₀ : ∀ x y, E 0 x y) (h₁ : ∀ x, E 1 x x) {θ θ' : ℝ} (h : θ ≤ θ') :
    relLipschitz E θ ≤ relLipschitz E θ' := by
  rintro f ⟨K, hK⟩
  rcases lt_or_ge θ 0 with hθ | hθ
  · -- For `θ < 0` the function is constant.
    refine ⟨0, fun m x y _ ↦ ?_⟩
    rw [apply_eq_of_abs_sub_le_mul_pow_of_neg h₀ h₁ hθ hK x y, sub_self, abs_zero, zero_mul]
  refine ⟨|K|, fun m x y hxy ↦ (hK m x y hxy).trans ?_⟩
  gcongr
  exact le_abs_self K

end TauCeti
