/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Dual
public import Mathlib.Topology.ContinuousMap.Bounded.Normed

/-!
# Coefficient functions of a bounded, weakly continuous map

Let `v : X → E` be a bounded map into a normed space that is continuous for the weak topology of
`E`. For every `φ` in the dual of `E`, the function `x ↦ φ (v x)` is bounded and continuous, and it
depends linearly and boundedly on `φ`. `BoundedContinuousFunction.coefficientCLM` is the resulting
operator from the dual of `E` to the bounded continuous functions on `X`. For `v` the orbit map
`x ↦ π x ξ` of a representation `π`, its values are the coefficients of `π` at the vector `ξ`.

## Main definitions

* `BoundedContinuousFunction.coefficientCLM`: the operator `φ ↦ (x ↦ φ (v x))`.

## Main results

* `BoundedContinuousFunction.norm_coefficientCLM_le`: its norm is at most any nonnegative bound for
  the norm of `v`.
-/

public section

noncomputable section

open scoped BoundedContinuousFunction

namespace BoundedContinuousFunction

variable {X 𝕜 E : Type*} [TopologicalSpace X] [NontriviallyNormedField 𝕜]
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- The operator that sends `φ` in the dual of `E` to the bounded continuous function
`x ↦ φ (v x)`, for a bounded and weakly continuous map `v : X → E`. -/
def coefficientCLM (v : X → E) {C : ℝ} (hC : ∀ x, ‖v x‖ ≤ C)
    (hv : ∀ φ : StrongDual 𝕜 E, Continuous fun x ↦ φ (v x)) : StrongDual 𝕜 E →L[𝕜] (X →ᵇ 𝕜) :=
  LinearMap.mkContinuousOfExistsBound
    { toFun φ := ofNormedAddCommGroup (fun x ↦ φ (v x)) (hv φ) (‖φ‖ * C) fun x ↦
        φ.le_of_opNorm_le_of_le le_rfl (hC x)
      map_add' _ _ := by ext; simp
      map_smul' _ _ := by ext; simp }
    ⟨|C|, fun φ ↦ (norm_le (by positivity)).2 fun x ↦
      (φ.le_of_opNorm_le_of_le le_rfl ((hC x).trans (le_abs_self C))).trans_eq (mul_comm _ _)⟩

@[simp]
theorem coefficientCLM_apply_apply (v : X → E) {C : ℝ} (hC : ∀ x, ‖v x‖ ≤ C)
    (hv : ∀ φ : StrongDual 𝕜 E, Continuous fun x ↦ φ (v x)) (φ : StrongDual 𝕜 E) (x : X) :
    coefficientCLM v hC hv φ x = φ (v x) :=
  (rfl)

/-- The operator `φ ↦ (x ↦ φ (v x))` has norm at most `C` when `‖v x‖ ≤ C` for all `x`. -/
theorem norm_coefficientCLM_le (v : X → E) {C : ℝ} (hC : ∀ x, ‖v x‖ ≤ C)
    (hv : ∀ φ : StrongDual 𝕜 E, Continuous fun x ↦ φ (v x)) (hC₀ : 0 ≤ C) :
    ‖coefficientCLM v hC hv‖ ≤ C :=
  ContinuousLinearMap.opNorm_le_bound _ hC₀ fun φ ↦ (norm_le (by positivity)).2 fun x ↦ by
    simpa [mul_comm] using φ.le_of_opNorm_le_of_le le_rfl (hC x)

end BoundedContinuousFunction
