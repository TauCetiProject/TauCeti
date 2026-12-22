/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Positive
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.ContinuousMap.Lattice
public import Mathlib.Analysis.Normed.Operator.Basic
import TauCeti.Analysis.Normed.Order.OrderUnit
import TauCeti.Analysis.Normed.Order.PositiveLinearMap

/-!
# Positive linear maps between spaces of continuous functions

A positive linear map `L` from the real-valued continuous functions on a compact space is bounded
by its value at `1`: pointwise `|L f y| ≤ ‖f‖ L 1 y`, and, when the target is also a space of
continuous functions on a compact space, `‖L f‖ ≤ ‖L 1‖ ‖f‖`. So `L` is automatically
continuous, and its operator norm is `‖L 1‖`.

## Main results

* `PositiveLinearMap.abs_apply_apply_le` bounds `|L f y|` by `‖f‖ * L 1 y` at each point `y`.
* `PositiveLinearMap.norm_apply_le`: `‖L f‖ ≤ ‖L 1‖ * ‖f‖` on `C(X, ℝ)`, for `X` compact.
* `PositiveLinearMap.continuous_of_compactSpace`: such a map is continuous.
* `PositiveContinuousLinearMap.opNorm_eq_norm_apply_one`: its operator norm is `‖L 1‖`.

## References

* R. A. DeVore and G. G. Lorentz, *Constructive Approximation*, Grundlehren der mathematischen
  Wissenschaften 303, Springer, 1993, Chapter 1, §3, p. 8.
-/

public section

namespace PositiveLinearMap

variable {X Y : Type*} [TopologicalSpace X] [CompactSpace X] [TopologicalSpace Y]

/-- A positive linear map on the real-valued continuous functions on a compact space satisfies
`|L f y| ≤ ‖f‖ * L 1 y` at every point `y`. -/
theorem abs_apply_apply_le (L : C(X, ℝ) →ₚ[ℝ] C(Y, ℝ)) (f : C(X, ℝ)) (y : Y) :
    |L f y| ≤ ‖f‖ * L 1 y := by
  simpa [mul_comm] using abs_apply_le_mul_norm
    ((ContinuousMap.evalCLM ℝ y).toLinearMap ∘ₗ L.toLinearMap)
    (fun _ _ h ↦ ContinuousMap.le_def.mp (OrderHomClass.mono L h) y)
    ContinuousMap.le_norm_smul_one f

/-- A positive linear map between the spaces of real-valued continuous functions on compact spaces
satisfies `‖L f‖ ≤ ‖L 1‖ * ‖f‖`. -/
theorem norm_apply_le [CompactSpace Y] (L : C(X, ℝ) →ₚ[ℝ] C(Y, ℝ)) (f : C(X, ℝ)) :
    ‖L f‖ ≤ ‖L 1‖ * ‖f‖ := by
  cases isEmpty_or_nonempty Y with
  | inl h => simp [Subsingleton.elim (L f) 0, Subsingleton.elim (L 1) 0]
  | inr h =>
    exact (TauCeti.isOrderUnitNorm_continuousMap_one (K := Y)).norm_map_le
      ContinuousMap.le_norm_smul_one L (OrderHomClass.mono L) f

/-- A positive linear map from the real-valued continuous functions on a compact space to the
real-valued continuous functions on a topological space, with the compact-open topology, is
continuous. -/
theorem continuous_of_compactSpace (L : C(X, ℝ) →ₚ[ℝ] C(Y, ℝ)) : Continuous L := by
  refine ContinuousMap.continuous_of_continuous_uncurry _ (continuous_iff_continuousAt.mpr ?_)
  rintro ⟨f, y⟩
  -- Near `(f, y)`, write `L g z = L (g - f) z + L f z` and bound the first term by `‖g - f‖ L 1 z`.
  have h0 : Filter.Tendsto (fun p : C(X, ℝ) × Y ↦ L (p.1 - f) p.2) (nhds (f, y)) (nhds 0) := by
    refine squeeze_zero_norm (fun p ↦ L.abs_apply_apply_le (p.1 - f) p.2) ?_
    have hc : Continuous fun p : C(X, ℝ) × Y ↦ ‖p.1 - f‖ * L 1 p.2 := by fun_prop
    simpa using hc.tendsto (f, y)
  have h1 : Filter.Tendsto (fun p : C(X, ℝ) × Y ↦ L f p.2) (nhds (f, y)) (nhds (L f y)) :=
    ((L f).continuous.comp continuous_snd).tendsto (f, y)
  simpa [ContinuousAt, Function.uncurry_def] using h0.add h1

end PositiveLinearMap

/-- The operator norm of a positive linear map `L` between the spaces of real-valued continuous
functions on compact spaces is `‖L 1‖`. -/
theorem PositiveContinuousLinearMap.opNorm_eq_norm_apply_one {X Y : Type*} [TopologicalSpace X]
    [CompactSpace X] [TopologicalSpace Y] [CompactSpace Y] (L : C(X, ℝ) →P[ℝ] C(Y, ℝ)) :
    ‖L.toContinuousLinearMap‖ = ‖L 1‖ := by
  cases isEmpty_or_nonempty Y with
  | inl h =>
    rw [Subsingleton.elim L.toContinuousLinearMap 0, ContinuousLinearMap.opNorm_zero,
      Subsingleton.elim (L 1) 0, norm_zero]
  | inr h =>
    have h1 : ‖(1 : C(X, ℝ))‖ ≤ 1 := (ContinuousMap.norm_le _ zero_le_one).mpr fun x ↦ by simp
    exact (TauCeti.isOrderUnitNorm_continuousMap_one (K := Y)).opNorm_eq_norm_apply
      ContinuousMap.le_norm_smul_one h1 L.toContinuousLinearMap (OrderHomClass.mono L)
