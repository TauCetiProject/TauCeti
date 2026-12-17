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
public import TauCeti.Algebra.Order.Module.PositiveLinearMap
import TauCeti.Analysis.Normed.Order.OrderUnit

/-!
# Positive linear maps between spaces of continuous functions

A positive linear map `L` of vector lattices satisfies `|L f| ≤ L |f|`. For spaces of real-valued
continuous functions on compact spaces this gives `‖L f‖ ≤ ‖L 1‖ ‖f‖`, so that `L` is
automatically continuous, and its operator norm is `‖L 1‖`.

## Main results

* `PositiveLinearMap.norm_apply_le`: `‖L f‖ ≤ ‖L 1‖ * ‖f‖` on `C(X, ℝ)`, for `X` compact.
* `PositiveLinearMap.continuous_of_compactSpace`: such a map is continuous.
* `PositiveContinuousLinearMap.opNorm_eq_norm_apply_one`: its operator norm is `‖L 1‖`.

## References

* R. A. DeVore and G. G. Lorentz, *Constructive Approximation*, Grundlehren der mathematischen
  Wissenschaften 303, Springer, 1993, Chapter 1, §3, p. 8.
-/

public section

private theorem le_norm_smul_one {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (f : C(X, ℝ)) : f ≤ ‖f‖ • (1 : C(X, ℝ)) :=
  ContinuousMap.le_def.mpr fun x ↦ by
    simpa using (le_abs_self (f x)).trans (f.norm_coe_le_norm x)

namespace PositiveLinearMap

variable {X Y : Type*} [TopologicalSpace X] [CompactSpace X] [TopologicalSpace Y]

/-- A positive linear map on the real-valued continuous functions on a compact space satisfies
`|L f y| ≤ ‖f‖ * L 1 y` at every point `y`. -/
theorem abs_apply_apply_le (L : C(X, ℝ) →ₚ[ℝ] C(Y, ℝ)) (f : C(X, ℝ)) (y : Y) :
    |L f y| ≤ ‖f‖ * L 1 y := by
  have hf : |f| ≤ ‖f‖ • (1 : C(X, ℝ)) := ContinuousMap.le_def.mpr fun x ↦ by
    simpa [ContinuousMap.abs_apply] using f.norm_coe_le_norm x
  have h := (L.abs_apply_le_apply_abs f).trans (OrderHomClass.mono L hf)
  rw [map_smul] at h
  simpa [ContinuousMap.abs_apply] using ContinuousMap.le_def.mp h y

/-- A positive linear map between the spaces of real-valued continuous functions on compact spaces
satisfies `‖L f‖ ≤ ‖L 1‖ * ‖f‖`. -/
theorem norm_apply_le [CompactSpace Y] (L : C(X, ℝ) →ₚ[ℝ] C(Y, ℝ)) (f : C(X, ℝ)) :
    ‖L f‖ ≤ ‖L 1‖ * ‖f‖ := by
  cases isEmpty_or_nonempty Y with
  | inl h => simp [Subsingleton.elim (L f) 0, Subsingleton.elim (L 1) 0]
  | inr h =>
    exact (TauCeti.isOrderUnitNorm_continuousMap_one (K := Y)).norm_map_le
      le_norm_smul_one L (OrderHomClass.mono L) f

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
      le_norm_smul_one h1 L.toContinuousLinearMap (OrderHomClass.mono L)
