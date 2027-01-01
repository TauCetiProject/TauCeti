/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.ContinuousMap.Algebra

/-!
# Scaling a continuous path about its value at a base point

For a base point `t₀` and a scalar `c`, the map `ContinuousMap.scaleFrom R t₀ c` sends a
continuous map `ω` to `t ↦ ω t₀ + c • (ω t - ω t₀)`: the value at `t₀` stays, and the increments are
multiplied by `c`. It is a continuous linear map for the compact-open topology.

## Main definitions

* `ContinuousMap.scaleFrom`: scaling about the value at a base point.
-/

public section

namespace ContinuousMap

variable {T R E : Type*} [TopologicalSpace T] [CommRing R] [AddCommGroup E] [TopologicalSpace E]
  [IsTopologicalAddGroup E] [Module R E] [ContinuousConstSMul R E]

variable (R) in
/-- The continuous linear map `ω ↦ (t ↦ ω t₀ + c • (ω t - ω t₀))` of `C(T, E)`. -/
noncomputable def scaleFrom (t₀ : T) (c : R) : C(T, E) →L[R] C(T, E) :=
  (ContinuousLinearMap.const R T).comp (evalCLM R t₀) +
    c • (.id R C(T, E) - (ContinuousLinearMap.const R T).comp (evalCLM R t₀))

@[simp]
theorem scaleFrom_apply (t₀ : T) (c : R) (ω : C(T, E)) (t : T) :
    scaleFrom R t₀ c ω t = ω t₀ + c • (ω t - ω t₀) := by
  simp [scaleFrom]

/-- Scaling by `0` gives the constant map with the value at the base point. -/
@[simp]
theorem scaleFrom_zero (t₀ : T) (ω : C(T, E)) : scaleFrom R t₀ 0 ω = const T (ω t₀) := by
  ext; simp

/-- Scaling by `1` changes nothing. -/
@[simp]
theorem scaleFrom_one (t₀ : T) : scaleFrom R t₀ 1 = .id R C(T, E) := by
  ext; simp

/-- Scaling twice about the value at `t₀` is scaling by the product. -/
theorem scaleFrom_scaleFrom (t₀ : T) (c d : R) (ω : C(T, E)) :
    scaleFrom R t₀ c (scaleFrom R t₀ d ω) = scaleFrom R t₀ (c * d) ω := by
  ext; simp [mul_smul]

/-- Scaling about the value at `t₀` commutes with adding a constant. -/
theorem scaleFrom_const_add (t₀ : T) (c : R) (x : E) (ω : C(T, E)) :
    scaleFrom R t₀ c (const T x + ω) = const T x + scaleFrom R t₀ c ω := by
  ext; simp

/-- For a map which is zero at the base point, scaling is multiplication by the scalar. -/
theorem scaleFrom_of_apply_eq_zero {t₀ : T} (c : R) {ω : C(T, E)} (h : ω t₀ = 0) :
    scaleFrom R t₀ c ω = c • ω := by
  ext; simp [h]

/-- Scaling commutes with a change of time that respects the base points. -/
theorem scaleFrom_comp {S : Type*} [TopologicalSpace S] (φ : C(S, T)) (s₀ : S) (c : R)
    (ω : C(T, E)) : scaleFrom R s₀ c (ω.comp φ) = (scaleFrom R (φ s₀) c ω).comp φ := by
  ext; simp

end ContinuousMap
