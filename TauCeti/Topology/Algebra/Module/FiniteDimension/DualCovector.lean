/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.LinearAlgebra.PerfectPairing.Basic

/-!
# Covectors of a space identified with a dual space

Let `V` be a finite-dimensional Hausdorff topological vector space over a complete field `𝕜`, and
let `e : V ≃ W*` be a linear equivalence with the algebraic dual of a vector space `W`. A covector
of `V`, that is a continuous linear functional, is then evaluation at an element of `W`. This file
defines the identification `LinearEquiv.covectorEquiv e` of the covectors of `V` with `W`.

The vector space `W` needs no topology, and it is finite-dimensional because its dual is.

## Main definitions

* `LinearEquiv.covectorEquiv`: the covectors of `V ≃ W*` are the elements of `W`.

## Main results

* `LinearEquiv.apply_covectorEquiv`, `LinearEquiv.covectorEquiv_symm_apply`: the covector of `ξ` is
  the linear functional `v ↦ e v ξ`.
* `LinearEquiv.covectorEquiv_comp`: composing covectors with the dual of a linear map `φ` applies
  `φ` to the corresponding elements.
-/

public section

noncomputable section

open Module

namespace LinearEquiv

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  {V : Type*} [AddCommGroup V] [Module 𝕜 V] [TopologicalSpace V] [IsTopologicalAddGroup V]
  [ContinuousSMul 𝕜 V] [T2Space V] [FiniteDimensional 𝕜 V]
  {W : Type*} [AddCommGroup W] [Module 𝕜 W] (e : V ≃ₗ[𝕜] Dual 𝕜 W)

/-- The covectors of `V ≃ W*` are the elements of `W`: the covector `α` corresponds to the element
`X` with `α v = e v X` for all `v`. For `α` the derivative of a function `f` at `v`, `X` is the
functional derivative `δf/δv` of `f` there. -/
def covectorEquiv : (V →L[𝕜] 𝕜) ≃ₗ[𝕜] W :=
  have : Module.Finite 𝕜 (Dual 𝕜 W) := .equiv e
  have : Module.Finite 𝕜 W := (finite_dual_iff 𝕜).1 this
  LinearMap.toContinuousLinearMap.symm ≪≫ₗ e.flip.symm

/-- The element of `W` of a covector `α` pairs with `v` to `α v`. -/
@[simp]
theorem apply_covectorEquiv (v : V) (α : V →L[𝕜] 𝕜) : e v (e.covectorEquiv α) = α v := by
  have : Module.Finite 𝕜 (Dual 𝕜 W) := .equiv e
  have : Module.Finite 𝕜 W := (finite_dual_iff 𝕜).1 this
  rw [covectorEquiv, ← flip_apply]
  simp

/-- The covector of `ξ ∈ W` is the linear function `v ↦ e v ξ`. -/
@[simp]
theorem covectorEquiv_symm_apply (ξ : W) (v : V) : e.covectorEquiv.symm ξ v = e v ξ := by
  rw [← apply_covectorEquiv e, apply_symm_apply]

/-- If `A : V' → V` is the dual `W'* → W*` of a linear map `φ : W → W'`, then precomposing covectors
with `A` applies `φ` to the elements of `W`. -/
theorem covectorEquiv_comp {V' : Type*} [AddCommGroup V'] [Module 𝕜 V'] [TopologicalSpace V']
    [IsTopologicalAddGroup V'] [ContinuousSMul 𝕜 V'] [T2Space V'] [FiniteDimensional 𝕜 V']
    {W' : Type*} [AddCommGroup W'] [Module 𝕜 W']
    (e' : V' ≃ₗ[𝕜] Dual 𝕜 W') (φ : W →ₗ[𝕜] W') (A : V' →L[𝕜] V)
    (hA : ∀ v ξ, e (A v) ξ = e' v (φ ξ)) (α : V →L[𝕜] 𝕜) :
    e'.covectorEquiv (α ∘L A) = φ (e.covectorEquiv α) := by
  rw [← eq_symm_apply]
  ext v
  simp [← hA]

end LinearEquiv
