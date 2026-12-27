/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Invertible
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.Topology.Algebra.Module.Spaces.ContinuousLinearMap

/-!
# Pulling back a bilinear form, and the orthogonal projection onto the range

Let `b` be a continuous bilinear form on `W` and `A : V → W` a continuous linear map. The pullback
`(A^* b)(v, v') = b (A v) (A v')` is *strong* if it is invertible as a map from `V` to its
continuous dual. Then every `w : W` has a *tangential coordinate*, the vector `T w` of `V` with

`(A^* b)(T w, v) = b w (A v)` for all `v`,

and `w = A (T w) + N w`, where `N w` is orthogonal to the range of `A`. If `b` is symmetric this is
the orthogonal decomposition `W = range A ⊕ (range A)^⊥`. Neither positivity nor any nondegeneracy
of `b` itself is needed, and the spaces may be infinite-dimensional.

The maps `T` and `N` are given by formulas in `A`, `b` and the inverse of `A^* b`, so they depend
regularly on `A` and `b`. They are used for the splitting of the ambient tangent bundle along an
immersion, with `A` its differential.

## Main definitions

* `ContinuousLinearMap.pullbackBilin`: the form `A^* b`.
* `ContinuousLinearMap.tangentialCoord`: the map `T : W → V`.
* `ContinuousLinearMap.normalProjection`: the map `N : W → W`.

## Main results

* `ContinuousLinearMap.pullbackBilin_tangentialCoord`: the characterization of `T`.
* `ContinuousLinearMap.apply_normalProjection_left`: `N w` is orthogonal to the range of `A`.
* `ContinuousLinearMap.isCompl_range_orthogonal`: the range of `A` and its orthogonal complement
  are complementary.
-/

public section

noncomputable section

namespace ContinuousLinearMap

variable {𝕜 V W : Type*} [NormedField 𝕜]
  [AddCommGroup V] [Module 𝕜 V] [TopologicalSpace V]
  [AddCommGroup W] [Module 𝕜 W] [TopologicalSpace W]
  (b : W →L[𝕜] W →L[𝕜] 𝕜) (A : V →L[𝕜] W)

/-- The pullback `(v, v') ↦ b (A v) (A v')` of a continuous bilinear form `b` along `A`. -/
def pullbackBilin : V →L[𝕜] V →L[𝕜] 𝕜 :=
  (ContinuousLinearMap.precomp 𝕜 A).comp (b.comp A)

theorem pullbackBilin_def :
    b.pullbackBilin A = (ContinuousLinearMap.precomp 𝕜 A).comp (b.comp A) := (rfl)

@[simp]
theorem pullbackBilin_apply (v v' : V) : b.pullbackBilin A v v' = b (A v) (A v') := (rfl)

/-- The **tangential coordinate** of `w` for a form `b` and a map `A`: the vector `T w` with
`b (A (T w)) (A v) = b w (A v)` for all `v`, if the pullback of `b` along `A` is invertible as a map
into the continuous dual, and `0` otherwise. -/
def tangentialCoord : W →L[𝕜] V :=
  (b.pullbackBilin A).inverse ∘L (ContinuousLinearMap.precomp 𝕜 A) ∘L b

theorem tangentialCoord_def :
    b.tangentialCoord A =
      (b.pullbackBilin A).inverse ∘L (ContinuousLinearMap.precomp 𝕜 A) ∘L b := (rfl)

/-- The tangential coordinate is the inverse of the pulled-back form at the covector
`v ↦ b w (A v)`. -/
theorem tangentialCoord_apply (w : W) :
    b.tangentialCoord A w = (b.pullbackBilin A).inverse ((b w).comp A) := (rfl)

variable {b A}

/-- The characterization of the tangential coordinate `T`: `(A^* b)(T w, v) = b w (A v)`. -/
theorem pullbackBilin_tangentialCoord (h : (b.pullbackBilin A).IsInvertible) (w : W) (v : V) :
    b.pullbackBilin A (b.tangentialCoord A w) v = b w (A v) := by
  rw [tangentialCoord_apply, h.self_apply_inverse, comp_apply]

/-- The vectors `A (T w)` and `w` have the same pairings with the range of `A`. -/
theorem apply_tangentialCoord_left (h : (b.pullbackBilin A).IsInvertible) (w : W) (v : V) :
    b (A (b.tangentialCoord A w)) (A v) = b w (A v) := by
  rw [← pullbackBilin_apply, pullbackBilin_tangentialCoord h]

/-- A vector with the pairings of `w` is its tangential coordinate. -/
theorem eq_tangentialCoord_iff (h : (b.pullbackBilin A).IsInvertible) {w : W} {u : V} :
    u = b.tangentialCoord A w ↔ ∀ v, b.pullbackBilin A u v = b w (A v) := by
  refine ⟨fun hu v ↦ hu ▸ pullbackBilin_tangentialCoord h w v, fun hu ↦ h.injective ?_⟩
  ext v
  rw [hu, pullbackBilin_tangentialCoord h]

/-- The tangential coordinate of `A v` is `v`. -/
theorem tangentialCoord_apply_self (h : (b.pullbackBilin A).IsInvertible) (v : V) :
    b.tangentialCoord A (A v) = v :=
  ((eq_tangentialCoord_iff h).2 fun _ ↦ rfl).symm

/-- The tangential coordinate of a vector orthogonal to the range vanishes. -/
theorem tangentialCoord_eq_zero {w : W} (hw : ∀ v, b w (A v) = 0) : b.tangentialCoord A w = 0 := by
  rw [tangentialCoord_apply, show (b w).comp A = 0 from ContinuousLinearMap.ext hw, map_zero]

/-- The tangential coordinate of `w` vanishes exactly when `w` is orthogonal to the range. -/
theorem tangentialCoord_eq_zero_iff (h : (b.pullbackBilin A).IsInvertible) {w : W} :
    b.tangentialCoord A w = 0 ↔ ∀ v, b w (A v) = 0 :=
  ⟨fun hw v ↦ by rw [← pullbackBilin_tangentialCoord h, hw, map_zero, zero_apply],
    tangentialCoord_eq_zero⟩

/-- A strong pullback forces `A` to be injective. -/
theorem injective_of_isInvertible_pullbackBilin (h : (b.pullbackBilin A).IsInvertible) :
    Function.Injective A :=
  Function.LeftInverse.injective (tangentialCoord_apply_self h)

section Projection

variable [IsTopologicalAddGroup W]

variable (b A) in
/-- The **normal projection** `N w = w - A (T w)` for a form `b` and a map `A`, with `T` the
tangential coordinate. If the pullback of `b` along `A` is strong and `b` is symmetric, this is the
projection onto the orthogonal complement of the range of `A`, along the range. -/
def normalProjection : W →L[𝕜] W :=
  .id 𝕜 W - A ∘L b.tangentialCoord A

@[simp]
theorem normalProjection_apply (w : W) :
    b.normalProjection A w = w - A (b.tangentialCoord A w) := (rfl)

variable (b A) in
/-- The decomposition of `w` into its tangential and normal parts. -/
theorem apply_tangentialCoord_add_normalProjection (w : W) :
    A (b.tangentialCoord A w) + b.normalProjection A w = w := by
  rw [normalProjection_apply, add_sub_cancel]

/-- The normal projection takes values orthogonal to the range. -/
theorem apply_normalProjection_left (h : (b.pullbackBilin A).IsInvertible) (w : W) (v : V) :
    b (b.normalProjection A w) (A v) = 0 := by
  rw [normalProjection_apply, map_sub, sub_apply, apply_tangentialCoord_left h, sub_self]

/-- The normal projection vanishes on the range. -/
theorem normalProjection_apply_self (h : (b.pullbackBilin A).IsInvertible) (v : V) :
    b.normalProjection A (A v) = 0 := by
  rw [normalProjection_apply, tangentialCoord_apply_self h, sub_self]

/-- The normal projection fixes the vectors orthogonal to the range. -/
theorem normalProjection_eq_self {w : W} (hw : ∀ v, b w (A v) = 0) :
    b.normalProjection A w = w := by
  rw [normalProjection_apply, tangentialCoord_eq_zero hw, map_zero, sub_zero]

/-- The normal projection does not change pairings with vectors orthogonal to the range. -/
theorem apply_normalProjection_of_orthogonal (hb : ∀ w w', b w w' = b w' w) {u : W}
    (hu : ∀ v, b u (A v) = 0) (w : W) : b (b.normalProjection A w) u = b w u := by
  rw [normalProjection_apply, map_sub, sub_apply, hb (A _) u, hu, sub_zero]

/-- The pairing of two vectors is the sum of the pairings of their tangential and normal parts. -/
theorem apply_eq_pullbackBilin_add_normalProjection (hb : ∀ w w', b w w' = b w' w)
    (h : (b.pullbackBilin A).IsInvertible) (w w' : W) :
    b w w' = b.pullbackBilin A (b.tangentialCoord A w) (b.tangentialCoord A w') +
      b (b.normalProjection A w) (b.normalProjection A w') := by
  rw [apply_normalProjection_of_orthogonal hb (apply_normalProjection_left h w'),
    pullbackBilin_tangentialCoord h, normalProjection_apply, map_sub, add_sub_cancel]

end Projection

/-- **The orthogonal decomposition.** If the pullback of a symmetric form `b` along `A` is strong,
the range of `A` and its orthogonal complement for `b` are complementary. -/
theorem isCompl_range_orthogonal (hb : ∀ w w', b w w' = b w' w)
    (h : (b.pullbackBilin A).IsInvertible) :
    IsCompl A.range (b.toBilinForm.orthogonal A.range) := by
  have hmem {w : W} : w ∈ b.toBilinForm.orthogonal A.range ↔ ∀ v, b w (A v) = 0 := by
    rw [LinearMap.BilinForm.mem_orthogonal_iff]
    exact ⟨fun hw v ↦ (hb _ _).trans (hw _ ⟨v, rfl⟩), fun hw _ ⟨v, hv⟩ ↦ by
      rw [← hv]; exact (hb _ _).trans (hw v)⟩
  refine ⟨Submodule.disjoint_def.2 ?_, codisjoint_iff.2 (eq_top_iff.2 fun w _ ↦ ?_)⟩
  · rintro _ ⟨v, rfl⟩ hv
    have hv0 := tangentialCoord_eq_zero (hmem.1 hv)
    rw [coe_coe, tangentialCoord_apply_self h] at hv0
    rw [hv0, map_zero]
  · refine Submodule.mem_sup.2 ⟨A (b.tangentialCoord A w), ⟨_, rfl⟩,
      w - A (b.tangentialCoord A w), hmem.2 fun v ↦ ?_, add_sub_cancel _ _⟩
    rw [map_sub, sub_apply, apply_tangentialCoord_left h, sub_self]

end ContinuousLinearMap
