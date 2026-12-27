/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Invertible
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.LinearAlgebra.QuadraticForm.Basic
public import Mathlib.Topology.Algebra.Module.Spaces.ContinuousLinearMap

/-!
# The orthogonal projection onto the range of a map, for a bilinear form

Let `b` be a continuous bilinear form on `W` and `A : V → W` a continuous linear map. The pullback
`(A^* b)(v, v') = b (A v) (A v')`, written `(precomp 𝕜 A).comp (b.comp A)` as a continuous form, is
*strong* if it is invertible as a map from `V` to its continuous dual. Then every `w : W` has a
*range coordinate*, the vector `T w` of `V` with

`b (A (T w)) (A v) = b w (A v)` for all `v`,

and `w = A (T w) + N w`, where `N w` is orthogonal to the range of `A`. If `b` is symmetric this is
the orthogonal decomposition `W = range A ⊕ (range A)^⊥`. Neither positivity nor any nondegeneracy
of `b` itself is needed, and the spaces may be infinite-dimensional.

The maps `T` and `N` are given by formulas in `A`, `b` and the inverse of `A^* b`, so they depend
regularly on `A` and `b`. They are used for the splitting of the ambient tangent bundle along an
immersion, with `A` its differential.

## Main definitions

* `ContinuousLinearMap.rangeCoord`: the map `T : W → V`.
* `ContinuousLinearMap.orthogonalComplementProjection`: the map `N : W → W`.

## Main results

* `ContinuousLinearMap.eq_rangeCoord_iff`: the characterization of `T`.
* `ContinuousLinearMap.apply_orthogonalComplementProjection_left_eq_zero`: `N w` is orthogonal to
  the range of `A`.
* `LinearMap.BilinForm.toQuadraticMap_restrict_range_comp_rangeRestrict`: the form restricted
  to the range of `A`, as a quadratic form.
* `ContinuousLinearMap.isCompl_range_orthogonal`: the range of `A` and its orthogonal complement
  are complementary.
-/

public section

noncomputable section

/-- The quadratic form of the restriction of `B` to the range of a linear map `A`, composed with the
corestriction of `A`, is the quadratic form of the pullback of `B` along `A`. -/
theorem LinearMap.BilinForm.toQuadraticMap_restrict_range_comp_rangeRestrict {R M N : Type*}
    [CommSemiring R] [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]
    (B : LinearMap.BilinForm R M) (A : N →ₗ[R] M) :
    (B.restrict A.range).toQuadraticMap.comp A.rangeRestrict = (B.comp A A).toQuadraticMap := by
  ext v
  simp [LinearMap.BilinMap.toQuadraticMap_apply]

namespace ContinuousLinearMap

variable {𝕜 V W : Type*} [NormedField 𝕜]
  [AddCommGroup V] [Module 𝕜 V] [TopologicalSpace V]
  [AddCommGroup W] [Module 𝕜 W] [TopologicalSpace W]
  (b : W →L[𝕜] W →L[𝕜] 𝕜) (A : V →L[𝕜] W)

/-- The **range coordinate** of `w` for a form `b` and a map `A`: the vector `T w` with
`b (A (T w)) (A v) = b w (A v)` for all `v`, if the pullback of `b` along `A` is invertible as a map
into the continuous dual, and `0` otherwise. -/
def rangeCoord : W →L[𝕜] V :=
  ((precomp 𝕜 A).comp (b.comp A)).inverse ∘L (precomp 𝕜 A) ∘L b

/-- The range coordinate is the inverse of the pulled-back form at the covector
`v ↦ b w (A v)`. -/
theorem rangeCoord_apply (w : W) :
    b.rangeCoord A w = ((precomp 𝕜 A).comp (b.comp A)).inverse ((b w).comp A) := (rfl)

variable {b A}

/-- The range coordinate of a vector orthogonal to the range vanishes. -/
theorem rangeCoord_eq_zero {w : W} (hw : ∀ v, b w (A v) = 0) : b.rangeCoord A w = 0 := by
  rw [rangeCoord_apply, show (b w).comp A = 0 from ContinuousLinearMap.ext hw, map_zero]

/-- For a symmetric form, a vector lies in the orthogonal complement of the range of `A` when it
is orthogonal to every `A v`. -/
theorem mem_orthogonal_range_iff (hb : ∀ w w', b w w' = b w' w) {w : W} :
    w ∈ b.toBilinForm.orthogonal A.range ↔ ∀ v, b w (A v) = 0 := by
  rw [LinearMap.BilinForm.mem_orthogonal_iff]
  exact ⟨fun hw v ↦ (hb _ _).trans (hw _ ⟨v, rfl⟩), fun hw _ ⟨v, hv⟩ ↦ by
    rw [← hv]; exact (hb _ _).trans (hw v)⟩

section Strong

variable (h : ((precomp 𝕜 A).comp (b.comp A)).IsInvertible)
include h

/-- The vectors `A (T w)` and `w` have the same pairings with the range of `A`. -/
theorem apply_rangeCoord_left (w : W) (v : V) : b (A (b.rangeCoord A w)) (A v) = b w (A v) :=
  -- The left side is the pulled-back form at `T w` and `v`.
  DFunLike.congr_fun (h.self_apply_inverse ((b w).comp A)) v

/-- The characterization of the range coordinate by its pairings with the range of `A`. -/
theorem eq_rangeCoord_iff {w : W} {u : V} :
    u = b.rangeCoord A w ↔ ∀ v, b (A u) (A v) = b w (A v) := by
  refine ⟨fun hu v ↦ hu ▸ apply_rangeCoord_left h w v, fun hu ↦ h.injective ?_⟩
  ext v
  exact (hu v).trans (apply_rangeCoord_left h w v).symm

/-- The range coordinate of `A v` is `v`. -/
@[simp]
theorem rangeCoord_apply_self (v : V) : b.rangeCoord A (A v) = v :=
  ((eq_rangeCoord_iff h).2 fun _ ↦ rfl).symm

/-- The range coordinate of `w` vanishes exactly when `w` is orthogonal to the range. -/
theorem rangeCoord_eq_zero_iff {w : W} : b.rangeCoord A w = 0 ↔ ∀ v, b w (A v) = 0 :=
  ⟨fun hw v ↦ by rw [← apply_rangeCoord_left h, hw, map_zero, map_zero, zero_apply],
    rangeCoord_eq_zero⟩

/-- A strong pullback forces `A` to be injective. -/
theorem injective_of_isInvertible_pullback : Function.Injective A :=
  Function.LeftInverse.injective (rangeCoord_apply_self h)

end Strong

section Projection

variable [IsTopologicalAddGroup W]

variable (b A) in
/-- The projection `N w = w - A (T w)` for a form `b` and a map `A`, with `T` the range coordinate.
If the pullback of `b` along `A` is strong and `b` is symmetric, this is the projection onto the
**orthogonal complement** of the range of `A`, along the range. -/
def orthogonalComplementProjection : W →L[𝕜] W :=
  .id 𝕜 W - A ∘L b.rangeCoord A

@[simp]
theorem orthogonalComplementProjection_apply (w : W) :
    b.orthogonalComplementProjection A w = w - A (b.rangeCoord A w) := (rfl)

variable (b A) in
/-- The decomposition of `w` into its part in the range and its orthogonal part. -/
theorem apply_rangeCoord_add_orthogonalComplementProjection (w : W) :
    A (b.rangeCoord A w) + b.orthogonalComplementProjection A w = w := by
  rw [orthogonalComplementProjection_apply, add_sub_cancel]

/-- The projection takes values orthogonal to the range. -/
theorem apply_orthogonalComplementProjection_left_eq_zero
    (h : ((precomp 𝕜 A).comp (b.comp A)).IsInvertible) (w : W) (v : V) :
    b (b.orthogonalComplementProjection A w) (A v) = 0 := by
  rw [orthogonalComplementProjection_apply, map_sub, sub_apply, apply_rangeCoord_left h, sub_self]

/-- The projection vanishes on the range. -/
theorem orthogonalComplementProjection_apply_self
    (h : ((precomp 𝕜 A).comp (b.comp A)).IsInvertible) (v : V) :
    b.orthogonalComplementProjection A (A v) = 0 := by
  rw [orthogonalComplementProjection_apply, rangeCoord_apply_self h, sub_self]

/-- The projection fixes the vectors orthogonal to the range. -/
theorem orthogonalComplementProjection_eq_self {w : W} (hw : ∀ v, b w (A v) = 0) :
    b.orthogonalComplementProjection A w = w := by
  rw [orthogonalComplementProjection_apply, rangeCoord_eq_zero hw, map_zero, sub_zero]

/-- The projection does not change pairings with vectors orthogonal to the range. -/
theorem apply_orthogonalComplementProjection_of_orthogonal (hb : ∀ w w', b w w' = b w' w) {u : W}
    (hu : ∀ v, b u (A v) = 0) (w : W) :
    b (b.orthogonalComplementProjection A w) u = b w u := by
  rw [orthogonalComplementProjection_apply, map_sub, sub_apply, hb (A _) u, hu, sub_zero]

/-- The pairing of two vectors is the sum of the pairings of their parts in the range and of their
orthogonal parts. -/
theorem apply_eq_apply_rangeCoord_add_apply_orthogonalComplementProjection
    (hb : ∀ w w', b w w' = b w' w) (h : ((precomp 𝕜 A).comp (b.comp A)).IsInvertible) (w w' : W) :
    b w w' = b (A (b.rangeCoord A w)) (A (b.rangeCoord A w')) +
      b (b.orthogonalComplementProjection A w) (b.orthogonalComplementProjection A w') := by
  rw [apply_orthogonalComplementProjection_of_orthogonal hb
      (apply_orthogonalComplementProjection_left_eq_zero h w'),
    apply_rangeCoord_left h, orthogonalComplementProjection_apply, map_sub, add_sub_cancel]

end Projection

/-- **The orthogonal decomposition.** If the pullback of a symmetric form `b` along `A` is strong,
the range of `A` and its orthogonal complement for `b` are complementary. -/
theorem isCompl_range_orthogonal (hb : ∀ w w', b w w' = b w' w)
    (h : ((precomp 𝕜 A).comp (b.comp A)).IsInvertible) :
    IsCompl A.range (b.toBilinForm.orthogonal A.range) := by
  refine ⟨Submodule.disjoint_def.2 ?_, codisjoint_iff.2 (eq_top_iff.2 fun w _ ↦ ?_)⟩
  · rintro _ ⟨v, rfl⟩ hv
    have hv0 := rangeCoord_eq_zero ((mem_orthogonal_range_iff hb).1 hv)
    rw [coe_coe, rangeCoord_apply_self h] at hv0
    rw [hv0, map_zero]
  · refine Submodule.mem_sup.2 ⟨A (b.rangeCoord A w), ⟨_, rfl⟩,
      w - A (b.rangeCoord A w), (mem_orthogonal_range_iff hb).2 fun v ↦ ?_, add_sub_cancel _ _⟩
    rw [map_sub, sub_apply, apply_rangeCoord_left h, sub_self]

end ContinuousLinearMap
