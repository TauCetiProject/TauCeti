/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Invertible
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.Topology.Algebra.Module.Spaces.ContinuousLinearMap
public import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.LeftInverse
import TauCeti.LinearAlgebra.SesquilinearForm.Orthogonal
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Precomp

/-!
# The orthogonal projection onto the range of a map, for a bilinear form

Let `b` be a continuous bilinear form on `W` and `A : V → W` a continuous linear map. The pullback
`(A^* b)(v, v') = b (A v) (A v')`, written `(precomp 𝕜 A).comp (b.comp A)` as a continuous form, is
*strong* if it is invertible as a map from `V` to its continuous dual. Then every `w : W` has a
*range coordinate*, the vector `T w` of `V` with

`b (A (T w)) (A v) = b w (A v)` for all `v`,

and `w = A (T w) + N w`, where `N w` is orthogonal to the range of `A`. If `b` is reflexive, that is
if `b w w' = 0` implies `b w' w = 0`, this is the orthogonal decomposition
`W = range A ⊕ (range A)^⊥`. Symmetric and alternating forms are reflexive. Neither positivity nor
any nondegeneracy of `b` itself is needed, and the spaces may be infinite-dimensional.

The map `T` is the left inverse `ContinuousLinearMap.leftInverseAlong` of `A` along the kernel of
`w ↦ b w (A ·)`, and for a reflexive `b` this kernel is the orthogonal complement of the range.

The maps `T` and `N` are used for the splitting of the ambient tangent bundle along an immersion,
with `A` its differential. Their regularity in the base point is proved in that setting, where the
model spaces are normed: see
`TauCeti.Manifold.ContMDiffNondegenerateMetric.contMDiffAt_tangentialPart_apply` and
`TauCeti.Manifold.ContMDiffNondegenerateMetric.contMDiffAt_normalPart_apply`.

## Main definitions

* `ContinuousLinearMap.rangeCoord`: the map `T : W → V`.
* `ContinuousLinearMap.orthogonalComplementProjection`: the map `N : W → W`.

## Main results

* `ContinuousLinearMap.rangeCoord_def`: `T` is a `ContinuousLinearMap.leftInverseAlong`.
* `ContinuousLinearMap.eq_rangeCoord_iff`: the characterization of the vector `T w`.
* `ContinuousLinearMap.eq_rangeCoord`: `T` is the only left inverse of `A` that vanishes on the
  vectors orthogonal to the range of `A`.
* `ContinuousLinearMap.apply_orthogonalComplementProjection_left_eq_zero`: `N w` is orthogonal to
  the range of `A`.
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

/-- The **range coordinate** of `w` for a form `b` and a map `A`: the vector `T w` with
`b (A (T w)) (A v) = b w (A v)` for all `v`, if the pullback of `b` along `A` is invertible as a map
into the continuous dual, and `0` otherwise. -/
def rangeCoord : W →L[𝕜] V :=
  A.leftInverseAlong (precomp 𝕜 A ∘L b)

/-- The range coordinate is the left inverse of `A` along the kernel of `w ↦ b w (A ·)`. -/
theorem rangeCoord_def : b.rangeCoord A = A.leftInverseAlong (precomp 𝕜 A ∘L b) := (rfl)

/-- The range coordinate is the inverse of the pulled-back form at the covector
`v ↦ b w (A v)`. -/
theorem rangeCoord_apply (w : W) :
    b.rangeCoord A w = ((precomp 𝕜 A).comp (b.comp A)).inverse ((b w).comp A) :=
  leftInverseAlong_apply A (precomp 𝕜 A ∘L b) w

variable {b A}

/-- The range coordinate of a vector orthogonal to the range vanishes. -/
theorem rangeCoord_eq_zero {w : W} (hw : ∀ v, b w (A v) = 0) : b.rangeCoord A w = 0 := by
  rw [rangeCoord_apply, show (b w).comp A = 0 from ContinuousLinearMap.ext hw, map_zero]

/-- For a reflexive form, a vector lies in the orthogonal complement of the range of `A` when it
is orthogonal to every `A v`. -/
theorem mem_orthogonal_range_iff (hb : b.toBilinForm.IsRefl) {w : W} :
    w ∈ b.toBilinForm.orthogonal A.range ↔ ∀ v, b w (A v) = 0 :=
  (Submodule.mem_orthogonalBilin_range (B := b.toBilinForm) (f := A.toLinearMap)).trans
    (forall_congr' fun _ ↦ hb.eq_iff)

section Strong

variable (h : ((precomp 𝕜 A).comp (b.comp A)).IsInvertible)
include h

/-- The vectors `A (T w)` and `w` have the same pairings with the range of `A`. -/
theorem apply_rangeCoord_left (w : W) (v : V) : b (A (b.rangeCoord A w)) (A v) = b w (A v) :=
  DFunLike.congr_fun (apply_apply_leftInverseAlong (P := precomp 𝕜 A ∘L b) h w) v

/-- The characterization of the range coordinate by its pairings with the range of `A`. -/
theorem eq_rangeCoord_iff {w : W} {u : V} :
    u = b.rangeCoord A w ↔ ∀ v, b (A u) (A v) = b w (A v) := by
  refine ⟨fun hu v ↦ hu ▸ apply_rangeCoord_left h w v, fun hu ↦ h.injective ?_⟩
  ext v
  exact (hu v).trans (apply_rangeCoord_left h w v).symm

/-- The range coordinate of `A v` is `v`. -/
@[simp]
theorem rangeCoord_apply_self (v : V) : b.rangeCoord A (A v) = v :=
  leftInverseAlong_apply_self (P := precomp 𝕜 A ∘L b) h v

/-- The range coordinate is a left inverse of `A`. -/
@[simp]
theorem rangeCoord_comp_self : b.rangeCoord A ∘L A = .id 𝕜 V :=
  leftInverseAlong_comp_self (P := precomp 𝕜 A ∘L b) h

/-- **Uniqueness of the range coordinate.** A left inverse of `A` that vanishes on the vectors
orthogonal to the range of `A` is the range coordinate. -/
theorem eq_rangeCoord {K : W →L[𝕜] V} (hKA : K ∘L A = .id 𝕜 V)
    (hK : ∀ w, (∀ v, b w (A v) = 0) → K w = 0) : K = b.rangeCoord A :=
  eq_leftInverseAlong (P := precomp 𝕜 A ∘L b) h hKA fun w hw ↦
    hK w ((mem_ker_precomp_iff (T := A) (f := b w)).1 hw)

/-- The range coordinate of `w` vanishes exactly when `w` is orthogonal to the range. -/
theorem rangeCoord_eq_zero_iff {w : W} : b.rangeCoord A w = 0 ↔ ∀ v, b w (A v) = 0 :=
  (SetLike.ext_iff.1 (ker_leftInverseAlong (P := precomp 𝕜 A ∘L b) h) w).trans
    (mem_ker_precomp_iff (T := A) (f := b w))

/-- A strong pullback forces `A` to be injective. -/
theorem injective_of_isInvertible_pullback : Function.Injective A :=
  Function.LeftInverse.injective (rangeCoord_apply_self h)

end Strong

section Projection

variable [IsTopologicalAddGroup W]

variable (b A) in
/-- The projection `N w = w - A (T w)` for a form `b` and a map `A`, with `T` the range coordinate.
If the pullback of `b` along `A` is strong and `b` is reflexive, this is the projection onto the
**orthogonal complement** of the range of `A`, along the range. -/
def orthogonalComplementProjection : W →L[𝕜] W :=
  .id 𝕜 W - A ∘L b.rangeCoord A

variable (b A) in
/-- The defining formula of the projection to the orthogonal complement. -/
theorem orthogonalComplementProjection_def :
    b.orthogonalComplementProjection A = .id 𝕜 W - A ∘L b.rangeCoord A := (rfl)

@[simp]
theorem orthogonalComplementProjection_apply (w : W) :
    b.orthogonalComplementProjection A w = w - A (b.rangeCoord A w) := (rfl)

variable (b A) in
/-- Every `w` is the sum of `A (T w)` and `N w`. This holds by the definition of `N`, for any `b`
and `A`; the second summand is orthogonal to the range if the pullback of `b` along `A` is strong
(`ContinuousLinearMap.apply_orthogonalComplementProjection_left_eq_zero`). -/
theorem apply_rangeCoord_add_orthogonalComplementProjection (w : W) :
    A (b.rangeCoord A w) + b.orthogonalComplementProjection A w = w := by
  rw [orthogonalComplementProjection_apply, add_sub_cancel]

/-- If the pullback of `b` along `A` is strong, the projection takes values orthogonal to the
range. -/
theorem apply_orthogonalComplementProjection_left_eq_zero
    (h : ((precomp 𝕜 A).comp (b.comp A)).IsInvertible) (w : W) (v : V) :
    b (b.orthogonalComplementProjection A w) (A v) = 0 :=
  (mem_ker_precomp_iff (T := A) (f := b (b.orthogonalComplementProjection A w))).1
    (sub_apply_leftInverseAlong_mem_ker (P := precomp 𝕜 A ∘L b) h w) v

/-- If the pullback of `b` along `A` is strong, the projection vanishes on the range. -/
theorem orthogonalComplementProjection_apply_self
    (h : ((precomp 𝕜 A).comp (b.comp A)).IsInvertible) (v : V) :
    b.orthogonalComplementProjection A (A v) = 0 := by
  rw [orthogonalComplementProjection_apply, rangeCoord_apply_self h, sub_self]

/-- The projection fixes the vectors orthogonal to the range. -/
theorem orthogonalComplementProjection_eq_self {w : W} (hw : ∀ v, b w (A v) = 0) :
    b.orthogonalComplementProjection A w = w := by
  rw [orthogonalComplementProjection_apply, rangeCoord_eq_zero hw, map_zero, sub_zero]

/-- The projection does not change pairings with vectors orthogonal to the range. -/
theorem apply_orthogonalComplementProjection_of_orthogonal (hb : b.toBilinForm.IsRefl) {u : W}
    (hu : ∀ v, b u (A v) = 0) (w : W) :
    b (b.orthogonalComplementProjection A w) u = b w u := by
  rw [orthogonalComplementProjection_apply, map_sub, sub_apply,
    show b (A _) u = 0 from hb _ _ (hu _), sub_zero]

/-- If `b` is reflexive and its pullback along `A` is strong, the pairing of two vectors is the sum
of the pairings of their parts in the range and of their orthogonal parts. -/
theorem apply_eq_apply_rangeCoord_add_apply_orthogonalComplementProjection
    (hb : b.toBilinForm.IsRefl) (h : ((precomp 𝕜 A).comp (b.comp A)).IsInvertible) (w w' : W) :
    b w w' = b (A (b.rangeCoord A w)) (A (b.rangeCoord A w')) +
      b (b.orthogonalComplementProjection A w) (b.orthogonalComplementProjection A w') := by
  rw [apply_orthogonalComplementProjection_of_orthogonal hb
      (apply_orthogonalComplementProjection_left_eq_zero h w'),
    apply_rangeCoord_left h, orthogonalComplementProjection_apply, map_sub, add_sub_cancel]

end Projection

/-- **The orthogonal decomposition.** If the pullback of a reflexive form `b` along `A` is strong,
the range of `A` and its orthogonal complement for `b` are complementary. -/
theorem isCompl_range_orthogonal (hb : b.toBilinForm.IsRefl)
    (h : ((precomp 𝕜 A).comp (b.comp A)).IsInvertible) :
    IsCompl A.range (b.toBilinForm.orthogonal A.range) := by
  have hker : b.toBilinForm.orthogonal A.range = (precomp 𝕜 A ∘L b).ker :=
    SetLike.ext fun w ↦
      (mem_orthogonal_range_iff hb).trans (mem_ker_precomp_iff (T := A) (f := b w)).symm
  exact hker ▸ (isTopCompl_range_ker_of_isInvertible_comp (P := precomp 𝕜 A ∘L b) h).isCompl

end ContinuousLinearMap
