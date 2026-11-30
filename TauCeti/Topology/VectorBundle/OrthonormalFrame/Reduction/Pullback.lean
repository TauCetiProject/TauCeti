/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.FiberBundle.Pullback
public import TauCeti.Topology.VectorBundle.OrthonormalFrame.Reduction.Lift

/-!
# Reductions of the orthonormal frame bundle commute with pullback

Let `E → X` be a real vector bundle with fibre inner products, `H` a subgroup of `O(n)` and `S` a
set of orthonormal frames of `E` modelled on `ℝⁿ` forming a locally trivial reduction to `H`, so
that it is a lift of the orthonormal frame bundle (`TauCeti.OrthonormalFrameBundle.reductionLift`).
For a continuous map `f : Y → X`, a frame of the pullback bundle `f *ᵖ E` at `y` is a frame of `E`
at `f y` (`TauCeti.OrthonormalFrameBundle.pullbackLift`). If a locally trivial reduction `S'` of
the frames of `f *ᵖ E` consists of exactly the frames at `y` that lie in `S` as frames of `E` at
`f y`, then the reduction lift of `S'` is the pullback of the reduction lift of `S`
(`TauCeti.OrthonormalFrameBundle.reductionLiftPullbackEquiv`). Over `y`, both principal bundles are
the frames of `S` over `f y`, and the equivalence keeps the frame.

Reductions defined by a fibrewise condition, such as the frames adapted to a section or the
positively oriented frames, pull back in this way: the frames adapted to the pulled-back data are
the pullbacks of the adapted frames. This is how the `Spinᶜ` structure of an oriented plane field
is compared with its pullback.

## Main definitions

* `TauCeti.OrthonormalFrameBundle.reductionLiftPullbackEquiv`: the reduction lift of `S'` is
  equivalent to the pullback of the reduction lift of `S`.

## Main results

* `TauCeti.OrthonormalFrameBundle.frame_reductionLiftPullbackEquiv_toEquiv`,
  `TauCeti.OrthonormalFrameBundle.frame_reductionLiftPullbackEquiv_toEquiv_symm`: the
  equivalence and its inverse keep the frame.
-/

public section

noncomputable section

open Bundle MulOpposite

universe w

namespace TauCeti.OrthonormalFrameBundle

variable {X : Type*} [TopologicalSpace X] {F : Type*} {E : X → Type w}
  [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] {n : ℕ}
  {H : Subgroup (unitary (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)))}
  {S : Set (OrthonormalFrameBundle ℝ F E (EuclideanSpace ℝ (Fin n)))} [SMulMemIff H S]
  (hS : IsLocallyTrivialReduction
    (proj : OrthonormalFrameBundle ℝ F E (EuclideanSpace ℝ (Fin n)) → X) H S)
  {Y : Type*} [TopologicalSpace Y] {K : Type*} [FunLike K Y X] [ContinuousMapClass K Y X]
  (f : K) {S' : Set (OrthonormalFrameBundle ℝ F ((f : Y → X) *ᵖ E) (EuclideanSpace ℝ (Fin n)))}
  [SMulMemIff H S']
  (hS' : IsLocallyTrivialReduction
    (proj : OrthonormalFrameBundle ℝ F ((f : Y → X) *ᵖ E) (EuclideanSpace ℝ (Fin n)) → Y) H S')
  (hSS' : ∀ (y : Y) (φ : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] E (f y)),
    (⟨y, φ⟩ : OrthonormalFrameBundle ℝ F ((f : Y → X) *ᵖ E) (EuclideanSpace ℝ (Fin n))) ∈ S' ↔
      (⟨f y, φ⟩ : OrthonormalFrameBundle ℝ F E (EuclideanSpace ℝ (Fin n))) ∈ S)

/-- The frames of `S'` over `y` are the frames of `S` over `f y`. -/
@[simps apply symm_apply]
private def reductionFiberPullbackEquiv (y : Y) : ReductionFiber S' y ≃ ReductionFiber S (f y) where
  toFun φ := ⟨.ofFrame φ.val.frame, (hSS' _ _).1 φ.property⟩
  invFun φ := ⟨.ofFrame φ.val.frame, (hSS' _ _).2 φ.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- **Reductions of the orthonormal frame bundle commute with pullback.** If a locally trivial
reduction `S'` of the frames of `f *ᵖ E` consists of exactly the frames at `y` which, as frames of
`E` at `f y`, lie in a locally trivial reduction `S` of the frames of `E`, then the reduction
lift of `S'` is equivalent to the pullback along `f` of the reduction lift of `S`. Over `y`, a
frame of `S'` is sent to the same frame, read as a frame of `S` over `f y`. -/
def reductionLiftPullbackEquiv : (reductionLift hS').Equiv ((reductionLift hS).pullback f) where
  toEquiv := reductionFiberPullbackEquiv f hSS'
  continuous_toFun := by
    have h : Continuous fun q : TotalSpace H (ReductionFiber S') ↦
        (⟨q.proj, reductionFiberPullbackEquiv f hSS' q.proj q.snd⟩ :
          TotalSpace H ((f : Y → X) *ᵖ (ReductionFiber S))) := by
      refine Pullback.continuous_iff.2 ⟨FiberBundle.continuous_proj H (reductionLift hS').P, ?_⟩
      -- The lift to the reduction of `S` is the frame of `S'`, read as a frame of `E`.
      have h₁ : Continuous fun q : TotalSpace H (ReductionFiber S') ↦
          (⟨f q.proj, q.snd.val.frame⟩ : OrthonormalFrameBundle ℝ F E (EuclideanSpace ℝ (Fin n))) :=
        continuous_iff.2 fun v ↦ (Pullback.continuous_lift _ _ _).comp
          ((continuous_totalSpaceMk_frame v).comp (reductionLift hS').continuous_toFrame)
      exact ((reductionTotalSpaceHomeomorph H S).symm.continuous.comp
        (h₁.subtype_mk fun q ↦ (hSS' _ _).1 q.snd.property)).congr fun q ↦ by simp
    exact h
  continuous_invFun := by
    -- The frame of `f *ᵖ E` is its base point together with the frame of the reduction of `S`.
    have h : Continuous fun q : TotalSpace H ((f : Y → X) *ᵖ (ReductionFiber S)) ↦
        (⟨q.proj, q.snd.val.frame⟩ : OrthonormalFrameBundle ℝ F ((f : Y → X) *ᵖ E)
          (EuclideanSpace ℝ (Fin n))) :=
      continuous_iff.2 fun v ↦ Pullback.continuous_iff.2 ⟨Pullback.continuous_proj _ _ _,
        ((continuous_totalSpaceMk_frame v).comp (reductionLift hS).continuous_toFrame).comp
          (Pullback.continuous_lift _ _ _)⟩
    -- The fibre `(f *ᵖ ReductionFiber S) y` is a type synonym of `ReductionFiber S (f y)`, which
    -- keeps `simp` from rewriting with `reductionFiberPullbackEquiv_symm_apply`; after `simp` the
    -- two sides are the same frame by definition.
    exact ((reductionTotalSpaceHomeomorph H S').symm.continuous.comp
      (h.subtype_mk fun q ↦ (hSS' _ _).2 q.snd.property)).congr
        fun q ↦ by simp; rfl
  -- Acting by `g` precomposes the frame with `g` on both sides.
  map_smul _ _ _ := rfl
  toFrame_map y φ := OrthonormalFrameLift.toFrame_pullback_mk _ f y _ (reductionLift_toFrame hS _)

/-- The equivalence of `TauCeti.OrthonormalFrameBundle.reductionLiftPullbackEquiv` keeps the
frame. -/
theorem frame_reductionLiftPullbackEquiv_toEquiv {y : Y} (φ : ReductionFiber S' y) :
    ((reductionLiftPullbackEquiv hS f hS' hSS').toEquiv y φ).val.frame = φ.val.frame :=
  (rfl)

/-- The inverse of the equivalence of `TauCeti.OrthonormalFrameBundle.reductionLiftPullbackEquiv`
keeps the frame. -/
theorem frame_reductionLiftPullbackEquiv_toEquiv_symm {y : Y} (φ : ReductionFiber S (f y)) :
    (((reductionLiftPullbackEquiv hS f hS' hSS').toEquiv y).symm φ).val.frame = φ.val.frame :=
  (rfl)

end TauCeti.OrthonormalFrameBundle
