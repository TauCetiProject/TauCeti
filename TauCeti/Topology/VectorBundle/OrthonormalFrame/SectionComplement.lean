/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Euclidean.LastCoordinate
public import TauCeti.Topology.VectorBundle.OrthonormalFrame.UnitSection
public import TauCeti.Topology.VectorBundle.Riemannian.IsometricEmbedding

/-!
# Orthonormal frames of the complement of a unit section

Let `E` and `W` be real vector bundles with fibre inner products over the same base, `σ` a section
of `E` and `ι x : W x → E x` fibrewise linear isometries whose ranges are orthogonal to `σ`, with
`W` of rank `n`. An orthonormal frame `φ : ℝⁿ⁺¹ ≃ E x` sending the last coordinate vector to `σ x`
(a frame of `TauCeti.OrthonormalFrameBundle.sectionFrames`) restricts to the orthonormal frame
`ℝⁿ ≃ W x` of `W`, `TauCeti.OrthonormalFrameBundle.complementFrame`, characterized by
`ι (ψ v) = φ (v, 0)` (`TauCeti.OrthonormalFrameBundle.complementFrame_frame_toLp`). Its inverse
sends `w` to the first `n` coordinates of `ι w` in the frame `φ`; the last coordinate of `ι w` is
`⟪σ x, ι w⟫ = 0`, so this is an isometry, and it is onto `ℝⁿ` since `W x` has dimension `n`.

For `E = W ⊕ ℝ` with the unit section of the trivial summand, as for the tangent bundle of a
manifold along its boundary with the outward normal, this reads off the frames of the boundary from
the frames of the manifold adapted to the normal.

When `ι` is continuous on total spaces, the restricted frames depend continuously on the adapted
frame (`TauCeti.OrthonormalFrameBundle.continuous_complementFrame`): `ι` is an embedding of total
spaces (`TauCeti.isEmbedding_totalSpaceMk_linearIsometry`), and `ι (ψ v) = φ (v, 0)` is continuous
in `φ`.

## Main definitions

* `TauCeti.OrthonormalFrameBundle.complementFrame`: the orthonormal frame of `W` restricted from a
  frame of `E` adapted to `σ`.

## Main results

* `TauCeti.OrthonormalFrameBundle.complementFrame_frame_toLp`: `ι (ψ v) = φ (v, 0)`.
* `TauCeti.OrthonormalFrameBundle.continuous_complementFrame`: the restricted frame depends
  continuously on the adapted frame.

## References

* H. B. Lawson, M.-L. Michelsohn, *Spin Geometry*, Princeton University Press, 1989, Chapter II,
  §2 (restriction of Spin structures to hypersurfaces).
-/

public section

noncomputable section

open Bundle Module
open scoped RealInnerProductSpace

namespace TauCeti.OrthonormalFrameBundle

variable {B : Type*} {F : Type*} {E : B → Type*} [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℝ (E x)] {F' : Type*} {W : B → Type*}
  [∀ x, NormedAddCommGroup (W x)] [∀ x, InnerProductSpace ℝ (W x)] {n : ℕ}
  {σ : ∀ x, E x} {ι : ∀ x, W x →ₗᵢ[ℝ] E x}

section Frame

variable (ι) in
/-- The first `n` coordinates, in the frame `p` of `E` modelled on `ℝⁿ⁺¹`, of the image under `ι`
of a vector of `W`. -/
def complementCoord (p : OrthonormalFrameBundle ℝ F E (EuclideanSpace ℝ (Fin (n + 1)))) :
    W p.proj →ₗ[ℝ] EuclideanSpace ℝ (Fin n) where
  toFun w := WithLp.toLp 2 fun i ↦ p.frame.symm (ι p.proj w) i.castSucc
  map_add' _ _ := by
    ext
    simp
  map_smul' _ _ := by
    ext
    simp

@[simp]
theorem complementCoord_apply (p : OrthonormalFrameBundle ℝ F E (EuclideanSpace ℝ (Fin (n + 1))))
    (w : W p.proj) (i : Fin n) :
    complementCoord ι p w i = p.frame.symm (ι p.proj w) i.castSucc :=
  (rfl)

variable (hισ : ∀ x w, ⟪ι x w, σ x⟫ = 0)
  {p : OrthonormalFrameBundle ℝ F E (EuclideanSpace ℝ (Fin (n + 1)))}
  (hp : p ∈ sectionFrames F σ (WithLp.toLp 2 (Pi.single (Fin.last n) 1)))

include hισ hp in
/-- In a frame adapted to `σ`, the last coordinate of `ι w` is `⟪σ, ι w⟫ = 0`. -/
theorem frame_symm_apply_last (w : W p.proj) :
    p.frame.symm (ι p.proj w) (Fin.last n) = 0 := by
  have h := p.frame.inner_map_eq_flip (EuclideanSpace.single (Fin.last n) (1 : ℝ)) (ι p.proj w)
  rw [EuclideanSpace.inner_single_left, map_one, one_mul] at h
  rw [← h, real_inner_comm, ← hισ p.proj w]
  exact congrArg (inner ℝ (ι p.proj w)) (mem_sectionFrames_iff.1 hp)

include hισ hp in
/-- In a frame adapted to `σ`, `ι w` has coordinates `(complementCoord ι p w, 0)`. -/
theorem toLp_snoc_complementCoord (w : W p.proj) :
    WithLp.toLp 2 (Fin.snoc (α := fun _ ↦ ℝ) (complementCoord ι p w).ofLp 0) =
      p.frame.symm (ι p.proj w) := by
  ext i
  induction i using Fin.lastCases with
  | last => simp [frame_symm_apply_last hισ hp]
  | cast i => simp

/-- The vector of `ℝⁿ⁺¹` with first coordinates `v` and last coordinate `0` has the norm of `v`. -/
private theorem norm_toLp_snoc_zero (v : EuclideanSpace ℝ (Fin n)) :
    ‖WithLp.toLp 2 (Fin.snoc (α := fun _ ↦ ℝ) v.ofLp 0)‖ = ‖v‖ := by
  have h : EuclideanSpace.snocLinearIsometryEquiv n (WithLp.toLp 2 ((0 : ℝ), v)) =
      WithLp.toLp 2 (Fin.snoc (α := fun _ ↦ ℝ) v.ofLp 0) := by
    ext i
    induction i using Fin.lastCases <;> simp
  rw [← h, LinearIsometryEquiv.norm_map, WithLp.prod_norm_eq_of_L2]
  simp

include hισ hp in
/-- In a frame adapted to `σ`, the coordinates of `ι w` other than the last have the norm of
`w`. -/
theorem norm_complementCoord (w : W p.proj) : ‖complementCoord ι p w‖ = ‖w‖ := by
  rw [← norm_toLp_snoc_zero, toLp_snoc_complementCoord hισ hp, LinearIsometryEquiv.norm_map,
    LinearIsometry.norm_map]

variable (hW : ∀ x, finrank ℝ (W x) = n) [NeZero n]

variable (F') in
/-- **The frame of the complement of a unit section.** An orthonormal frame `φ : ℝⁿ⁺¹ ≃ E x`
sending the last coordinate vector to `σ x` restricts to the orthonormal frame `ψ : ℝⁿ ≃ W x` with
`ι (ψ v) = φ (v, 0)` (`TauCeti.OrthonormalFrameBundle.complementFrame_frame_toLp`): the inverse of
the isometry `w ↦` (first `n` coordinates of `ι w` in `φ`). -/
@[expose] def complementFrame : OrthonormalFrameBundle ℝ F' W (EuclideanSpace ℝ (Fin n)) :=
  haveI : FiniteDimensional ℝ (W p.proj) :=
    Module.finite_of_finrank_pos ((hW p.proj).symm ▸ NeZero.pos n)
  ⟨p.proj, (LinearIsometry.toLinearIsometryEquiv
    ⟨complementCoord ι p, norm_complementCoord hισ hp⟩
    (by rw [hW, finrank_euclideanSpace_fin])).symm⟩

/-- The restricted frame lies over the same point of the base. -/
@[simp]
theorem proj_complementFrame : (complementFrame F' hισ hp hW).proj = p.proj :=
  (rfl)

/-- **The restricted frame sends `v` to `φ (v, 0)`**, read in `E` through `ι`. -/
theorem complementFrame_frame_toLp (v : Fin n → ℝ) :
    ι p.proj ((complementFrame F' hισ hp hW).frame (WithLp.toLp 2 v)) =
      p.frame (WithLp.toLp 2 (Fin.snoc (α := fun _ ↦ ℝ) v 0)) := by
  set w : W p.proj := (complementFrame F' hισ hp hW).frame (WithLp.toLp 2 v)
  have : FiniteDimensional ℝ (W p.proj) :=
    Module.finite_of_finrank_pos ((hW p.proj).symm ▸ NeZero.pos n)
  have hw : complementCoord ι p w = WithLp.toLp 2 v :=
    LinearIsometryEquiv.apply_symm_apply (LinearIsometry.toLinearIsometryEquiv
      ⟨complementCoord ι p, norm_complementCoord hισ hp⟩ _) _
  rw [← p.frame.symm_apply_eq, ← toLp_snoc_complementCoord hισ hp, hw]

end Frame

section Continuity

variable [TopologicalSpace B] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E]
  [ContinuousFiberNorm F E] [NormedAddCommGroup F'] [NormedSpace ℝ F'] [FiniteDimensional ℝ F']
  [TopologicalSpace (TotalSpace F' W)] [FiberBundle F' W] [VectorBundle ℝ F' W] [NeZero n]
  (hισ : ∀ x w, ⟪ι x w, σ x⟫ = 0) (hW : ∀ x, finrank ℝ (W x) = n)

/-- **The restricted frames depend continuously on the adapted frames**, for fibrewise linear
isometries `ι` continuous on total spaces: by `ι (ψ v) = φ (v, 0)`, since `ι` is an embedding of
total spaces (`TauCeti.isEmbedding_totalSpaceMk_linearIsometry`). -/
theorem continuous_complementFrame
    (hι : Continuous fun v : TotalSpace F' W ↦ (⟨v.proj, ι v.proj v.snd⟩ : TotalSpace F E)) :
    Continuous fun p : sectionFrames F σ (WithLp.toLp 2 (Pi.single (Fin.last n) 1)) ↦
      complementFrame F' hισ p.property hW := by
  refine continuous_iff.2 fun v ↦
    (isEmbedding_totalSpaceMk_linearIsometry hι).isInducing.continuous_iff.2 ?_
  refine ((continuous_totalSpaceMk_frame
    (WithLp.toLp 2 (Fin.snoc (α := fun _ ↦ ℝ) v.ofLp 0))).comp continuous_subtypeVal).congr
      fun p ↦ ?_
  exact (congrArg (TotalSpace.mk' F p.val.proj)
    (complementFrame_frame_toLp hισ p.property hW v.ofLp)).symm

end Continuity

end TauCeti.OrthonormalFrameBundle
