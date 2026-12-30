/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.OrthogonalLast
public import TauCeti.Topology.VectorBundle.OrthonormalFrame.UnitSection

/-!
# Restricting orthonormal frames to the orthogonal complement of a unit section

Let `E` and `E'` be real vector bundles with fibre inner products over the same base `X`, let `σ`
be a section of `E'`, and let `ι x : E x ≃ (ℝ ∙ σ x)ᗮ` be fibrewise linear isometries onto the
orthogonal complements of `σ`. So `E' = ι E ⊕ ℝ σ` when `σ` has unit length, as for the restriction
`TM|_{∂M} = T∂M ⊕ ℝ ν` of the tangent bundle of a Riemannian manifold to its boundary, with `ν` a
unit normal.

An orthonormal frame `φ : ℝⁿ⁺¹ ≃ E' x` sending the last coordinate vector `eₙ` to `σ x` (a frame
adapted to `σ`, `TauCeti.OrthonormalFrameBundle.sectionFrames`) then **restricts** to the
orthonormal frame `ℝⁿ ≃ E x`, `v ↦ ι⁻¹ (φ (v, 0))`
(`TauCeti.OrthonormalFrameBundle.restrict`, built from `LinearIsometryEquiv.orthogonalLast`): `φ`
carries the orthogonal complement `ℝⁿ` of `eₙ` onto the orthogonal complement of `σ x`. When `ι`
identifies the total space of `E` with a subspace of the total space of `E'`, restriction is
continuous for the topologies of pointwise convergence of frames
(`TauCeti.OrthonormalFrameBundle.continuous_restrict`). This is the frame-level step of restricting
a `Spinᶜ` structure on `E'` to one on `E`
(`TauCeti.SpinCStructure.restrict`, in `TauCeti.Topology.VectorBundle.SpinStructure.Restriction`).

## Main definitions

* `TauCeti.OrthonormalFrameBundle.restrict`: the frame `v ↦ ι⁻¹ (φ (v, 0))` of `E` restricting a
  frame `φ` of `E'` adapted to `σ`.

## Main results

* `TauCeti.OrthonormalFrameBundle.coe_apply_frame_restrict`,
  `TauCeti.OrthonormalFrameBundle.coe_apply_frame_restrict_mk`: `ι` sends the restricted frame,
  applied to `v`, to `φ (v, 0)`.
* `TauCeti.OrthonormalFrameBundle.continuous_restrict`: restriction is continuous.

## References

* H. B. Lawson, M.-L. Michelsohn, *Spin Geometry*, Princeton University Press, 1989, Chapter II,
  §2 (restriction of Spin structures to hypersurfaces).
-/

public section

noncomputable section

open Bundle

namespace TauCeti.OrthonormalFrameBundle

variable {X : Type*} {F : Type*} {E : X → Type*} [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℝ (E x)] {F' : Type*} {E' : X → Type*}
  [∀ x, NormedAddCommGroup (E' x)] [∀ x, InnerProductSpace ℝ (E' x)] {n : ℕ} {σ : ∀ x, E' x}
  (ι : ∀ x, E x ≃ₗᵢ[ℝ] (ℝ ∙ σ x)ᗮ)

/-- **The restriction of an adapted orthonormal frame.** For fibrewise linear isometries
`ι x : E x ≃ (ℝ ∙ σ x)ᗮ`, an orthonormal frame `φ : ℝⁿ⁺¹ ≃ E' x` sending the last coordinate
vector to `σ x` restricts to the orthonormal frame `v ↦ ι⁻¹ (φ (v, 0))` of `E x`
(`TauCeti.OrthonormalFrameBundle.coe_apply_frame_restrict`). -/
@[expose] def restrict (p : sectionFrames F' σ (EuclideanSpace.single (Fin.last n) (1 : ℝ))) :
    OrthonormalFrameBundle ℝ F E (EuclideanSpace ℝ (Fin n)) :=
  ⟨p.val.proj,
    (p.val.frame.orthogonalLast.trans
      (LinearIsometryEquiv.ofEq _ _ (by rw [mem_sectionFrames_iff.1 p.property]))).trans
      (ι p.val.proj).symm⟩

/-- The restriction of a frame over `x` is a frame over `x`. -/
@[simp]
theorem proj_restrict (p : sectionFrames F' σ (EuclideanSpace.single (Fin.last n) (1 : ℝ))) :
    (restrict (F := F) ι p).proj = p.val.proj :=
  (rfl)

/-- **The restricted frame** sends `v ∈ ℝⁿ` to the vector of `E` that `ι` identifies with
`φ (v, 0)`, where `φ` is the adapted frame. -/
@[simp]
theorem coe_apply_frame_restrict
    (p : sectionFrames F' σ (EuclideanSpace.single (Fin.last n) (1 : ℝ)))
    (v : EuclideanSpace ℝ (Fin n)) :
    ((ι p.val.proj ((restrict (F := F) ι p).frame v) : (ℝ ∙ σ p.val.proj)ᗮ) : E' p.val.proj) =
      p.val.frame (WithLp.toLp 2 (Fin.snoc (WithLp.ofLp v) 0)) := by
  -- The restricted frame is `ι⁻¹ ∘ φ.orthogonalLast`, read in `(ℝ ∙ σ x)ᗮ`.
  exact (congrArg Subtype.val ((ι p.val.proj).apply_symm_apply _)).trans
    (p.val.frame.coe_orthogonalLast_apply v)

/-- **The restricted frame** of an adapted frame `φ` over `x` sends `v ∈ ℝⁿ` to the vector of `E x`
that `ι x` identifies with `φ (v, 0)`. -/
@[simp]
theorem coe_apply_frame_restrict_mk {x : X} (φ : EuclideanSpace ℝ (Fin (n + 1)) ≃ₗᵢ[ℝ] E' x)
    (hφ : (⟨x, φ⟩ : OrthonormalFrameBundle ℝ F' E' _) ∈
      sectionFrames F' σ (EuclideanSpace.single (Fin.last n) (1 : ℝ)))
    (v : EuclideanSpace ℝ (Fin n)) :
    ((ι x ((restrict (F := F) ι ⟨⟨x, φ⟩, hφ⟩).frame v) : (ℝ ∙ σ x)ᗮ) : E' x) =
      φ (WithLp.toLp 2 (Fin.snoc (WithLp.ofLp v) 0)) :=
  coe_apply_frame_restrict ι ⟨⟨x, φ⟩, hφ⟩ v

variable [TopologicalSpace (TotalSpace F E)] [TopologicalSpace (TotalSpace F' E')]

/-- **Restriction of frames is continuous** for the topologies of pointwise convergence of frames,
when `ι` identifies the total space of `E` with a subspace of the total space of `E'`, as the
inclusion of a subbundle does (`TauCeti.isEmbedding_totalSpace_subbundle`). -/
theorem continuous_restrict
    (hι : Topology.IsInducing fun v : TotalSpace F E ↦
      (⟨v.proj, ι v.proj v.snd⟩ : TotalSpace F' E')) :
    Continuous (restrict (F := F) (F' := F') (n := n) ι) := by
  refine continuous_iff.2 fun v ↦ hι.continuous_iff.2 ?_
  refine ((continuous_totalSpaceMk_frame (WithLp.toLp 2 (Fin.snoc (WithLp.ofLp v) 0))).comp
    continuous_subtypeVal).congr fun p ↦ ?_
  -- Both sides lie over the base point of `p`, where `ι` of the restricted frame applied to `v`
  -- is the adapted frame applied to `(v, 0)`.
  exact congrArg (TotalSpace.mk' F' _) (coe_apply_frame_restrict ι p v).symm

end TauCeti.OrthonormalFrameBundle
