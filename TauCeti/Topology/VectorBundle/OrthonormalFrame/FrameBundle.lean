/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.GeneralLinearGroup.Unitary
public import TauCeti.Topology.FiberBundle.Reduction
public import TauCeti.Topology.VectorBundle.Frame.Isometric
public import TauCeti.Topology.VectorBundle.OrthonormalFrame.Basic
import TauCeti.Algebra.Group.Action.Opposite

/-!
# Orthonormal frames in the general linear frame bundle

Let `E → B` be a vector bundle over `𝕜 = ℝ` or `ℂ` whose fibres carry inner products. An orthonormal
frame `φ : EuclideanSpace 𝕜 (Fin n) ≃ₗᵢ[𝕜] E b` is in particular a frame of `E` at `b`. This gives a
map `TauCeti.OrthonormalFrameBundle.toFrameBundle` from the orthonormal frame bundle, with its
topology of pointwise convergence, to the frame bundle `TauCeti.FrameBundle 𝕜 n F E`, with its
topology of an open subset of the total space of a Hom bundle. It is a homeomorphism onto the set
`TauCeti.FrameBundle.isometricFrames` of the isometric frames
(`TauCeti.OrthonormalFrameBundle.isometricFramesHomeomorph`), and it is equivariant along the
inclusion `TauCeti.unitaryEuclideanToGL` of the unitary group into `GL n 𝕜`.

When the fibre norm is continuous and `F` has dimension `n`, the isometric frames are a closed
reduction of the structure group of the frame bundle from `GL n 𝕜` to the group of unitary
matrices: the image of `toFrameBundle` is closed
(`TauCeti.OrthonormalFrameBundle.isClosedEmbedding_toFrameBundle`), a matrix carries an isometric
frame to an isometric frame exactly when it is unitary
(`TauCeti.FrameBundle.op_smul_mem_isometricFrames_iff`), and the set of isometric frames is locally
trivial (`TauCeti.FrameBundle.isLocallyTrivialReduction_isometricFrames`).

## Main definitions

* `TauCeti.OrthonormalFrameBundle.toFrameBundle`: an orthonormal frame as a frame.
* `TauCeti.OrthonormalFrameBundle.isometricFramesHomeomorph`: the homeomorphism from the orthonormal
  frame bundle onto the set of isometric frames.

## References

* S. Kobayashi, K. Nomizu, *Foundations of Differential Geometry I*, Interscience, 1963,
  Chapter I, §5 (reduction of the structure group and the bundle of orthonormal frames).
-/

public section

noncomputable section

open Bundle MulOpposite Set Topology
open Matrix.GeneralLinearGroup (toContinuousLinearEquiv toContinuousLinearEquiv_apply)
open scoped Matrix Matrix.Norms.Operator

attribute [local instance] NormedAddCommGroup.toSeminormedAddCommGroup

attribute [local instance] Matrix.linftyOpTopologicalSpace

namespace TauCeti

variable {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} {B : Type*} [TopologicalSpace B]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {E : B → Type*} [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace 𝕜 (E x)]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle 𝕜 F E]

namespace OrthonormalFrameBundle

/-- An isometry from `EuclideanSpace 𝕜 (Fin n)`, read in the coordinates of `𝕜ⁿ`, sends `w` to the
image of the vector with coordinates `w`. -/
private theorem euclideanCoord_apply {G : Type*} [NormedAddCommGroup G] [InnerProductSpace 𝕜 G]
    (φ : EuclideanSpace 𝕜 (Fin n) ≃ₗᵢ[𝕜] G) (w : Fin n → 𝕜) :
    ((PiLp.continuousLinearEquiv 2 𝕜 (fun _ : Fin n ↦ 𝕜)).symm.trans
      φ.toContinuousLinearEquiv) w = φ (WithLp.toLp 2 w) := by
  simp

/-- An orthonormal frame modelled on `EuclideanSpace 𝕜 (Fin n)`, as a frame modelled on `𝕜ⁿ`. -/
def toFrameBundle (p : OrthonormalFrameBundle 𝕜 F E (EuclideanSpace 𝕜 (Fin n))) :
    FrameBundle 𝕜 n F E :=
  .mk p.proj ((PiLp.continuousLinearEquiv 2 𝕜 (fun _ : Fin n ↦ 𝕜)).symm.trans
    p.frame.toContinuousLinearEquiv)

/-- The frame of `toFrameBundle p` is the frame of `p` in the coordinates of `𝕜ⁿ`. -/
theorem toFrameBundle_def (p : OrthonormalFrameBundle 𝕜 F E (EuclideanSpace 𝕜 (Fin n))) :
    p.toFrameBundle = .mk p.proj ((PiLp.continuousLinearEquiv 2 𝕜 (fun _ : Fin n ↦ 𝕜)).symm.trans
      p.frame.toContinuousLinearEquiv) :=
  (rfl)

@[simp]
theorem proj_toFrameBundle (p : OrthonormalFrameBundle 𝕜 F E (EuclideanSpace 𝕜 (Fin n))) :
    p.toFrameBundle.proj = p.proj :=
  (rfl)

/-- The frame of `toFrameBundle p` sends `w` to the value of the frame of `p` at the vector with
coordinates `w`. The equation is stated in the total space, since the two sides lie in the fibres
over `p.toFrameBundle.proj` and `p.proj`. -/
theorem totalSpaceMk_frameEquiv_toFrameBundle
    (p : OrthonormalFrameBundle 𝕜 F E (EuclideanSpace 𝕜 (Fin n))) (w : Fin n → 𝕜) :
    TotalSpace.mk' F p.toFrameBundle.proj (p.toFrameBundle.frameEquiv w) =
      TotalSpace.mk' F p.proj (p.frame (WithLp.toLp 2 w)) := by
  rw [toFrameBundle_def, FrameBundle.frameEquiv_mk]
  exact congrArg (TotalSpace.mk' F p.proj) (euclideanCoord_apply p.frame w)

/-- The frame of an orthonormal frame is isometric. This is not a simp rule, since `simp` unfolds
membership in `isometricFrames`. -/
theorem toFrameBundle_mem_isometricFrames
    (p : OrthonormalFrameBundle 𝕜 F E (EuclideanSpace 𝕜 (Fin n))) :
    p.toFrameBundle ∈ FrameBundle.isometricFrames 𝕜 n F E := by
  rw [FrameBundle.mem_isometricFrames_iff_norm, toFrameBundle_def, FrameBundle.frameEquiv_mk]
  exact fun u ↦ (congrArg norm (euclideanCoord_apply p.frame _)).trans <|
    (p.frame.norm_map _).trans <| by rw [PiLp.coe_continuousLinearEquiv, WithLp.toLp_ofLp]

/-- The orthonormal frame of an isometric frame. -/
private def ofIsometricFrame (v : FrameBundle.isometricFrames 𝕜 n F E) :
    OrthonormalFrameBundle 𝕜 F E (EuclideanSpace 𝕜 (Fin n)) where
  proj := v.val.proj
  frame :=
    { toLinearEquiv := ((PiLp.continuousLinearEquiv 2 𝕜 (fun _ : Fin n ↦ 𝕜)).trans
        v.val.frameEquiv).toLinearEquiv
      norm_map' := fun u ↦ by
        simpa using FrameBundle.mem_isometricFrames_iff_norm.1 v.property u }

private theorem frame_ofIsometricFrame_apply (v : FrameBundle.isometricFrames 𝕜 n F E)
    (x : EuclideanSpace 𝕜 (Fin n)) :
    (ofIsometricFrame v).frame x = v.val.frameEquiv x.ofLp :=
  -- Unfolds `ofIsometricFrame`, whose frame is `v.val.frameEquiv` after `WithLp.ofLp`.
  rfl

/-- An isometric frame is the frame of its orthonormal frame. -/
private theorem toFrameBundle_ofIsometricFrame (v : FrameBundle.isometricFrames 𝕜 n F E) :
    (ofIsometricFrame v).toFrameBundle = v.val :=
  (congrArg (FrameBundle.mk v.val.proj) <| ContinuousLinearEquiv.ext <| funext fun w ↦
    (euclideanCoord_apply _ w).trans (frame_ofIsometricFrame_apply v _)).trans v.val.mk_frameEquiv

/-- An orthonormal frame is determined by its frame. -/
theorem toFrameBundle_injective :
    Function.Injective (toFrameBundle : OrthonormalFrameBundle 𝕜 F E (EuclideanSpace 𝕜 (Fin n)) →
      FrameBundle 𝕜 n F E) := by
  rintro ⟨b, φ⟩ ⟨b', ψ⟩ h
  obtain rfl : b = b' := congrArg FrameBundle.proj h
  rw [toFrameBundle_def, toFrameBundle_def, FrameBundle.mk_inj] at h
  exact mk_eq_mk_iff.2 <| LinearIsometryEquiv.ext fun w ↦ by
    simpa using DFunLike.congr_fun h w.ofLp

/-- **Orthonormal frames are the isometric frames.** The map from orthonormal frames to frames is a
homeomorphism from the orthonormal frame bundle, with its topology of pointwise convergence, onto
the subspace of isometric frames in the frame bundle. -/
def isometricFramesHomeomorph :
    OrthonormalFrameBundle 𝕜 F E (EuclideanSpace 𝕜 (Fin n)) ≃ₜ
      FrameBundle.isometricFrames 𝕜 n F E where
  toFun p := ⟨p.toFrameBundle, p.toFrameBundle_mem_isometricFrames⟩
  invFun := ofIsometricFrame
  left_inv _ := toFrameBundle_injective (toFrameBundle_ofIsometricFrame _)
  right_inv v := Subtype.ext (toFrameBundle_ofIsometricFrame v)
  continuous_toFun := Continuous.subtype_mk (FrameBundle.continuous_iff.2 fun w ↦
    (continuous_totalSpaceMk_frame (WithLp.toLp 2 w)).congr fun _ ↦
      (totalSpaceMk_frameEquiv_toFrameBundle _ w).symm) _
  continuous_invFun := continuous_iff.2 fun x ↦
    ((FrameBundle.continuous_frameEquiv_apply x.ofLp).comp continuous_subtypeVal).congr fun v ↦
      congrArg (TotalSpace.mk' F v.val.proj) (frame_ofIsometricFrame_apply v x).symm

@[simp]
theorem coe_isometricFramesHomeomorph_apply
    (p : OrthonormalFrameBundle 𝕜 F E (EuclideanSpace 𝕜 (Fin n))) :
    (isometricFramesHomeomorph p : FrameBundle 𝕜 n F E) = p.toFrameBundle :=
  (rfl)

@[simp]
theorem toFrameBundle_isometricFramesHomeomorph_symm (v : FrameBundle.isometricFrames 𝕜 n F E) :
    (isometricFramesHomeomorph.symm v).toFrameBundle = v :=
  congrArg Subtype.val (isometricFramesHomeomorph.apply_symm_apply v)

/-- The orthonormal frame of an isometric frame has the same base point. -/
@[simp]
theorem proj_isometricFramesHomeomorph_symm (v : FrameBundle.isometricFrames 𝕜 n F E) :
    (isometricFramesHomeomorph.symm v).proj = v.val.proj :=
  (rfl)

/-- The orthonormal frame of an isometric frame `v` sends `x` to the value of `v` at the coordinates
of `x`. -/
theorem totalSpaceMk_frame_isometricFramesHomeomorph_symm (v : FrameBundle.isometricFrames 𝕜 n F E)
    (x : EuclideanSpace 𝕜 (Fin n)) :
    TotalSpace.mk' F (isometricFramesHomeomorph.symm v).proj
        ((isometricFramesHomeomorph.symm v).frame x) =
      TotalSpace.mk' F v.val.proj (v.val.frameEquiv x.ofLp) := by
  have h := totalSpaceMk_frameEquiv_toFrameBundle (isometricFramesHomeomorph.symm v) x.ofLp
  rw [toFrameBundle_isometricFramesHomeomorph_symm, WithLp.toLp_ofLp] at h
  exact h.symm

/-- The frames of the orthonormal frames are the isometric frames. -/
theorem range_toFrameBundle :
    range (toFrameBundle : OrthonormalFrameBundle 𝕜 F E (EuclideanSpace 𝕜 (Fin n)) →
      FrameBundle 𝕜 n F E) = FrameBundle.isometricFrames 𝕜 n F E :=
  Subset.antisymm (range_subset_iff.2 toFrameBundle_mem_isometricFrames) fun v hv ↦
    ⟨_, toFrameBundle_isometricFramesHomeomorph_symm ⟨v, hv⟩⟩

/-- The orthonormal frame bundle is embedded in the frame bundle. -/
theorem isEmbedding_toFrameBundle :
    IsEmbedding (toFrameBundle : OrthonormalFrameBundle 𝕜 F E (EuclideanSpace 𝕜 (Fin n)) →
      FrameBundle 𝕜 n F E) :=
  IsEmbedding.subtypeVal.comp
    (isometricFramesHomeomorph (𝕜 := 𝕜) (n := n) (F := F) (E := E)).isEmbedding

/-- **The orthonormal frame bundle is closed in the frame bundle**, for a continuous fibre norm. -/
theorem isClosedEmbedding_toFrameBundle [ContinuousFiberNorm F E] :
    IsClosedEmbedding (toFrameBundle : OrthonormalFrameBundle 𝕜 F E (EuclideanSpace 𝕜 (Fin n)) →
      FrameBundle 𝕜 n F E) :=
  ⟨isEmbedding_toFrameBundle, by
    rw [range_toFrameBundle]
    exact FrameBundle.isClosed_isometricFrames⟩

/-- The map from orthonormal frames to frames is equivariant along the inclusion of the unitary
group into the general linear group. -/
@[simp]
theorem toFrameBundle_op_smul
    (u : unitary (EuclideanSpace 𝕜 (Fin n) →L[𝕜] EuclideanSpace 𝕜 (Fin n)))
    (p : OrthonormalFrameBundle 𝕜 F E (EuclideanSpace 𝕜 (Fin n))) :
    (op u • p).toFrameBundle = op (unitaryEuclideanToGL (Fin n) 𝕜 u) • p.toFrameBundle := by
  rw [toFrameBundle_def p, FrameBundle.smul_mk, toFrameBundle_def]
  refine congrArg (FrameBundle.mk p.proj) (ContinuousLinearEquiv.ext <| funext fun w ↦ ?_)
  simp only [ContinuousLinearEquiv.trans_apply, toContinuousLinearEquiv_apply, unop_op,
    unitaryEuclideanToGL_mulVec]
  -- `op u • p` lies over the base point of `p`, so both sides are in the fibre over `p.proj`.
  exact (euclideanCoord_apply (op u • p).frame w).trans <| (frame_smul_apply _ _ _).trans
    (euclideanCoord_apply p.frame _).symm

end OrthonormalFrameBundle

namespace FrameBundle

open OrthonormalFrameBundle (isometricFramesHomeomorph range_toFrameBundle toFrameBundle_injective
  toFrameBundle_isometricFramesHomeomorph_symm toFrameBundle_op_smul)

/-- **A matrix carries an isometric frame to an isometric frame exactly when it is unitary.** -/
theorem op_smul_mem_isometricFrames_iff {v : FrameBundle 𝕜 n F E}
    (hv : v ∈ isometricFrames 𝕜 n F E) (g : GL (Fin n) 𝕜) :
    op g • v ∈ isometricFrames 𝕜 n F E ↔ g ∈ unitarySubgroup (GL (Fin n) 𝕜) := by
  rw [← range_unitaryEuclideanToGL]
  rw [← range_toFrameBundle] at hv ⊢
  obtain ⟨p, rfl⟩ := hv
  refine ⟨?_, ?_⟩
  · rintro ⟨q, hq⟩
    -- The orthonormal frames `p` and `q` differ by a unitary operator, whose matrix is `g`.
    obtain ⟨u, rfl⟩ := OrthonormalFrameBundle.exists_smul_eq_iff.2
      (congrArg FrameBundle.proj hq).symm
    exact ⟨u, op_smul_eq_op_smul_iff.1 <| (toFrameBundle_op_smul u p).symm.trans hq⟩
  · rintro ⟨u, rfl⟩
    exact ⟨op u • p, toFrameBundle_op_smul u p⟩

/-- **The isometric frames reduce the structure group of the frame bundle to the unitary group.**
For a continuous fibre norm and a model fibre of dimension `n`, the set of isometric frames is
locally trivial over `B`, with fibre the group of unitary matrices and equivariantly for its right
action. -/
theorem isLocallyTrivialReduction_isometricFrames [ContinuousFiberNorm F E]
    [FiniteDimensional 𝕜 F] (h : Module.finrank 𝕜 F = n) :
    IsLocallyTrivialReduction (proj : FrameBundle 𝕜 n F E → B) (unitarySubgroup (GL (Fin n) 𝕜))
      (isometricFrames 𝕜 n F E) := by
  refine isLocallyTrivialReduction_iff.2 fun b ↦ ?_
  obtain ⟨t, hbt, ht⟩ := OrthonormalFrameBundle.exists_trivialization (𝕜 := 𝕜)
    (V := EuclideanSpace 𝕜 (Fin n)) (E := E) (F := F) (by simpa using h.symm) b
  -- The inclusion of the unitary group in `GL n 𝕜`, as a homeomorphism onto the unitary matrices.
  let j : unitary (EuclideanSpace 𝕜 (Fin n) →L[𝕜] EuclideanSpace 𝕜 (Fin n)) ≃ₜ
      unitarySubgroup (GL (Fin n) 𝕜) :=
    isClosedEmbedding_unitaryEuclideanToGL.isEmbedding.toHomeomorph.trans
      (.setCongr (congrArg SetLike.coe range_unitaryEuclideanToGL))
  have hj (u) : (j u : GL (Fin n) 𝕜) = unitaryEuclideanToGL (Fin n) 𝕜 u := rfl
  have hj_mul (u w) : j (u * w) = j u * j w :=
    Subtype.ext <| by simp only [hj, map_mul, Subgroup.coe_mul]
  -- Transport the equivariant trivialization `t` of the orthonormal frame bundle.
  refine ⟨(t.compHomeomorphOfEq isometricFramesHomeomorph.symm fun v ↦ by simp).transFiberHomeomorph
    j, by simpa using hbt, fun g v hgv _ ↦ ?_⟩
  obtain ⟨u, rfl⟩ := j.surjective g
  have hv : isometricFramesHomeomorph.symm ⟨_, hgv⟩ = op u • isometricFramesHomeomorph.symm v :=
    toFrameBundle_injective <| by
      rw [toFrameBundle_op_smul, toFrameBundle_isometricFramesHomeomorph_symm,
        toFrameBundle_isometricFramesHomeomorph_symm]
      exact congrArg (op · • v.val) (hj u)
  simp [hv, ht, hj_mul]

end FrameBundle

end TauCeti
