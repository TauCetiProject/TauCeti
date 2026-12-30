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
import Mathlib.Topology.Algebra.Group.Units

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

/-- The frame of an orthonormal frame is isometric. This is not a simp rule, since `simp` unfolds
membership in `isometricFrames`. -/
theorem toFrameBundle_mem_isometricFrames
    (p : OrthonormalFrameBundle 𝕜 F E (EuclideanSpace 𝕜 (Fin n))) :
    p.toFrameBundle ∈ FrameBundle.isometricFrames 𝕜 n F E := by
  rw [FrameBundle.mem_isometricFrames_iff_norm, toFrameBundle_def, FrameBundle.frameEquiv_mk]
  -- The two changes between `EuclideanSpace 𝕜 (Fin n)` and `𝕜ⁿ` cancel by definition.
  exact p.frame.norm_map

/-- The orthonormal frame of an isometric frame. -/
private def ofIsometricFrame (v : FrameBundle.isometricFrames 𝕜 n F E) :
    OrthonormalFrameBundle 𝕜 F E (EuclideanSpace 𝕜 (Fin n)) where
  proj := v.val.proj
  frame :=
    { toLinearEquiv := ((PiLp.continuousLinearEquiv 2 𝕜 (fun _ : Fin n ↦ 𝕜)).trans
        v.val.frameEquiv).toLinearEquiv
      norm_map' := FrameBundle.mem_isometricFrames_iff_norm.1 v.property }

/-- An isometric frame is the frame of its orthonormal frame. -/
private theorem toFrameBundle_ofIsometricFrame (v : FrameBundle.isometricFrames 𝕜 n F E) :
    (ofIsometricFrame v).toFrameBundle = v.val :=
  (congrArg (FrameBundle.mk v.val.proj) (ContinuousLinearEquiv.ext rfl)).trans
    v.val.mk_frameEquiv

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
  left_inv p := toFrameBundle_injective (toFrameBundle_ofIsometricFrame _)
  right_inv v := Subtype.ext (toFrameBundle_ofIsometricFrame v)
  continuous_toFun := Continuous.subtype_mk (FrameBundle.continuous_iff.2 fun w ↦
    (continuous_totalSpaceMk_frame (WithLp.toLp 2 w)).congr fun p ↦ by
      rw [toFrameBundle_def, FrameBundle.frameEquiv_mk]
      -- Both sides are the frame of `p` at the vector with coordinates `w`.
      rfl) _
  continuous_invFun := continuous_iff.2 fun w ↦
    (FrameBundle.continuous_frameEquiv_apply w.ofLp).comp continuous_subtypeVal

@[simp]
theorem coe_isometricFramesHomeomorph_apply
    (p : OrthonormalFrameBundle 𝕜 F E (EuclideanSpace 𝕜 (Fin n))) :
    (isometricFramesHomeomorph p : FrameBundle 𝕜 n F E) = p.toFrameBundle :=
  (rfl)

@[simp]
theorem toFrameBundle_isometricFramesHomeomorph_symm (v : FrameBundle.isometricFrames 𝕜 n F E) :
    (isometricFramesHomeomorph.symm v).toFrameBundle = v :=
  congrArg Subtype.val (isometricFramesHomeomorph.apply_symm_apply v)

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
  -- Both sides are the frame of `p` at the vector `u w`.
  rfl

end OrthonormalFrameBundle

namespace FrameBundle

open OrthonormalFrameBundle (toFrameBundle toFrameBundle_op_smul range_toFrameBundle)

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
    exact ⟨u, op_injective <| smul_left_inj.1 <| (toFrameBundle_op_smul u p).symm.trans hq⟩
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
  let σ : F ≃L[𝕜] (Fin n → 𝕜) := ContinuousLinearEquiv.ofFinrankEq (by simpa using h)
  let e := trivializationAt F E b
  have he : (e.frameBundle σ).baseSet = e.baseSet := e.baseSet_frameBundle σ
  obtain ⟨t, hbt, -⟩ := OrthonormalFrameBundle.exists_trivialization (𝕜 := 𝕜)
    (V := EuclideanSpace 𝕜 (Fin n)) (E := E) (F := F) (by simpa using h.symm) b
  -- A continuous local section of the isometric frames.
  let τ (y : B) : FrameBundle 𝕜 n F E := (t.toOpenPartialHomeomorph.symm (y, 1)).toFrameBundle
  have hτ : ContinuousOn τ t.baseSet :=
    OrthonormalFrameBundle.isEmbedding_toFrameBundle.continuous.comp_continuousOn <|
      t.toOpenPartialHomeomorph.continuousOn_symm.comp
        (continuous_id.prodMk continuous_const).continuousOn fun y hy ↦ t.mem_target.2 hy
  have hproj {y : B} (hy : y ∈ t.baseSet) : (τ y).proj = y := t.proj_symm_apply' hy
  have hτe : MapsTo τ (e.baseSet ∩ t.baseSet) (FrameBundle.proj ⁻¹' e.baseSet) := fun y hy ↦ by
    rw [mem_preimage, hproj hy.2]
    exact hy.1
  have hU : b ∈ e.baseSet ∩ t.baseSet := ⟨mem_baseSet_trivializationAt F E b, hbt⟩
  obtain ⟨s, hs, hsmul⟩ := (e.frameBundle σ).exists_trivialization_of_continuousOn_symm_mem
    (H := unitarySubgroup (GL (Fin n) 𝕜)) (S := isometricFrames 𝕜 n F E)
    (c := fun y ↦ e.unitIn σ (τ y)) (fun _ _ ↦ proj_smul _ _)
    (fun g _ hv ↦ e.frameBundle_smul σ (he ▸ hv) g)
    (fun _ hv g ↦ op_smul_mem_isometricFrames_iff hv g)
    (he ▸ inter_subset_left : e.baseSet ∩ t.baseSet ⊆ _)
    (fun y hy ↦ by
      have := e.smul_frameAt σ (hτe hy)
      rw [hproj hy.2] at this
      rw [Trivialization.frameBundle_symm_apply, this]
      exact OrthonormalFrameBundle.toFrameBundle_mem_isometricFrames _)
    (e.open_baseSet.inter t.open_baseSet)
    ((e.continuousOn_unitIn σ).comp (hτ.mono inter_subset_right)
      hτe) hU
  exact ⟨s, hs ▸ hU, fun g p hgp hp ↦ hsmul g p hgp (hs ▸ hp)⟩

end FrameBundle

end TauCeti
