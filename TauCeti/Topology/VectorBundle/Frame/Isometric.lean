/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Topology.VectorBundle.Frame.Bundle
public import TauCeti.Topology.VectorBundle.Riemannian.Hermitian

/-!
# Isometric frames in the general linear frame bundle

`TauCeti.FrameBundle.isometricFrames` describes the locus underlying the reduction of the frame
bundle to the linear isometry group. For real or complex inner product fibres with their induced
norms, these are the orthonormal frames.

`TauCeti.FrameBundle.isClosed_isometricFrames` shows that this locus is closed:
`TauCeti.ContinuousFiberNorm` makes each norm-equality test continuous in the frame.
-/

public section

open Bundle

namespace TauCeti.FrameBundle

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  {n : ℕ} {B : Type*} [TopologicalSpace B] {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {E : B → Type*} [∀ x, NormedAddCommGroup (E x)] [∀ x, Module 𝕜 (E x)]
  [∀ x, ContinuousSMul 𝕜 (E x)] [TopologicalSpace (TotalSpace F E)] [FiberBundle F E]
  [VectorBundle 𝕜 F E]

variable (𝕜 n F E) in
/-- The frames that are isometries when their domain is given the `EuclideanSpace` norm. -/
def isometricFrames : Set (FrameBundle 𝕜 n F E) :=
  {v | Isometry ((PiLp.continuousLinearEquiv 2 𝕜 (fun _ : Fin n ↦ 𝕜)).trans v.frameEquiv)}

/-- Membership in `isometricFrames` means the frame preserves Euclidean distances. -/
@[simp]
theorem mem_isometricFrames_iff {v : FrameBundle 𝕜 n F E} :
    v ∈ isometricFrames 𝕜 n F E ↔
      Isometry ((PiLp.continuousLinearEquiv 2 𝕜 (fun _ : Fin n ↦ 𝕜)).trans v.frameEquiv) :=
  Iff.rfl

/-- A frame belongs to `isometricFrames` exactly when it preserves every Euclidean vector norm.
This is not a simp rule: `mem_isometricFrames_iff` is the canonical membership simp rule. -/
theorem mem_isometricFrames_iff_norm {v : FrameBundle 𝕜 n F E} :
    v ∈ isometricFrames 𝕜 n F E ↔ ∀ u : EuclideanSpace 𝕜 (Fin n),
      ‖v.frameEquiv (PiLp.continuousLinearEquiv 2 𝕜 (fun _ : Fin n ↦ 𝕜) u)‖ = ‖u‖ :=
  mem_isometricFrames_iff.trans (AddMonoidHomClass.isometry_iff_norm _)

/-- For a vector bundle with continuous fibre norm, the set `isometricFrames` is closed. -/
theorem isClosed_isometricFrames [ContinuousFiberNorm F E] :
    IsClosed (isometricFrames 𝕜 n F E) := by
  let e := PiLp.continuousLinearEquiv 2 𝕜 (fun _ : Fin n ↦ 𝕜)
  have hclosed (u : EuclideanSpace 𝕜 (Fin n)) :
      IsClosed {v : FrameBundle 𝕜 n F E | ‖v.frameEquiv (e u)‖ = ‖u‖} :=
    isClosed_eq ((continuous_frameEquiv_apply (e u)).norm_bundle_of_continuousFiberNorm)
      continuous_const
  have hset : isometricFrames 𝕜 n F E =
      ⋂ u : EuclideanSpace 𝕜 (Fin n), {v : FrameBundle 𝕜 n F E | ‖v.frameEquiv (e u)‖ = ‖u‖} := by
    ext v
    simpa only [Set.mem_iInter, Set.mem_ofPred_eq] using (mem_isometricFrames_iff_norm (v := v))
  exact hset ▸ isClosed_iInter hclosed

end TauCeti.FrameBundle
