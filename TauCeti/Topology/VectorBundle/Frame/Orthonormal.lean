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
# Orthonormal frames in the frame bundle

`TauCeti.FrameBundle.isClosed_isometricFrames` shows that the isometric frames form a
closed subset of `TauCeti.FrameBundle` when the fibre norm is continuous
(`TauCeti.ContinuousFiberNorm`).
-/

public section

open Bundle

namespace TauCeti.FrameBundle

/-- For a vector bundle with continuous fibre norm, the frames that are isometries from
`EuclideanSpace 𝕜 (Fin n)` form a closed subset of the general frame bundle. -/
theorem isClosed_isometricFrames {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
    {n : ℕ} {B : Type*} [TopologicalSpace B] {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {E : B → Type*} [∀ x, NormedAddCommGroup (E x)] [∀ x, Module 𝕜 (E x)]
    [∀ x, ContinuousSMul 𝕜 (E x)] [TopologicalSpace (TotalSpace F E)] [FiberBundle F E]
    [VectorBundle 𝕜 F E] [ContinuousFiberNorm F E] :
    IsClosed {v : FrameBundle 𝕜 n F E |
      Isometry ((PiLp.continuousLinearEquiv 2 𝕜 (fun _ : Fin n ↦ 𝕜)).trans v.frameEquiv)} := by
  let e : EuclideanSpace 𝕜 (Fin n) ≃L[𝕜] (Fin n → 𝕜) :=
    PiLp.continuousLinearEquiv 2 𝕜 (fun _ : Fin n ↦ 𝕜)
  have hclosed (u : EuclideanSpace 𝕜 (Fin n)) :
      IsClosed {v : FrameBundle 𝕜 n F E | ‖v.frameEquiv (e u)‖ = ‖u‖} :=
    isClosed_eq
      ((continuous_frameEquiv_apply (𝕜 := 𝕜) (e u)).norm_bundle_of_continuousFiberNorm)
      continuous_const
  have hset : {v : FrameBundle 𝕜 n F E | Isometry (e.trans v.frameEquiv)} =
      ⋂ u : EuclideanSpace 𝕜 (Fin n), {v : FrameBundle 𝕜 n F E | ‖v.frameEquiv (e u)‖ = ‖u‖} := by
    ext v
    simpa only [Set.mem_ofPred_eq, Set.mem_iInter, ContinuousLinearEquiv.trans_apply,
      frameEquiv_apply] using (AddMonoidHomClass.isometry_iff_norm (e.trans v.frameEquiv))
  exact hset ▸ isClosed_iInter hclosed

end TauCeti.FrameBundle
