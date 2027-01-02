/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Instances.Matrix
public import TauCeti.LinearAlgebra.ExteriorPower.Plucker
public import TauCeti.Topology.Algebra.Module.FiniteDimension
import TauCeti.LinearAlgebra.ExteriorPower.FrameWedge

/-!
# Continuity of Plücker coordinates

The maximal minors of a finite family of coordinate vectors vary continuously with
that family. This allows Plücker coordinates to define continuous projective maps
from spaces of frames and their Grassmannian quotients.

In a finite ordered basis, each Plücker coordinate of a continuous linear frame
is the determinant of the frame followed by a coordinate projection.
These coordinates depend continuously on the frame.
-/

public section

namespace TauCeti

variable {R ι : Type*} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]
  [LinearOrder ι] {p : ℕ}

/-- Plücker coordinates are continuous functions of the vectors, with the product
topologies on both coordinate spaces. -/
@[fun_prop]
theorem continuous_plucker : Continuous (plucker (R := R) (ι := ι) (p := p)) := by
  classical
  refine continuous_pi fun s ↦ ?_
  simp only [plucker_apply]
  exact (continuous_pi fun i ↦ continuous_pi fun j ↦
    (continuous_apply (Set.powersetCard.ofFinEmbEquiv.symm s j)).comp
      (continuous_apply i)).matrix_det

end TauCeti

open Set Set.powersetCard TauCeti

variable {𝕜 R : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  {k : ℕ} {ι : Type*} [LinearOrder ι]

variable [AddCommGroup R] [Module 𝕜 R] [TopologicalSpace R] [IsTopologicalAddGroup R]
  [ContinuousSMul 𝕜 R] [T2Space R]

variable [Finite ι] (b : Module.Basis ι 𝕜 R)

/-- Each Plücker coordinate is the determinant of the frame followed by the
projection onto the selected basis coordinates. -/
theorem ContinuousLinearMap.plucker_eq_det_selectedCoords_comp
    (B : (Fin k → 𝕜) →L[𝕜] R) (s : powersetCard ι k) :
    plucker (fun i ↦ b.equivFun (B.toLinearMap (Pi.single i 1))) s =
      LinearMap.det ((b.selectedCoords s).comp B).toLinearMap := by
  rw [ContinuousLinearMap.toLinearMap_comp, Module.Basis.selectedCoords_toLinearMap]
  simpa only [Module.Basis.equivFun_apply] using
    LinearMap.plucker_eq_det_pi_coord_comp b B.toLinearMap s

/-- The Plücker coordinates depend continuously on the frame. -/
theorem Module.Basis.continuous_plucker :
    Continuous (fun B : (Fin k → 𝕜) →L[𝕜] R ↦
      plucker (fun i ↦ b.equivFun (B.toLinearMap (Pi.single i 1)))) := by
  refine TauCeti.continuous_plucker.comp (continuous_pi fun i ↦ ?_)
  simpa only [Function.comp_def, ← b.equivFunL_toLinearEquiv,
    ContinuousLinearEquiv.coe_toLinearEquiv, ContinuousLinearMap.coe_coe] using
    b.equivFunL.continuous.comp
      (continuous_eval_const (F := (Fin k → 𝕜) →L[𝕜] R) (Pi.single i 1))
