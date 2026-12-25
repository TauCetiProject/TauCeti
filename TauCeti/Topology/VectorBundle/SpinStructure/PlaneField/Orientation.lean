/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.VectorBundle.OrthonormalFrame.Lift.Orientation
public import TauCeti.Topology.VectorBundle.SpinStructure.PlaneField.Basic
import TauCeti.Topology.VectorBundle.SpinStructure.Orientation

/-!
# The orientation induced by the `Spinᶜ` structure of an oriented plane field

Let `E → X` be a rank-three real vector bundle with fibre inner products and an orientation `s`. The
`Spinᶜ` structure of the oriented plane field `R^⊥` of a unit section `R`
(`TauCeti.OrthonormalFrameBundle.planeFieldSpinCStructure`) is built from positively oriented
frames, so the orientation it induces on the fibres
(`TauCeti.OrthonormalFrameLift.fiberOrientation`) is `s`
(`TauCeti.OrthonormalFrameBundle.fiberOrientation_planeFieldSpinCStructure`). The same holds for the
`Spinᶜ` structure of a nowhere vanishing section
(`TauCeti.OrthonormalFrameBundle.fiberOrientation_vectorFieldSpinCStructure`).

## Main results

* `TauCeti.OrthonormalFrameBundle.fiberOrientation_planeFieldSpinCStructure`,
  `TauCeti.OrthonormalFrameBundle.fiberOrientation_vectorFieldSpinCStructure`: the `Spinᶜ`
  structures of oriented plane fields and of nowhere vanishing sections induce the given
  orientation.
-/

public section

open Bundle Module

namespace TauCeti

/-- The Euclidean space `ℝ³`. -/
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

namespace OrthonormalFrameBundle

variable {X : Type*} [TopologicalSpace X] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : X → Type} [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E]
  [ContinuousFiberNorm F E] (s : VectorBundleOrientation F E (Fin 3))
  (o : Orientation ℝ ℝ³ (Fin 3)) {R V : ∀ x, E x}

/-- **The `Spinᶜ` structure of an oriented plane field induces the orientation of the bundle.** -/
@[simp]
theorem fiberOrientation_planeFieldSpinCStructure
    (hR : Continuous fun x ↦ (⟨x, R x⟩ : TotalSpace F E)) (hR₁ : ∀ x, ‖R x‖ = 1)
    (hF : finrank ℝ F = 3) (x : X) :
    (planeFieldSpinCStructure s o hR hR₁ hF).fiberOrientation o x = s x := by
  obtain ⟨p⟩ := (planeFieldFrameLift s o hR hR₁ hF).nonempty_P x
  rw [OrthonormalFrameLift.fiberOrientation_eq_map_frameAt _
      SpinCStructure.det_toSpecialOrthogonal_pos o (planeFieldSpinCStructureInl s o hR hR₁ hF p),
    frameAt_planeFieldSpinCStructureInl]
  exact orientation_map_planeFieldFrameLift_frame s o hR hR₁ hF p

/-- **The `Spinᶜ` structure of a nowhere vanishing section induces the orientation of the
bundle.** -/
@[simp]
theorem fiberOrientation_vectorFieldSpinCStructure
    (hV : Continuous fun x ↦ (⟨x, V x⟩ : TotalSpace F E)) (hV₀ : ∀ x, V x ≠ 0)
    (hF : finrank ℝ F = 3) (x : X) :
    (vectorFieldSpinCStructure s o hV hV₀ hF).fiberOrientation o x = s x := by
  rw [vectorFieldSpinCStructure_eq, fiberOrientation_planeFieldSpinCStructure]

end OrthonormalFrameBundle

end TauCeti
